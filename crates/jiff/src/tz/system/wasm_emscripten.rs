use core::ffi::{CStr, c_char};
use core::ptr::NonNull;

use crate::{
    tz::{TimeZone, TimeZoneDatabase},
    util::constant::unwrapr,
};

unsafe extern "C" {
    /// <https://emscripten.org/docs/api_reference/emscripten.h.html#c.emscripten_run_script_string>
    fn emscripten_run_script_string(script: *const c_char) -> *mut c_char;
}

pub(super) fn get(db: &TimeZoneDatabase) -> Option<TimeZone> {
    const SCRIPT: &CStr = unwrapr!(
        CStr::from_bytes_with_nul(
            "Intl.DateTimeFormat().resolvedOptions().timeZone\0".as_bytes(),
        ),
        "not a valid C string literal"
    );
    // Keep the name on the stack so that logging or a database lookup can
    // reenter this function without invalidating a borrow of Emscripten's
    // shared return buffer.
    const MAX_NAME_LEN: usize = 255;

    // SAFETY: SCRIPT is a valid pointer to a null-terminated string. The
    // result is a pointer to a NUL-terminated string or null. Emscripten
    // reuses the return buffer on subsequent calls, so we copy its bytes
    // before calling code that can reenter this function.
    // See: <https://emscripten.org/docs/api_reference/emscripten.h.html#c.emscripten_run_script_string>
    let script_result =
        unsafe { emscripten_run_script_string(SCRIPT.as_ptr()) };
    let script_ptr = match NonNull::new(script_result) {
        Some(script_cstr) => script_cstr,
        None => {
            trace!(
                "executing JavaScript to discover IANA time zone \
                 identifier returned a null pointer",
            );
            return None;
        }
    };
    let mut name_buf = [0; MAX_NAME_LEN];
    let name_len = {
        // SAFETY: Emscripten returns a NUL-terminated string when the result
        // is non-null. No code that can call Emscripten again runs between
        // the FFI call and the copy below. The reference is used only in
        // this block, before any logging or database lookup can reenter.
        let script_cstr = unsafe { CStr::from_ptr(script_ptr.as_ptr()) };
        let bytes = script_cstr.to_bytes();
        if bytes.len() > name_buf.len() {
            None
        } else {
            name_buf[..bytes.len()].copy_from_slice(bytes);
            Some(bytes.len())
        }
    };
    let Some(name_len) = name_len else {
        trace!("system time zone name exceeds {MAX_NAME_LEN} bytes");
        return None;
    };
    let name_bytes = &name_buf[..name_len];
    let name = match core::str::from_utf8(name_bytes) {
        Ok(name) => name,
        Err(_) => {
            trace!(
                "executing JavaScript to discover IANA time zone \
                 identifier returned invalid UTF-8: {name}",
                name = crate::util::escape::Bytes(name_bytes),
            );
            return None;
        }
    };
    let tz = match db.get(name) {
        Ok(tz) => tz,
        Err(_err) => {
            trace!(
                "got {name:?} as time zone name, \
                 but failed to find time zone with that name in \
                 zoneinfo database {db:?}: {_err}",
            );
            return None;
        }
    };
    Some(tz)
}

pub(super) fn read(_db: &TimeZoneDatabase, path: &str) -> Option<TimeZone> {
    match super::read_unnamed_tzif_file(path) {
        Ok(tz) => Some(tz),
        Err(_err) => {
            trace!("failed to read {path} as unnamed time zone: {_err}");
            None
        }
    }
}
