/*!
`Repr` is the storage behind a `TimeZoneDatabase` handle.

With `tz-system`, an `Arc` lets clones share state for the system time zone
cache. Even an empty database can detect the system zone from a POSIX `TZ`
rule. A `OnceLock` lets it allocate that shared state lazily so
`TimeZoneDatabase::none()` can remain a `const fn`.

Without `tz-system`, only databases backed by files need shared state. The
enum stores empty and bundled databases without allocation, so `db()` can
return a statically constructed handle even without `std`.
*/

pub(super) use self::inner::Repr;

#[cfg_attr(feature = "tz-system", path = "with_system.rs")]
#[cfg_attr(not(feature = "tz-system"), path = "without_system.rs")]
mod inner;
