use jiff::{
    tz::{self, TimeZone},
    Timestamp,
};

fn main() {
    env_logger::init();

    // SAFETY: This is a single threaded program.
    unsafe {
        std::env::set_var("TZ", "WAT5HUH");
    }
    assert_eq!(
        TimeZone::try_system().unwrap_err().to_string(),
        "`TZ` environment variable set, but failed to read value: \
         failed to read `TZ` environment variable value as a TZif file \
         after attempting (and failing) a tzdb lookup for that same value",
    );

    // SAFETY: This is a single threaded program.
    unsafe {
        std::env::set_var("TZ", "/usr/share/zoneinfo/WAT5HUH");
    }
    assert_eq!(
        TimeZone::try_system().unwrap_err().to_string(),
        "`TZ` environment variable set, but failed to read value: \
         failed to read `TZ` environment variable value as a TZif file \
         after attempting (and failing) a tzdb lookup for that same value",
    );

    unsafe {
        std::env::set_var("TZ", "");
    }
    assert_eq!(TimeZone::try_system().unwrap(), TimeZone::UTC);

    // SAFETY: This is a single threaded program.
    unsafe {
        std::env::set_var("TZ", "JST-9");
    }
    let tokyo = TimeZone::try_system_with_tz_env(Some(b"JST-9")).unwrap();
    assert_eq!(tokyo.to_offset(Timestamp::UNIX_EPOCH), tz::offset(9));

    // SAFETY: This is a single threaded program.
    unsafe {
        std::env::set_var("TZ", "HST10");
    }
    let honolulu = TimeZone::try_system_with_tz_env(Some(b"HST10")).unwrap();
    assert_eq!(honolulu.to_offset(Timestamp::UNIX_EPOCH), tz::offset(-10));
    assert_eq!(TimeZone::try_system().unwrap(), TimeZone::UTC);
    tz::db().reset();
    assert_eq!(TimeZone::try_system().unwrap(), honolulu);

    // SAFETY: This is a single threaded program.
    unsafe {
        std::env::set_var("TZ", "JST-9");
    }
    assert_eq!(TimeZone::try_system().unwrap(), honolulu);
    tz::reset_system_time_zone_cache();
    assert_eq!(TimeZone::try_system().unwrap(), tokyo);
}
