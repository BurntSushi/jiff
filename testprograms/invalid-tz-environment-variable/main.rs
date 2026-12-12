use jiff::{
    tz::{self, TimeZone, TimeZoneDatabase},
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
    let db = TimeZoneDatabase::none();
    let cloned = db.clone();
    let bundled = TimeZoneDatabase::bundled();
    let tokyo = db.try_system().unwrap();
    assert_eq!(tokyo.to_offset(Timestamp::UNIX_EPOCH), tz::offset(9));
    assert_eq!(bundled.try_system().unwrap(), tokyo);

    // SAFETY: This is a single threaded program.
    unsafe {
        std::env::set_var("TZ", "HST10");
    }
    let honolulu = TimeZoneDatabase::none().try_system().unwrap();
    assert_eq!(honolulu.to_offset(Timestamp::UNIX_EPOCH), tz::offset(-10));
    assert_eq!(cloned.try_system().unwrap(), tokyo);
    assert_eq!(db.try_system_with_tz_env(Some(b"HST10")).unwrap(), honolulu);
    assert_eq!(db.try_system().unwrap(), tokyo);
    cloned.reset_system_time_zone_cache();
    assert_eq!(db.try_system().unwrap(), honolulu);
    assert_eq!(bundled.try_system().unwrap(), tokyo);

    assert_eq!(
        TimeZone::try_system_with_tz_env(Some(b"JST-9")).unwrap(),
        tokyo,
    );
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
    assert_eq!(bundled.try_system().unwrap(), tokyo);
}
