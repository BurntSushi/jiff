/// This test is meant to be run on its own as the only thing in a CI job.
///
/// It's supposed to test how long it takes for the first call to
/// `ZonedDateTime::now()` to run. The specific problem is that, when this test
/// was written, Jiff would walk `/usr/share/zoneinfo` and catalog all time
/// zones in that directory. While this is generally not much of a problem, it
/// can be on a very slow file system. In particular, this can evolve a few
/// syscalls per file, and there might be a couple thousand files inside the
/// directory. Moreover, Jiff was doing a 4-byte read of each file to check if
/// it was TZif or not.
///
/// Ref: https://github.com/BurntSushi/jiff/issues/366
#[cfg(feature = "std")]
#[test]
fn zoned_now() {
    use std::time::{Duration, Instant};

    use jiff::ZonedDateTime;

    let _ = crate::Logger::init();

    let start = Instant::now();
    println!("{}", ZonedDateTime::now());
    let first = Instant::now().duration_since(start);
    println!("first-run-elapsed-microseconds:{}", first.as_micros());

    let start = Instant::now();
    println!("{}", ZonedDateTime::now());
    let second = Instant::now().duration_since(start);
    println!("second-run-elapsed-microseconds:{}", second.as_micros());

    // These are somewhat arbitrary, but if `ZonedDateTime::now()` starts
    // going above 100ms (even in slow CI), then it probably makes
    // sense to investigate. At time of writing (2025-05-09), the
    // biggest time observed here was ~33ms.
    //
    // OK, apparently CI is stupidly flaky. So I bumped this up to
    // 500ms. Sigh. 500ms is definitely not great.
    let limit = Duration::from_millis(500);
    assert!(
        first < limit,
        "first `ZonedDateTime::now()` call should complete in less than \
         {limit:?}, but it took {first:?}",
    );
    // The second call should run soon enough that the cached
    // directory traversal results are still valid. So this should
    // be extremely fast. Ideally even less than 1µs, but we give
    // CI wide latitude.
    let limit = Duration::from_millis(500);
    assert!(
        second < limit,
        "second `ZonedDateTime::now()` call should complete in less than \
         {limit:?}, but it took {second:?}",
    );
}

/// This test is meant to be run on its own as the only thing in a CI job.
///
/// It tests that a logger can call back into Jiff. Jiff emits log messages
/// while it initializes its global time zone database and while it holds
/// locks on its caches. A logger that wants to stamp its output with the
/// local time will call `ZonedDateTime::now()`, which needs that same global
/// state. This used to either deadlock or recurse until the stack overflowed.
///
/// This needs to be the only test in its process because it installs its own
/// global logger and wants to observe the very first use of the global time
/// zone database. When it's run with other tests, and one of them got to
/// install a logger first, this test does nothing.
///
/// This isn't run on wasm targets because it uses a thread to turn a deadlock
/// into a test failure, and threads aren't available there.
///
/// Ref: https://github.com/BurntSushi/jiff/issues/767
#[cfg(all(feature = "std", feature = "logging", not(target_family = "wasm")))]
#[test]
fn logger_reentrant() {
    use std::{
        sync::{
            OnceLock,
            atomic::{AtomicUsize, Ordering},
            mpsc,
        },
        time::Duration,
    };

    use jiff::{
        Timestamp, ZonedDateTime,
        tz::{TimeZone, TimeZoneDatabase},
    };

    /// The number of log records from Jiff seen by our logger.
    static RECORDS: AtomicUsize = AtomicUsize::new(0);
    /// When set, the logger looks up a time zone in this database too.
    static DB: OnceLock<TimeZoneDatabase> = OnceLock::new();

    /// A logger that asks Jiff for the current time in the system time zone
    /// (and in a time zone from `DB`, if there is one) for every record.
    struct ReentrantLogger;

    impl log::Log for ReentrantLogger {
        fn enabled(&self, _: &log::Metadata<'_>) -> bool {
            true
        }

        fn log(&self, record: &log::Record<'_>) {
            let now = ZonedDateTime::now();
            if let Some(tz) = DB.get().and_then(|db| db.get("Weird").ok()) {
                let _ = Timestamp::now().to_zoned_datetime(tz);
            }
            if record.target().starts_with("jiff") {
                RECORDS.fetch_add(1, Ordering::Relaxed);
            }
            std::eprintln!("{now}|{}|{}", record.level(), record.args());
        }

        fn flush(&self) {}
    }

    /// Runs the given closure on another thread and panics if it doesn't
    /// finish in a reasonable amount of time.
    ///
    /// This is so that a deadlock results in a test failure instead of a
    /// test that never finishes.
    fn run(what: &str, f: impl FnOnce() + Send + 'static) {
        let (tx, rx) = mpsc::channel();
        std::thread::spawn(move || {
            f();
            tx.send(()).unwrap();
        });
        if rx.recv_timeout(Duration::from_secs(30)).is_err() {
            panic!("{what} did not finish (deadlock or panic in a logger?)");
        }
    }

    if log::set_logger(&ReentrantLogger).is_err() {
        return;
    }
    log::set_max_level(log::LevelFilter::Trace);

    // The first use of the global time zone database. Initialization logs,
    // and the logger wants the database that is being initialized. Once the
    // logger gets to run, the system time zone hasn't been cached yet, so
    // finding it logs too, and the logger wants the system time zone.
    run("first `ZonedDateTime::now()`", || {
        let _ = ZonedDateTime::now();
    });

    // Lookups by name take locks on the database's caches, and resetting
    // them first means the lookups can't be answered from the fast path.
    // The lookup isn't required to succeed (the environment might not have a
    // tzdb at all), only to return.
    run("time zone lookup by name after reset", || {
        jiff::tz::db().reset();
        let _ = TimeZone::get("America/New_York");
        let _ = jiff::tz::db().available().count();
        let _ = ZonedDateTime::now();
    });

    // This part needs a zoneinfo database built from a directory.
    #[cfg(feature = "tzdb-zoneinfo")]
    {
        // TZif data with a transition outside of Jiff's supported range. Parsing
        // it emits a warning, and that happens while the database's cache is
        // locked for writing. The logger then looks up the same time zone in
        // the same database.
        let mut tzif = std::vec::Vec::new();
        // The V1 header and data: no transitions, one local time type.
        tzif.extend_from_slice(b"TZif2");
        tzif.extend_from_slice(&[0; 15]);
        for count in [0u32, 0, 0, 0, 1, 4] {
            tzif.extend_from_slice(&count.to_be_bytes());
        }
        tzif.extend_from_slice(&[0, 0, 0, 0, 0, 0]);
        tzif.extend_from_slice(b"UTC\0");
        // The V2 header and data: one transition, one local time type.
        tzif.extend_from_slice(b"TZif2");
        tzif.extend_from_slice(&[0; 15]);
        for count in [0u32, 0, 0, 1, 1, 4] {
            tzif.extend_from_slice(&count.to_be_bytes());
        }
        tzif.extend_from_slice(&(-(1i64 << 62)).to_be_bytes());
        tzif.extend_from_slice(&[0]);
        tzif.extend_from_slice(&[0, 0, 0, 0, 0, 0]);
        tzif.extend_from_slice(b"UTC\0");
        tzif.extend_from_slice(b"\nUTC0\n");

        let dir =
            tempfile::TempDir::with_prefix("jiff-logger-reentrant-").unwrap();
        std::fs::write(dir.path().join("Weird"), &tzif).unwrap();
        let db = TimeZoneDatabase::from_dir(dir.path()).unwrap();
        let before = RECORDS.load(Ordering::Relaxed);
        run("lookup of TZif data that logs while parsing", move || {
            let db = DB.get_or_init(|| db);
            db.get("Weird").unwrap();
        });
        assert!(
            RECORDS.load(Ordering::Relaxed) > before,
            "expected a log message about an out of range transition",
        );
    }
}
