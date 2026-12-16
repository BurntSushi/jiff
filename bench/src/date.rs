use std::hint::black_box as bb;

use criterion::Criterion;
use rand::{rngs::Xoshiro256PlusPlus, RngExt, SeedableRng};

use jiff::{civil, ToSpan};

use crate::{benchmark, convert::ConvertFrom};

pub(super) fn define(c: &mut Criterion) {
    add_days(c);
    add_years_months_days(c);
    day_of_year_get(c);
    days_in_month(c);
    in_leap_year(c);
    difference_days(c);
    weekday(c);
    iso_week_date(c);
    weeks_in_iso_week_year(c);
    nth_weekday_of_month(c);
    nth_weekday(c);
    tomorrow(c);
    yesterday(c);
    sort(c);
    binary_search(c);
}

/// Measures the time to add a number of days to a civil date.
fn add_days(c: &mut Criterion) {
    const NAME: &str = "date/add_days";

    fn benchmark_with(
        c: &mut Criterion,
        label: &str,
        date: civil::Date,
        days: i32,
        expected: civil::Date,
    ) {
        {
            let span = jiff::Span::new().days(days);
            benchmark(c, format!("{NAME}/{label}/span/jiff"), |b| {
                b.iter(|| {
                    let got = bb(date) + bb(span);
                    assert_eq!(got, expected);
                })
            });
        }

        {
            let dur = jiff::SignedDuration::from_hours(24 * i64::from(days));
            benchmark(c, format!("{NAME}/{label}/duration/jiff"), |b| {
                b.iter(|| {
                    let got = bb(date) + bb(dur);
                    assert_eq!(got, expected);
                })
            });
        }

        {
            let expected = chrono::NaiveDate::convert_from(expected);
            let date = chrono::NaiveDate::convert_from(date);
            let dur = chrono::TimeDelta::days(days.into());
            benchmark(c, format!("{NAME}/{label}/duration/chrono"), |b| {
                b.iter(|| {
                    let got = bb(date) + bb(dur);
                    assert_eq!(got, expected);
                })
            });
        }

        {
            let expected = time::Date::convert_from(expected);
            let date = time::Date::convert_from(date);
            let dur = time::Duration::days(days.into());
            benchmark(c, format!("{NAME}/{label}/duration/time"), |b| {
                b.iter(|| {
                    let got = bb(date) + bb(dur);
                    assert_eq!(got, expected);
                })
            });
        }
    }

    benchmark_with(
        c,
        "sameyear",
        civil::date(2023, 2, 12),
        270,
        civil::date(2023, 11, 9),
    );
    benchmark_with(
        c,
        "diffyear",
        civil::date(2023, 2, 12),
        1070,
        civil::date(2026, 1, 17),
    );
    benchmark_with(
        c,
        "one",
        civil::date(2023, 2, 12),
        1,
        civil::date(2023, 2, 13),
    );
}

/// Measures the timing for adding a `Span` with years, months and days to
/// a `civil::Date`.
fn add_years_months_days(c: &mut Criterion) {
    const NAME: &str = "date/add_years_months_days";
    const START: civil::Date = civil::date(2006, 8, 13);
    const EXPECTED: civil::Date = civil::date(2013, 4, 24);

    {
        let span = 6.years().months(8).days(11);
        benchmark(c, format!("{NAME}/jiff"), |b| {
            b.iter(|| {
                let got = bb(START) + bb(span);
                assert_eq!(got, EXPECTED);
            })
        });
    }
}

/// Measures the timing for `civil::Date::day_of_year`.
fn day_of_year_get(c: &mut Criterion) {
    const NAME: &str = "date/day_of_year/get";

    let date = civil::date(2024, 6, 30);
    benchmark(c, format!("{NAME}/leap/jiff"), |b| {
        b.iter(|| {
            assert_eq!(bb(date).day_of_year(), 182);
        })
    });

    let date = civil::date(2023, 6, 30);
    benchmark(c, format!("{NAME}/noleap/jiff"), |b| {
        b.iter(|| {
            assert_eq!(bb(date).day_of_year(), 181);
        })
    });
}

/// Measures the timing for `civil::Date::day_of_year`.
fn days_in_month(c: &mut Criterion) {
    const NAME: &str = "date/days_in_month";

    let date = civil::date(2024, 6, 30);
    {
        benchmark(c, format!("{NAME}/leap/nofeb/jiff"), |b| {
            b.iter(|| {
                assert_eq!(bb(date).days_in_month(), 30);
            })
        });
    }
    {
        let date = time::Date::convert_from(date);
        benchmark(c, format!("{NAME}/leap/nofeb/time"), |b| {
            b.iter(|| {
                assert_eq!(bb(date).month().length(bb(date).year()), 30);
            })
        });
    }

    let date = civil::date(2024, 2, 15);
    {
        benchmark(c, format!("{NAME}/leap/feb/jiff"), |b| {
            b.iter(|| {
                assert_eq!(bb(date).days_in_month(), 29);
            })
        });
    }
    {
        let date = time::Date::convert_from(date);
        benchmark(c, format!("{NAME}/leap/feb/time"), |b| {
            b.iter(|| {
                assert_eq!(bb(date).month().length(bb(date).year()), 29);
            })
        });
    }

    let date = civil::date(2023, 6, 30);
    {
        benchmark(c, format!("{NAME}/noleap/nofeb/jiff"), |b| {
            b.iter(|| {
                assert_eq!(bb(date).days_in_month(), 30);
            })
        });
    }
    {
        let date = time::Date::convert_from(date);
        benchmark(c, format!("{NAME}/noleap/nofeb/time"), |b| {
            b.iter(|| {
                assert_eq!(bb(date).month().length(bb(date).year()), 30);
            })
        });
    }

    let date = civil::date(2023, 2, 15);
    {
        benchmark(c, format!("{NAME}/noleap/feb/jiff"), |b| {
            b.iter(|| {
                assert_eq!(bb(date).days_in_month(), 28);
            })
        });
    }
    {
        let date = time::Date::convert_from(date);
        benchmark(c, format!("{NAME}/noleap/feb/time"), |b| {
            b.iter(|| {
                assert_eq!(bb(date).month().length(bb(date).year()), 28);
            })
        });
    }
}

/// Measures the timing for `civil::Date::in_leap_year`.
fn in_leap_year(c: &mut Criterion) {
    const NAME: &str = "date/in_leap_year";

    for (label, date, expected) in [
        ("leap", civil::date(2024, 6, 30), true),
        ("century", civil::date(2100, 6, 30), false),
    ] {
        {
            benchmark(c, format!("{NAME}/{label}/jiff"), |b| {
                b.iter(|| {
                    assert_eq!(bb(date).in_leap_year(), expected);
                })
            });
        }
        {
            let date = chrono::NaiveDate::convert_from(date);
            benchmark(c, format!("{NAME}/{label}/chrono"), |b| {
                b.iter(|| {
                    assert_eq!(bb(date).leap_year(), expected);
                })
            });
        }
        {
            let year = i32::from(date.year());
            benchmark(c, format!("{NAME}/{label}/time"), |b| {
                b.iter(|| {
                    assert_eq!(time::util::is_leap_year(bb(year)), expected);
                })
            });
        }
    }
}

/// Measures how long it takes to compute the number of days between two civil
/// dates.
fn difference_days(c: &mut Criterion) {
    const NAME: &str = "date/difference_days";
    const DATE1: civil::Date = civil::date(1997, 1, 1);
    const DATE2: civil::Date = civil::date(2025, 2, 12);
    const EXPECTED: i32 = 10_269;

    {
        benchmark(c, format!("{NAME}/span/jiff"), |b| {
            b.iter(|| {
                let got = (bb(DATE2) - bb(DATE1)).get_days();
                assert_eq!(got, EXPECTED);
            })
        });
    }

    {
        let expected = i64::from(EXPECTED);
        benchmark(c, format!("{NAME}/duration/jiff"), |b| {
            b.iter(|| {
                let got = bb(DATE2).duration_since(bb(DATE1)).as_hours() / 24;
                assert_eq!(got, expected);
            })
        });
    }

    {
        let date1 = chrono::NaiveDate::convert_from(DATE1);
        let date2 = chrono::NaiveDate::convert_from(DATE2);
        let expected = i64::from(EXPECTED);
        benchmark(c, format!("{NAME}/duration/chrono"), |b| {
            b.iter(|| {
                let got = (bb(date2) - bb(date1)).num_days();
                assert_eq!(got, expected);
            })
        });
    }

    {
        let date1 = time::Date::convert_from(DATE1);
        let date2 = time::Date::convert_from(DATE2);
        let expected = i64::from(EXPECTED);
        benchmark(c, format!("{NAME}/duration/time"), |b| {
            b.iter(|| {
                let got = (bb(date2) - bb(date1)).whole_days();
                assert_eq!(got, expected);
            })
        });
    }
}

/// Measures the timing for finding weekday of a date.
fn weekday(c: &mut Criterion) {
    const NAME: &str = "date/weekday";

    let date = civil::date(2026, 6, 15);
    let expected = civil::Weekday::Monday;
    {
        benchmark(c, format!("{NAME}/jiff"), |b| {
            b.iter(|| {
                let got = bb(date).weekday();
                assert_eq!(got, expected);
            })
        });
    }
    {
        let date = chrono::NaiveDate::convert_from(date);
        let expected = chrono::Weekday::Mon;
        benchmark(c, format!("{NAME}/chrono"), |b| {
            b.iter(|| {
                use chrono::Datelike;
                let got = bb(date).weekday();
                assert_eq!(got, expected);
            })
        });
    }
    {
        let date = time::Date::convert_from(date);
        let expected = time::Weekday::Monday;
        benchmark(c, format!("{NAME}/time"), |b| {
            b.iter(|| {
                let got = bb(date).weekday();
                assert_eq!(got, expected);
            })
        });
    }
}

/// Measures the timing for converting a civil date to an ISO 8601 week date.
///
/// This includes dates whose ISO 8601 week year differs from their Gregorian
/// year, since those take a different path.
fn iso_week_date(c: &mut Criterion) {
    const NAME: &str = "date/iso_week_date";

    for (label, date, (year, week, weekday)) in [
        ("interior", civil::date(2024, 6, 30), (2024, 26, 7)),
        ("prevyear", civil::date(2021, 1, 1), (2020, 53, 5)),
        ("nextyear", civil::date(2024, 12, 31), (2025, 1, 2)),
    ] {
        let weekday = civil::Weekday::from_monday_one_offset(weekday).unwrap();
        let weekday_zero = weekday.to_monday_zero_offset() as u8;
        {
            let expected =
                civil::ISOWeekDate::new(year, week, weekday).unwrap();
            benchmark(c, format!("{NAME}/{label}/jiff"), |b| {
                b.iter(|| {
                    assert_eq!(bb(date).iso_week_date(), expected);
                })
            });
        }
        {
            let date = chrono::NaiveDate::convert_from(date);
            let expected =
                (i32::from(year), week as u32, u32::from(weekday_zero));
            benchmark(c, format!("{NAME}/{label}/chrono"), |b| {
                b.iter(|| {
                    use chrono::Datelike;
                    let date = bb(date);
                    let got = date.iso_week();
                    let weekday = date.weekday().num_days_from_monday();
                    assert_eq!((got.year(), got.week(), weekday), expected);
                })
            });
        }
        {
            let date = time::Date::convert_from(date);
            let expected = (i32::from(year), week as u8, weekday_zero);
            benchmark(c, format!("{NAME}/{label}/time"), |b| {
                b.iter(|| {
                    let (year, week, weekday) = bb(date).to_iso_week_date();
                    assert_eq!(
                        (year, week, weekday.number_days_from_monday()),
                        expected,
                    );
                })
            });
        }
    }
}

/// Measures the timing for finding the number of weeks in an ISO 8601 week
/// year.
fn weeks_in_iso_week_year(c: &mut Criterion) {
    const NAME: &str = "date/weeks_in_iso_week_year";

    for (label, year, expected) in [("long", 2026, 53), ("short", 2025, 52)] {
        {
            let date =
                civil::ISOWeekDate::new(year, 1, civil::Weekday::Monday)
                    .unwrap();
            benchmark(c, format!("{NAME}/{label}/jiff"), |b| {
                b.iter(|| {
                    assert_eq!(bb(date).weeks_in_year(), expected);
                })
            });
        }
        {
            let year = i32::from(year);
            let expected = expected as u8;
            benchmark(c, format!("{NAME}/{label}/time"), |b| {
                b.iter(|| {
                    assert_eq!(time::util::weeks_in_year(bb(year)), expected);
                })
            });
        }
    }
}

/// Measures the timing for finding the nth weekday of a month.
///
/// Compares jiff's `Date::nth_weekday_of_month` against chrono's
/// `NaiveDate::from_weekday_of_month_opt` for the positive-nth case.
/// Chrono has no API for negative nth (last weekday), so that variant is
/// jiff-only.
fn nth_weekday_of_month(c: &mut Criterion) {
    const NAME: &str = "date/nth_weekday_of_month";

    // 2nd Friday of June 2026 -> 2026-06-12
    // (June 1 2026 is a Monday, so the 2nd Friday is June 12.)
    let date = civil::date(2026, 6, 15);
    let expected = civil::date(2026, 6, 12);
    {
        benchmark(c, format!("{NAME}/second/jiff"), |b| {
            b.iter(|| {
                let got = bb(date)
                    .nth_weekday_of_month(2, civil::Weekday::Friday)
                    .unwrap();
                assert_eq!(got, expected);
            })
        });
    }
    {
        let expected = chrono::NaiveDate::convert_from(expected);
        benchmark(c, format!("{NAME}/second/chrono"), |b| {
            b.iter(|| {
                let got = chrono::NaiveDate::from_weekday_of_month_opt(
                    bb(2026i32),
                    bb(6u32),
                    bb(chrono::Weekday::Fri),
                    bb(2u8),
                )
                .unwrap();
                assert_eq!(got, expected);
            })
        });
    }

    {
        // Last Thursday of June 2026 -> 2026-06-25
        // (Thursdays in June 2026: 4, 11, 18, 25.)
        let expected = civil::date(2026, 6, 25);
        benchmark(c, format!("{NAME}/last/jiff"), |b| {
            b.iter(|| {
                let got = bb(date)
                    .nth_weekday_of_month(-1, civil::Weekday::Thursday)
                    .unwrap();
                assert_eq!(got, expected);
            })
        });
    }
}

/// Measures the timing for finding the nth weekday relative to a date.
///
/// Jiff is the only library benchmarked here since neither chrono nor `time`
/// expose a direct equivalent to `Date::nth_weekday`.
fn nth_weekday(c: &mut Criterion) {
    const NAME: &str = "date/nth_weekday";

    // Next Friday after 2026-06-15 (Monday) -> 2026-06-19.
    let date = civil::date(2026, 6, 15);
    let expected = civil::date(2026, 6, 19);
    {
        benchmark(c, format!("{NAME}/next/jiff"), |b| {
            b.iter(|| {
                let got =
                    bb(date).nth_weekday(1, civil::Weekday::Friday).unwrap();
                assert_eq!(got, expected);
            })
        });
    }
    {
        let date = time::Date::convert_from(date);
        let expected = time::Date::convert_from(expected);
        benchmark(c, format!("{NAME}/next/time"), |b| {
            b.iter(|| {
                let got = bb(date).next_occurrence(time::Weekday::Friday);
                assert_eq!(got, expected);
            })
        });
    }

    // Previous Saturday before 2026-06-15 (Monday) -> 2026-06-13.
    let expected = civil::date(2026, 6, 13);
    {
        benchmark(c, format!("{NAME}/prev/jiff"), |b| {
            b.iter(|| {
                let got = bb(date)
                    .nth_weekday(-1, civil::Weekday::Saturday)
                    .unwrap();
                assert_eq!(got, expected);
            })
        });
    }
    {
        let date = time::Date::convert_from(date);
        let expected = time::Date::convert_from(expected);
        benchmark(c, format!("{NAME}/prev/time"), |b| {
            b.iter(|| {
                let got = bb(date).prev_occurrence(time::Weekday::Saturday);
                assert_eq!(got, expected);
            })
        });
    }

    // 2nd next Thursday after 2026-06-15 (Monday) -> 2026-06-25.
    // (Thursdays after June 15: 18, 25.)
    let expected = civil::date(2026, 6, 25);
    {
        benchmark(c, format!("{NAME}/second-next/jiff"), |b| {
            b.iter(|| {
                let got =
                    bb(date).nth_weekday(2, civil::Weekday::Thursday).unwrap();
                assert_eq!(got, expected);
            })
        });
    }
    {
        let date = time::Date::convert_from(date);
        let expected = time::Date::convert_from(expected);
        benchmark(c, format!("{NAME}/second-next/time"), |b| {
            b.iter(|| {
                let got =
                    bb(date).nth_next_occurrence(time::Weekday::Thursday, 2);
                assert_eq!(got, expected);
            })
        });
    }
}

/// Measures the timing for finding the day after a date.
///
/// Jiff was initially quite slow here, but has mostly caught up. Measurements
/// still report it as 3-4x slower than `time` here, but profiling suggests
/// that a big chunk of time is being spent just in equality checks. I tried
/// futzing with this a bit (including trying to make `Date::eq` faster), but
/// didn't get far. If I remove the assertion entirely, than Jiff's
/// measurement gets a little less than twice as fast.
///
/// So perhaps this benchmark isn't great?
fn tomorrow(c: &mut Criterion) {
    const NAME: &str = "date/tomorrow";

    let date = civil::date(2024, 6, 15);
    let expected = civil::date(2024, 6, 16);
    {
        benchmark(c, format!("{NAME}/same-month/jiff"), |b| {
            b.iter(|| {
                assert_eq!(bb(date).tomorrow().unwrap(), expected);
            })
        });
    }
    {
        let date = chrono::NaiveDate::convert_from(date);
        let expected = chrono::NaiveDate::convert_from(expected);
        benchmark(c, format!("{NAME}/same-month/chrono"), |b| {
            b.iter(|| {
                assert_eq!(bb(date).succ_opt().unwrap(), expected);
            })
        });
    }
    {
        let date = time::Date::convert_from(date);
        let expected = time::Date::convert_from(expected);
        benchmark(c, format!("{NAME}/same-month/time"), |b| {
            b.iter(|| {
                assert_eq!(bb(date).next_day().unwrap(), expected);
            })
        });
    }

    let date = civil::date(2024, 6, 30);
    let expected = civil::date(2024, 7, 1);
    {
        benchmark(c, format!("{NAME}/diff-month/jiff"), |b| {
            b.iter(|| {
                assert_eq!(bb(date).tomorrow().unwrap(), expected);
            })
        });
    }
    {
        let date = chrono::NaiveDate::convert_from(date);
        let expected = chrono::NaiveDate::convert_from(expected);
        benchmark(c, format!("{NAME}/diff-month/chrono"), |b| {
            b.iter(|| {
                assert_eq!(bb(date).succ_opt().unwrap(), expected);
            })
        });
    }
    {
        let date = time::Date::convert_from(date);
        let expected = time::Date::convert_from(expected);
        benchmark(c, format!("{NAME}/diff-month/time"), |b| {
            b.iter(|| {
                assert_eq!(bb(date).next_day().unwrap(), expected);
            })
        });
    }

    let date = civil::date(2024, 12, 31);
    let expected = civil::date(2025, 1, 1);
    {
        benchmark(c, format!("{NAME}/diff-year/jiff"), |b| {
            b.iter(|| {
                assert_eq!(bb(date).tomorrow().unwrap(), expected);
            })
        });
    }
    {
        let date = chrono::NaiveDate::convert_from(date);
        let expected = chrono::NaiveDate::convert_from(expected);
        benchmark(c, format!("{NAME}/diff-year/chrono"), |b| {
            b.iter(|| {
                assert_eq!(bb(date).succ_opt().unwrap(), expected);
            })
        });
    }
    {
        let date = time::Date::convert_from(date);
        let expected = time::Date::convert_from(expected);
        benchmark(c, format!("{NAME}/diff-year/time"), |b| {
            b.iter(|| {
                assert_eq!(bb(date).next_day().unwrap(), expected);
            })
        });
    }
}

/// Measures the timing for finding the day before a date.
///
/// See comments above on `tomorrow` which are likely also relevant here.
fn yesterday(c: &mut Criterion) {
    const NAME: &str = "date/yesterday";

    let date = civil::date(2024, 6, 15);
    let expected = civil::date(2024, 6, 14);
    {
        benchmark(c, format!("{NAME}/same-month/jiff"), |b| {
            b.iter(|| {
                assert_eq!(bb(date).yesterday().unwrap(), expected);
            })
        });
    }
    {
        let date = chrono::NaiveDate::convert_from(date);
        let expected = chrono::NaiveDate::convert_from(expected);
        benchmark(c, format!("{NAME}/same-month/chrono"), |b| {
            b.iter(|| {
                assert_eq!(bb(date).pred_opt().unwrap(), expected);
            })
        });
    }
    {
        let date = time::Date::convert_from(date);
        let expected = time::Date::convert_from(expected);
        benchmark(c, format!("{NAME}/same-month/time"), |b| {
            b.iter(|| {
                assert_eq!(bb(date).previous_day().unwrap(), expected);
            })
        });
    }

    let date = civil::date(2024, 6, 1);
    let expected = civil::date(2024, 5, 31);
    {
        benchmark(c, format!("{NAME}/diff-month/jiff"), |b| {
            b.iter(|| {
                assert_eq!(bb(date).yesterday().unwrap(), expected);
            })
        });
    }
    {
        let date = chrono::NaiveDate::convert_from(date);
        let expected = chrono::NaiveDate::convert_from(expected);
        benchmark(c, format!("{NAME}/diff-month/chrono"), |b| {
            b.iter(|| {
                assert_eq!(bb(date).pred_opt().unwrap(), expected);
            })
        });
    }
    {
        let date = time::Date::convert_from(date);
        let expected = time::Date::convert_from(expected);
        benchmark(c, format!("{NAME}/diff-month/time"), |b| {
            b.iter(|| {
                assert_eq!(bb(date).previous_day().unwrap(), expected);
            })
        });
    }

    let date = civil::date(2024, 1, 1);
    let expected = civil::date(2023, 12, 31);
    {
        benchmark(c, format!("{NAME}/diff-year/jiff"), |b| {
            b.iter(|| {
                assert_eq!(bb(date).yesterday().unwrap(), expected);
            })
        });
    }
    {
        let date = chrono::NaiveDate::convert_from(date);
        let expected = chrono::NaiveDate::convert_from(expected);
        benchmark(c, format!("{NAME}/diff-year/chrono"), |b| {
            b.iter(|| {
                assert_eq!(bb(date).pred_opt().unwrap(), expected);
            })
        });
    }
    {
        let date = time::Date::convert_from(date);
        let expected = time::Date::convert_from(expected);
        benchmark(c, format!("{NAME}/diff-year/time"), |b| {
            b.iter(|| {
                assert_eq!(bb(date).previous_day().unwrap(), expected);
            })
        });
    }
}

/// Generates a deterministic sequence of pseudo-random civil dates spanning
/// 4 years (2020..=2023), producing frequent ties on year and month to
/// exercise all components during comparisons.
fn sample_dates(count: usize) -> Vec<civil::Date> {
    const SEED: u64 = 0x517c_c1b7_2722_0a95;
    let base = civil::date(2020, 1, 1);
    let mut rng = Xoshiro256PlusPlus::seed_from_u64(SEED);
    (0..count)
        .map(|_| {
            let days = rng.random_range(0..1461);
            base + days.days()
        })
        .collect()
}

/// Measures the timing for sorting a slice of civil dates.
///
/// Sorting heavily exercises `PartialOrd::lt` with unpredictable branch
/// outcomes across year, month and day components.
fn sort(c: &mut Criterion) {
    const NAME: &str = "date/sort";
    const COUNT: usize = 1024;

    let dates = sample_dates(COUNT);
    {
        let mut buf = dates.clone();
        benchmark(c, format!("{NAME}/jiff"), |b| {
            b.iter(|| {
                buf.copy_from_slice(bb(&dates));
                buf.sort_unstable();
                bb(&buf);
            })
        });
    }
    {
        let dates: Vec<chrono::NaiveDate> =
            dates.iter().copied().map(ConvertFrom::convert_from).collect();
        let mut buf = dates.clone();
        benchmark(c, format!("{NAME}/chrono"), |b| {
            b.iter(|| {
                buf.copy_from_slice(bb(&dates));
                buf.sort_unstable();
                bb(&buf);
            })
        });
    }
    {
        let dates: Vec<time::Date> =
            dates.iter().copied().map(ConvertFrom::convert_from).collect();
        let mut buf = dates.clone();
        benchmark(c, format!("{NAME}/time"), |b| {
            b.iter(|| {
                buf.copy_from_slice(bb(&dates));
                buf.sort_unstable();
                bb(&buf);
            })
        });
    }
}

/// Measures the timing for binary searching a sorted slice of civil dates.
///
/// Binary search heavily exercises `Ord::cmp` with unpredictable branch
/// outcomes.
fn binary_search(c: &mut Criterion) {
    const NAME: &str = "date/binary_search";
    const COUNT: usize = 1024;

    let needles = sample_dates(COUNT);
    let mut haystack = needles.clone();
    haystack.sort_unstable();
    let needles = &needles[..64];

    {
        benchmark(c, format!("{NAME}/jiff"), |b| {
            b.iter(|| {
                let mut found = 0usize;
                for needle in bb(needles) {
                    found += bb(&haystack).binary_search(needle).unwrap();
                }
                bb(found)
            })
        });
    }
    {
        let haystack: Vec<chrono::NaiveDate> =
            haystack.iter().copied().map(ConvertFrom::convert_from).collect();
        let needles: Vec<chrono::NaiveDate> =
            needles.iter().copied().map(ConvertFrom::convert_from).collect();
        benchmark(c, format!("{NAME}/chrono"), |b| {
            b.iter(|| {
                let mut found = 0usize;
                for needle in bb(&needles) {
                    found += bb(&haystack).binary_search(needle).unwrap();
                }
                bb(found)
            })
        });
    }
    {
        let haystack: Vec<time::Date> =
            haystack.iter().copied().map(ConvertFrom::convert_from).collect();
        let needles: Vec<time::Date> =
            needles.iter().copied().map(ConvertFrom::convert_from).collect();
        benchmark(c, format!("{NAME}/time"), |b| {
            b.iter(|| {
                let mut found = 0usize;
                for needle in bb(&needles) {
                    found += bb(&haystack).binary_search(needle).unwrap();
                }
                bb(found)
            })
        });
    }
}
