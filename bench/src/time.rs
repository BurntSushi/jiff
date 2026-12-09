use std::hint::black_box as bb;

use criterion::Criterion;
use rand::{rngs::Xoshiro256PlusPlus, RngExt, SeedableRng};

use jiff::civil;

use crate::{benchmark, convert::ConvertFrom};

pub(super) fn define(c: &mut Criterion) {
    sort(c);
    binary_search(c);
}

/// Generates a deterministic sequence of pseudo-random civil times with
/// frequent ties across hour, minute and second components so all fields
/// (including subsecond nanoseconds) are exercised during comparisons.
fn sample_times(count: usize) -> Vec<civil::Time> {
    const SEED: u64 = 0x517c_c1b7_2722_0a95;
    let mut rng = Xoshiro256PlusPlus::seed_from_u64(SEED);
    (0..count)
        .map(|_| {
            let hour = rng.random_range(0..4);
            let minute = rng.random_range(0..8);
            let second = rng.random_range(0..8);
            let subsec = rng.random_range(0..1_000_000_000);
            civil::time(hour, minute, second, subsec)
        })
        .collect()
}

/// Measures the timing for sorting a slice of civil times.
///
/// Sorting heavily exercises `PartialOrd::lt` with unpredictable branch
/// outcomes across hour, minute, second and subsecond nanosecond components.
fn sort(c: &mut Criterion) {
    const NAME: &str = "time/sort";
    const COUNT: usize = 1024;

    let times = sample_times(COUNT);
    {
        let mut buf = times.clone();
        benchmark(c, format!("{NAME}/jiff"), |b| {
            b.iter(|| {
                buf.copy_from_slice(bb(&times));
                buf.sort_unstable();
                bb(&buf);
            })
        });
    }
    {
        let times: Vec<chrono::NaiveTime> =
            times.iter().copied().map(ConvertFrom::convert_from).collect();
        let mut buf = times.clone();
        benchmark(c, format!("{NAME}/chrono"), |b| {
            b.iter(|| {
                buf.copy_from_slice(bb(&times));
                buf.sort_unstable();
                bb(&buf);
            })
        });
    }
    {
        let times: Vec<time::Time> =
            times.iter().copied().map(ConvertFrom::convert_from).collect();
        let mut buf = times.clone();
        benchmark(c, format!("{NAME}/time"), |b| {
            b.iter(|| {
                buf.copy_from_slice(bb(&times));
                buf.sort_unstable();
                bb(&buf);
            })
        });
    }
}

/// Measures the timing for binary searching a sorted slice of civil times.
///
/// Binary search heavily exercises `Ord::cmp` with unpredictable branch
/// outcomes.
fn binary_search(c: &mut Criterion) {
    const NAME: &str = "time/binary_search";
    const COUNT: usize = 1024;

    let needles = sample_times(COUNT);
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
        let haystack: Vec<chrono::NaiveTime> =
            haystack.iter().copied().map(ConvertFrom::convert_from).collect();
        let needles: Vec<chrono::NaiveTime> =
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
        let haystack: Vec<time::Time> =
            haystack.iter().copied().map(ConvertFrom::convert_from).collect();
        let needles: Vec<time::Time> =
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
