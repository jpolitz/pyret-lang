# Static Pyret benchmarks

Timings are reported, never asserted.

    make static-bench-quick                 # one tiny sample each; CI uses this to check the script runs
    make static-bench                       # defaults: 10 samples after 3 warmups
    make static-bench BENCH_ARGS="--iterations 30 --warmup 5 --json bench-results.json"
    node tests/static/bench/bench.js --help

For numbers worth comparing, run on an otherwise idle machine, use the same
machine for both sides of a comparison, and keep the `--json` output: it
records the node version, CPU and options alongside the samples.
