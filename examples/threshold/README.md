# The same theorem with a different threshold

Both editions use the same [simulated report](sensors.md) and [theorem](Pair.lean). A sensor reading is a natural number. The report sets a qualifying count of five. One implementation uses five and the other deliberately substitutes six.

For every fixed cutoff c, we have c ≤ min(x, y) exactly when c ≤ x and c ≤ y. Lean proves the same statement about `accepted` in both environments. Even the compiled object for the importing theorem is byte-identical in this run.

Try x = 5 and y = 7. The smaller count is 5. It meets the original cutoff and falls below the revised one. The second implementation therefore conflicts with the report despite satisfying the theorem.

From the repository root with the wheel installed and Lean 4.33.1 on PATH, use fresh directories.

```sh
python examples/threshold/build.py pair
link=$(proof-atlas link pair/5 0 1 --id 0 --route type/body/body/fn/arg/fn)
proof-atlas compare-link pair/5 pair/6 "$link" --compile --case 4,7 --case 5,7 --case 6,7 --site review
python examples/threshold/check.py pair
python3 -m http.server 8766 --bind 127.0.0.1 --directory review
```

Open [the paired comparison](http://127.0.0.1:8766/). Under **Does the answer change?**, inspect both inequalities before opening **Check this input**. Only (5, 7) changes among these three pairs. Follow each **accepted → sensorFloor** link to the first occurrence of `accepted` in the statement. In the definition of `accepted`, the route `value/body/fn/arg` refers to `sensorFloor`. In the definition of `sensorFloor`, `value/fn/arg` reaches the differing natural literal. The [control](check.py) separately recompiles each environment and uses `pairFloor` followed by kernel reduction to establish opposite decisions for the same pair.

The definition comparison reports syntax differences. Each concrete case uses the equivalence in the direction required by the computed answer. The separate control independently rewrites the conjunction to the minimum test. Connecting either definition with the stated rule is an editorial judgment.
