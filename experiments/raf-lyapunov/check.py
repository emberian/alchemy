#!/usr/bin/env python3
"""Replay the stored integer weights against the three-cell reaction table.

    cargo run --release -- raf table 3 > table3.tsv
    python3 experiments/raf-lyapunov/check.py table3.tsv experiments/raf-lyapunov

The table comes from `raf table`, the weights from `raf small 64 DIR`. This
script shares no code with either. For each rule set and bath it checks that
every weight is positive and that every committed ordered collision a+b drops
the potential: w[a] + w[b] - sum(w[p] for in-universe products p) >= 1.
"""
import ast
import sys

table, directory = sys.argv[1], sys.argv[2]
species = 0
rows = []  # (a, b, commute, fits_bounded, products)
for line in open(table):
    f = line.rstrip("\n").split("\t")
    if f[0] == "S":
        species += 1
    elif f[0] == "R":
        rows.append((int(f[1]), int(f[2]), int(f[3]), int(f[6]), ast.literal_eval(f[7])))
n = max(max(a, b) for a, b, *_ in rows) + 1
assert all(a < n and b < n for a, b, *_ in rows)
print(f"table: {species} declared species, {n} input species, {len(rows)} committed rows")

ok = True
for commute, rules in ((0, "strict"), (1, "full")):
    for bounded, bath in ((0, "ample"), (1, "bounded")):
        path = f"{directory}/weights-{rules}-{bath}.tsv"
        lines = open(path).read().splitlines()
        header, body = lines[0], lines[1:]
        w = [int(l.split("\t")[1]) for l in body]
        assert [int(l.split("\t")[0]) for l in body] == list(range(n)), "one weight per input species"
        edges = [r for r in rows if r[2] == commute and (r[3] or not bounded)]
        drops = [w[a] + w[b] - sum(w[p] for p in ps if p < n) for a, b, _, _, ps in edges]
        inside = [sum(p < n for p in ps) for *_, ps in edges]
        hist = {k: inside.count(k) for k in sorted(set(inside))}
        # Controls: is the result already given by counting packages or cells?
        size = [1 if i < 4 else 3 for i in range(n)]
        flat = sum(2 - k <= 0 for k in inside)
        cells = sum(size[a] + size[b] - sum(size[p] for p in ps if p < n) <= 0
                    for a, b, _, _, ps in edges)
        good = min(w) > 0 and min(drops) >= 1 and f"committed={len(edges)} " in header + " "
        ok &= good
        print(f"{rules:6} {bath:7} edges={len(edges)} weights={min(w)}..{max(w)} "
              f"min_drop={min(drops)} in_universe_products={hist} "
              f"not_dropped_by_package_count={flat} not_dropped_by_cell_count={cells} "
              f"{'OK' if good else 'FAIL'}")
print("ALL OK" if ok else "FAILED")
sys.exit(0 if ok else 1)
