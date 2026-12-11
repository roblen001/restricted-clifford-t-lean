# Dependency graph generator

`scope-dependencies.svg` (shown in the main README) is generated from `graph-nodes.txt`
by `make-graph.awk`. Each line of `graph-nodes.txt` is one box:

```
lane|row|role|flags|title|line2|line3|arrow|tags
```

- `role`: `sdef` (Spec definition), `sthm` (Spec theorem), `step` (proof step),
  `ext` (cited result), `note` (claim or remark).
- `flags` (comma-separated): `done`, `part` (partly done), `c` (circuit level),
  `issue` (suspected paper issue), `omit` (proof omitted in the paper).
- `arrow`: `1` draws an arrow from the box above in the same lane.
- `tags` (optional): the FINDINGS.md entries for the box, e.g. `I13, I14, D2`, shown at its
  top right.

To regenerate, from the repository root:

```
awk -f tools/graph/make-graph.awk tools/graph/graph-nodes.txt > scope-dependencies.svg
```
