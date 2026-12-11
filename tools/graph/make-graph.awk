# Generates the dependency graph SVG (scope-dependencies.svg) from graph-nodes.txt.
BEGIN {
  FS = "|"
  NW = 262; LP = 280; X0 = 18; NH = 58; PITCH = 70; Y0 = 206
  CW = 1980; CH = 1326
  lane[0] = "§3  Rings and matrices"
  lane[1] = "§4  Circuits"
  lane[2] = "§5.1  D  and  §5.1.1"
  lane[3] = "§5.2  D[√2]  and  §5.3  D[i√2]"
  lane[4] = "§5.4  D[i]  and  §5.4.1"
  lane[5] = "Appendix A  (ancilla-free)"
  lane[6] = "§1–§2 summary, other claims"
  fill["sdef"] = "#e3edff"; stroke["sdef"] = "#2f6fd6"
  fill["sthm"] = "#efe7ff"; stroke["sthm"] = "#7448d1"
  fill["step"] = "#f2f3f5"; stroke["step"] = "#8a8f98"
  fill["ext"]  = "#e3f4ef"; stroke["ext"]  = "#1b7f6b"
  fill["note"] = "#fff7d6"; stroke["note"] = "#b8921d"
  printf "<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"%d\" height=\"%d\" viewBox=\"0 0 %d %d\" font-family=\"Segoe UI, Helvetica, Arial, sans-serif\">\n", CW, CH, CW, CH
  print "<defs><marker id=\"arr\" viewBox=\"0 0 10 10\" refX=\"9\" refY=\"5\" markerWidth=\"7\" markerHeight=\"7\" orient=\"auto\"><path d=\"M0,0 L10,5 L0,10 z\" fill=\"#555\"/></marker></defs>"
  printf "<rect x=\"0\" y=\"0\" width=\"%d\" height=\"%d\" fill=\"#ffffff\"/>\n", CW, CH
  print "<text x=\"18\" y=\"34\" font-size=\"22\" font-weight=\"700\" fill=\"#1f2328\">Number-Theoretic Characterizations of Some Restricted Clifford+T Circuits (arXiv:1908.06076): dependency graph</text>"
  print "<text x=\"18\" y=\"58\" font-size=\"13\" fill=\"#444\">Every theorem, lemma and claim in the graph is proved in Lean. Box colour = where its statement lives; the statements in Spec/ were verified against the paper by a human. An arrow means the box below uses the box above; other uses are listed in each box.</text>"
  # legend
  ly = 82
  leg(18,  ly, "sdef", "Definition in Spec/ (human verified)")
  leg(400, ly, "sthm", "Theorem: statement in Spec/Challenge.lean (human verified), proved in Lean")
  leg(940, ly, "ext", "Result from another paper: statement in Spec/Challenge.lean (human verified), proved in Lean")
  leg(18,  ly + 26, "step", "Lemma, or definition outside Spec/: proved in Lean")
  leg(400, ly + 26, "note", "Claim in the text (not numbered): proved in Lean")
  printf "<text x=\"18\" y=\"%d\" font-size=\"12\" font-weight=\"700\" fill=\"#333\">Corrections of the paper and deviations from it are described in FINDINGS.md; the tag in a box (I3, P2, D4) names the entry.</text>\n", ly+69
  printf "<text x=\"880\" y=\"%d\" font-size=\"12\" fill=\"#333\" font-style=\"italic\">italic last line = the paper omits or only sketches the proof; ours is described in FINDINGS.md</text>\n", ly+69
  for (l = 0; l < 7; l++) {
    lx = X0 + l * LP
    printf "<rect x=\"%d\" y=\"%d\" width=\"%d\" height=\"%d\" rx=\"8\" fill=\"#fafbfc\" stroke=\"#e1e4e8\"/>\n", lx - 6, Y0 - 44, NW + 12, CH - Y0 - 20
    printf "<text x=\"%d\" y=\"%d\" font-size=\"14\" font-weight=\"700\" fill=\"#1f2328\">%s</text>\n", lx + 2, Y0 - 18, lane[l]
  }
}
function leg(x, y, r, label) {
  printf "<rect x=\"%d\" y=\"%d\" width=\"30\" height=\"16\" rx=\"3\" fill=\"%s\" stroke=\"%s\" stroke-width=\"1.5\"%s/>", x, y, fill[r], stroke[r], (r == "ext" || r == "note") ? " stroke-dasharray=\"4 3\"" : ""
  printf "<text x=\"%d\" y=\"%d\" font-size=\"12\" fill=\"#333\">%s</text>\n", x + 38, y + 13, label
}
/^#/ || NF < 8 { next }
{
  l = $1; r = $2; role = $3; flags = "," $4 ","; title = $5; l2 = $6; l3 = $7; arrow = $8; tags = $9
  x = X0 + l * LP; y = Y0 + r * PITCH
  omit = index(flags, ",omit,") > 0
  sw = (role == "sthm") ? 2 : 1.3
  sc = stroke[role]
  fc = fill[role]
  dash = (role == "ext" || role == "note") ? " stroke-dasharray=\"5 3\"" : ""
  if (arrow == 1) {
    printf "<line x1=\"%d\" y1=\"%d\" x2=\"%d\" y2=\"%d\" stroke=\"#555\" stroke-width=\"1.4\" marker-end=\"url(#arr)\"/>\n", x + NW/2, y - PITCH + NH, x + NW/2, y - 1
  }
  printf "<rect x=\"%d\" y=\"%d\" width=\"%d\" height=\"%d\" rx=\"6\" fill=\"%s\" stroke=\"%s\" stroke-width=\"%s\"%s/>\n", x, y, NW, NH, fc, sc, sw, dash
  tx = x + 9
  printf "<text x=\"%d\" y=\"%d\" font-size=\"12\" font-weight=\"700\" fill=\"#1f2328\">%s</text>\n", tx, y + 17, title
  if (tags != "") printf "<text x=\"%d\" y=\"%d\" font-size=\"11\" font-weight=\"700\" fill=\"#9a6700\" text-anchor=\"end\">%s</text>\n", x + NW - 8, y + 17, tags
  printf "<text x=\"%d\" y=\"%d\" font-size=\"10.5\" fill=\"#24292f\">%s</text>\n", tx, y + 33, l2
  col = "#57606a"
  sty = omit ? " font-style=\"italic\"" : ""
  if (index(l3, "sketch") == 1 || index(l3, "no proof") == 1) sty = " font-style=\"italic\""
  printf "<text x=\"%d\" y=\"%d\" font-size=\"10\" fill=\"%s\"%s>%s</text>\n", tx, y + 49, col, sty, l3
}
END {
  printf "<text x=\"18\" y=\"%d\" font-size=\"12\" fill=\"#555\">Source: arXiv:1908.06076v3. Numbering follows the paper. Dependencies are those of the proofs; where the Lean proof differs from the paper, FINDINGS.md says how.</text>\n", CH - 14
  print "</svg>"
}
