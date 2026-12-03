# Generates the full-paper dependency graph SVG from graph-nodes.txt.
BEGIN {
  FS = "|"
  NW = 262; LP = 280; X0 = 18; NH = 58; PITCH = 70; Y0 = 214
  CW = 1980; CH = 1330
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
  fill["ext"]  = "#fde9e9"; stroke["ext"]  = "#cf3a3a"
  fill["note"] = "#fff7d6"; stroke["note"] = "#b8921d"
  printf "<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"%d\" height=\"%d\" viewBox=\"0 0 %d %d\" font-family=\"Segoe UI, Helvetica, Arial, sans-serif\">\n", CW, CH, CW, CH
  print "<defs><marker id=\"arr\" viewBox=\"0 0 10 10\" refX=\"9\" refY=\"5\" markerWidth=\"7\" markerHeight=\"7\" orient=\"auto\"><path d=\"M0,0 L10,5 L0,10 z\" fill=\"#555\"/></marker></defs>"
  printf "<rect x=\"0\" y=\"0\" width=\"%d\" height=\"%d\" fill=\"#ffffff\"/>\n", CW, CH
  print "<text x=\"18\" y=\"34\" font-size=\"22\" font-weight=\"700\" fill=\"#1f2328\">Full paper (arXiv:1908.06076): what has to be defined, stated and proved</text>"
  print "<text x=\"18\" y=\"58\" font-size=\"13\" fill=\"#444\">Planning only. Box colour = who checks it (proposal: main theorems in Spec, lemmas as proof steps). Orange stripe = needs the circuit model. Arrow = used by the box below in the same lane; cross-lane uses are listed in each box.</text>"
  # legend
  ly = 82
  leg(18,   ly, "sdef", "Spec definition: human checks against paper")
  leg(398,  ly, "sthm", "Spec theorem statement: human checks")
  leg(738,  ly, "step", "Proof step: checked by Lean only")
  leg(1038, ly, "ext",  "Cited result, not proved in the paper")
  leg(1378, ly, "note", "Claim / remark (not a numbered result)")
  printf "<rect x=\"18\" y=\"%d\" width=\"30\" height=\"16\" rx=\"3\" fill=\"#c9f0d4\" stroke=\"#1a7f37\" stroke-width=\"3\"/><text x=\"56\" y=\"%d\" font-size=\"12\" font-weight=\"700\" fill=\"#1a7f37\">Green box + DONE = proved in Lean</text>\n", ly+30, ly+43
  printf "<rect x=\"250\" y=\"%d\" width=\"30\" height=\"16\" rx=\"3\" fill=\"#ffffff\" stroke=\"#1a7f37\" stroke-width=\"2.5\" stroke-dasharray=\"5 3\"/><text x=\"288\" y=\"%d\" font-size=\"12\" fill=\"#1a7f37\">dashed green + PARTLY = partly done</text>\n", ly+30, ly+43
  printf "<rect x=\"518\" y=\"%d\" width=\"8\" height=\"16\" fill=\"#ee8a2a\"/><text x=\"534\" y=\"%d\" font-size=\"12\" fill=\"#333\">Orange stripe = circuit level (needs a Lean model of circuits)</text>\n", ly+30, ly+43
  printf "<text x=\"938\" y=\"%d\" font-size=\"12\" fill=\"#a4262c\">⚠ = suspected paper issue (verified against the LaTeX; for you to confirm)</text>\n", ly+43
  printf "<text x=\"1498\" y=\"%d\" font-size=\"12\" fill=\"#333\" font-style=\"italic\">italic last line = proof omitted or only sketched in the paper</text>\n", ly+43
  for (l = 0; l < 7; l++) {
    lx = X0 + l * LP
    printf "<rect x=\"%d\" y=\"%d\" width=\"%d\" height=\"%d\" rx=\"8\" fill=\"#fafbfc\" stroke=\"#e1e4e8\"/>\n", lx - 6, Y0 - 44, NW + 12, CH - Y0 - 20
    printf "<text x=\"%d\" y=\"%d\" font-size=\"14\" font-weight=\"700\" fill=\"#1f2328\">%s</text>\n", lx + 2, Y0 - 18, lane[l]
  }
}
function badge(x, y, w, bg, fg, label) {
  printf "<rect x=\"%d\" y=\"%d\" width=\"%d\" height=\"16\" rx=\"8\" fill=\"%s\" stroke=\"#1a7f37\" stroke-width=\"1.5\"/>", x, y, w, bg
  printf "<text x=\"%d\" y=\"%d\" font-size=\"10\" font-weight=\"700\" fill=\"%s\" text-anchor=\"middle\">%s</text>\n", x + w/2, y + 12, fg, label
}
function leg(x, y, r, label) {
  printf "<rect x=\"%d\" y=\"%d\" width=\"30\" height=\"16\" rx=\"3\" fill=\"%s\" stroke=\"%s\" stroke-width=\"1.5\"%s/>", x, y, fill[r], stroke[r], (r == "ext" || r == "note") ? " stroke-dasharray=\"4 3\"" : ""
  printf "<text x=\"%d\" y=\"%d\" font-size=\"12\" fill=\"#333\">%s</text>\n", x + 38, y + 13, label
}
/^#/ || NF < 8 { next }
{
  l = $1; r = $2; role = $3; flags = "," $4 ","; title = $5; l2 = $6; l3 = $7; arrow = $8
  x = X0 + l * LP; y = Y0 + r * PITCH
  done = index(flags, ",done,") > 0
  circ = index(flags, ",c,") > 0
  iss = index(flags, ",issue,") > 0
  omit = index(flags, ",omit,") > 0
  part = index(flags, ",part,") > 0
  sw = (role == "sthm") ? 2 : 1.3
  sc = stroke[role]
  fc = fill[role]
  dash = (role == "ext" || role == "note") ? " stroke-dasharray=\"5 3\"" : ""
  if (done) { sc = "#1a7f37"; sw = 3.5; fc = "#c9f0d4"; dash = "" }
  if (part) { sc = "#1a7f37"; sw = 2.5; dash = " stroke-dasharray=\"6 3\"" }
  if (arrow == 1) {
    printf "<line x1=\"%d\" y1=\"%d\" x2=\"%d\" y2=\"%d\" stroke=\"#555\" stroke-width=\"1.4\" marker-end=\"url(#arr)\"/>\n", x + NW/2, y - PITCH + NH, x + NW/2, y - 1
  }
  printf "<rect x=\"%d\" y=\"%d\" width=\"%d\" height=\"%d\" rx=\"6\" fill=\"%s\" stroke=\"%s\" stroke-width=\"%s\"%s/>\n", x, y, NW, NH, fc, sc, sw, dash
  if (done) badge(x + NW - 50, y + 5, 45, "#1a7f37", "#ffffff", "DONE")
  if (part) badge(x + NW - 56, y + 5, 51, "#ffffff", "#1a7f37", "PARTLY")
  tx = x + 9
  if (circ) { printf "<rect x=\"%d\" y=\"%d\" width=\"6\" height=\"%d\" rx=\"2\" fill=\"#ee8a2a\"/>\n", x + 1, y + 1, NH - 2; tx = x + 13 }
  printf "<text x=\"%d\" y=\"%d\" font-size=\"12\" font-weight=\"700\" fill=\"#1f2328\">%s</text>\n", tx, y + 17, title
  printf "<text x=\"%d\" y=\"%d\" font-size=\"10.5\" fill=\"#24292f\">%s</text>\n", tx, y + 33, l2
  col = iss ? "#a4262c" : "#57606a"
  sty = omit ? " font-style=\"italic\"" : ""
  pre = iss ? "⚠ " : ""
  if (index(l3, "sketch") == 1 || index(l3, "no proof") == 1) sty = " font-style=\"italic\""
  printf "<text x=\"%d\" y=\"%d\" font-size=\"10\" fill=\"%s\"%s>%s%s</text>\n", tx, y + 49, col, sty, pre, l3
}
END {
  printf "<text x=\"18\" y=\"%d\" font-size=\"12\" fill=\"#555\">Source: arXiv:1908.06076v3 LaTeX (restricted.tex). Numbering follows the paper. Dependencies come from the proofs as written; the appendix circuit diagrams still need a detailed read.</text>\n", CH - 14
  print "</svg>"
}
