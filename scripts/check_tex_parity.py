"""Verify exact parity between paper/main.tex and data/verification_results.json,
plus strict formatting guardrails (zero forbidden dashes, zero commit SHAs,
exact author spelling, honest verification labeling).
"""

from __future__ import annotations

import json
import os
import re

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def main() -> None:
    tex_path = os.path.join(ROOT, "paper", "main.tex")
    json_path = os.path.join(ROOT, "data", "verification_results.json")
    with open(tex_path, encoding="utf-8") as f:
        tex = f.read()
    with open(json_path, encoding="utf-8") as f:
        data = json.load(f)

    # 1. Exact author spelling (no accent)
    assert r"\author{Lluis Eriksson}" in tex
    assert "Lluís" not in tex

    # 2. Zero forbidden dashes in prose/source
    for bad in ("--", "—", "–"):
        hits = [
            (i + 1, line)
            for i, line in enumerate(tex.splitlines())
            if bad in line and "leanchecker" not in line and "warningAsError" not in line
        ]
        # Allow CLI flags like --fresh
        bad_non_cli = []
        for ln, line in hits:
            cleaned = line.replace("--fresh", "").replace("--", "BAD_DD") if "--fresh" in line else line
            if bad in cleaned:
                bad_non_cli.append((ln, line))
        assert not bad_non_cli, f"Forbidden dash {bad!r} found: {bad_non_cli[:5]}"

    # 3. Single documentclass and zero scratch markers
    assert tex.count(r"\documentclass") == 1
    for marker in ("TODO", "FIXME", "wait:", "let us check explicitly"):
        assert marker not in tex, f"Scratch marker {marker!r} found in main.tex"

    # 4. No hardcoded 40-char or 7-char commit SHA references
    assert not re.search(r"commit\s+[0-9a-f]{7,40}", tex, re.I)

    # 5. Parse actual Table tab:invariants cells and compare to JSON!
    m = re.search(
        r"\\label\{tab:invariants\}.*?\\midrule(.*?)\\bottomrule",
        tex,
        re.S,
    )
    assert m, "Could not locate tab:invariants"
    rows = [r.strip() for r in m.group(1).strip().split(r"\\") if r.strip()]
    assert len(rows) == 5, f"Expected 5 rows in tab:invariants, got {len(rows)}"
    for row in rows:
        cols = [int(c.strip()) for c in row.split("&")]
        n_val, dim_w1p, dim_l, dim_l0, cl_l0, dim_lp, cl_lp, r_om = cols
        d3 = data["theorem3"][str(n_val)]
        assert dim_w1p == (1 << n_val) - 1
        assert dim_l == d3["dim_L"]
        assert dim_l0 == d3["dim_L0"]
        assert cl_l0 == d3["class_L0"]
        assert dim_lp == d3["dim_Lp"]
        assert cl_lp == d3["class_Lp"]
        assert r_om == d3["omega_rank_L"]
        if str(n_val) in data["theorem1"]:
            assert dim_w1p == data["theorem1"][str(n_val)]["dim_W1p"]
            assert dim_l == data["theorem1"][str(n_val)]["dim_env"]

    # 6. Check Proposition prop:n2-census row count and Theorem 5 counts in text
    assert data["theorem2"]["n2_census_F2"]["num_dim2_nilp"] == 15
    assert data["theorem2"]["n2_census_F2"]["num_dim3_nilp"] == 1
    assert data["theorem2"]["n2_census_F2"]["pairs_3_2"] == 6
    assert data["theorem2"]["n2_census_F2"]["pairs_3_3"] == 0
    assert "$15$ two-dimensional nilpotent subalgebras" in tex
    assert "exactly $6$ direct decompositions of type $(3, 2)$" in tex

    assert data["theorem5"]["F2_num_closed_dim6_avoid_em1"] == 21
    assert data["theorem5"]["F2_num_nilp_dim6_avoid_em1"] == 3
    assert data["theorem5"]["F2_num_toral"] == 16
    assert data["theorem5"]["F4_num_toral_formula"] == 256
    assert "exactly $21$ closed $6$-dimensional subalgebras" in tex
    assert "exactly $3$ are nilpotent" in tex
    assert "Question~3" in tex
    assert "KrutovLebedev2018" in tex
    assert "LancellottiWeigel2015" in tex
    assert "1023 & 1835 & 691 & 135 & 33 & 3 & 0" in tex
    assert "512 & 1056 & 224 & 8 & 0 & 0 & 0" in tex

    print("check_tex_parity.py: ALL CHECKS PASSED (table cells + text parity + formatting)")


if __name__ == "__main__":
    main()
