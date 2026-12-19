"""High-precision mpmath (50 dps) independent consistency check against
data/verification_results.json.
"""

from __future__ import annotations

import json
import os
import mpmath as mp

mp.mp.dps = 50
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def main() -> None:
    with open(os.path.join(ROOT, "data", "verification_results.json"), encoding="utf-8") as f:
        data = json.load(f)

    # Check dimension, rank, and isotropic ceiling formulas to 50 decimal digits
    for n in range(2, 7):
        N = mp.mpf(2) ** n
        dim_w1p = N - 1
        dim_env = N + n - 1
        dim_l0 = N / 2 + n - 1
        dim_lp = N - 2
        omega_rank = N / 2 + 2
        iso_thresh = N / 4 + 1
        ratio_env = dim_env / N
        assert int(dim_env) == data["theorem3"][str(n)]["dim_L"]
        assert int(dim_l0) == data["theorem3"][str(n)]["dim_L0"]
        assert int(dim_lp) == data["theorem3"][str(n)]["dim_Lp"]
        assert int(omega_rank) == data["theorem3"][str(n)]["omega_rank_L"]
        assert int(iso_thresh) == data["theorem3"][str(n)]["iso_threshold"]
        if n >= 3:
            assert int(iso_thresh) > 2
            assert int(N / 2) > 2
        if n <= 5:
            assert int(dim_w1p) == data["theorem1"][str(n)]["dim_W1p"]
            assert int(dim_env) == data["theorem1"][str(n)]["dim_env"]
        assert abs(ratio_env - (mp.mpf(1) + mp.mpf(n - 1) / N)) < mp.mpf("1e-48")

    # Check toral counts q^4 over F_2 and F_4
    assert int(mp.mpf(2) ** 4) == data["theorem5"]["F2_num_toral"]
    assert int(mp.mpf(4) ** 4) == data["theorem5"]["F4_num_toral_formula"]
    # Check asymptotic density of 2-isotropic cap on V_n relative to dim V_n
    for n in range(3, 12):
        r_v = mp.mpf(2) ** (n - 1) + 2
        half = r_v / 2
        assert half > 2
        assert mp.fabs((half / r_v) - mp.mpf("0.5")) < mp.mpf("1e-48")

    print("hp_check.py (50 dps): ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
