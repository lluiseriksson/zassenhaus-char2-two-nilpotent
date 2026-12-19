"""pytest suite (-W error clean) for zassenhaus-char2-two-nilpotent."""

from __future__ import annotations

import json
import os
import sys

import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "src"))
from zassenhaus_char2 import ZassenhausEnv, binom_mod2


def test_lucas_identities() -> None:
    for n in range(2, 7):
        N = 1 << n
        for k in range(1, N):
            assert binom_mod2(N, k) == 0
        for i in range(0, N // 2):
            assert binom_mod2(N - 2, 2 * i) == 1
            assert binom_mod2(N - 2, 2 * i + 1) == 0
    for m in range(1, 20):
        for r in range(m):
            assert binom_mod2(2 * m, 2 * r + 1) == 0


def test_dimensions_and_two_map() -> None:
    for n in range(2, 6):
        env = ZassenhausEnv(n)
        assert env.dim == (1 << n) + n - 1
        assert env.sq(1 << env.idx_e(-1)) == (1 << env.idx_d(1))
        assert env.sq(1 << env.idx_e(0)) == (1 << env.idx_e(0))
        assert env.sq(1 << env.idx_d(n - 1)) == 0
        for k in range(1, n - 1):
            assert env.sq(1 << env.idx_d(k)) == (1 << env.idx_d(k + 1))
        for k in range(1, n):
            assert env.sq(1 << env.idx_e((1 << k) - 1)) == (
                1 << env.idx_e((1 << (k + 1)) - 2)
            )


def test_bad_n_raises() -> None:
    with pytest.raises(ValueError):
        ZassenhausEnv(1)


def test_petravchuk_n2() -> None:
    env = ZassenhausEnv(2)
    N_pet = [
        (1 << env.idx_e(0)) | (1 << env.idx_e(-1)) | (1 << env.idx_d(1)),
        (1 << env.idx_e(0)) | (1 << env.idx_e(1)) | (1 << env.idx_e(2)),
    ]
    M_pet = [1 << env.idx_d(1), 1 << env.idx_e(0), 1 << env.idx_e(2)]
    assert env.nilpotency_class(N_pet) == 1
    assert env.nilpotency_class(M_pet) == 2
    assert len(env.span_pivots(N_pet + M_pet)) == 5


def test_n3_three_dim6_nilp_subalgebras() -> None:
    env = ZassenhausEnv(3)
    K0 = [1 << env.idx_e(i) for i in (0, 2, 4, 6)] + [
        1 << env.idx_d(1),
        1 << env.idx_d(2),
    ]
    K1 = [
        (1 << env.idx_e(0)) | (1 << env.idx_e(5)),
        1 << env.idx_e(2),
        1 << env.idx_e(4),
        1 << env.idx_e(6),
        (1 << env.idx_d(1)) | (1 << env.idx_e(3)),
        (1 << env.idx_d(2)) | (1 << env.idx_e(1)),
    ]
    Lp = [1 << env.idx_e(i) for i in range(1, 7)]
    assert env.nilpotency_class(K0) == 4
    assert env.nilpotency_class(K1) == 4
    assert env.nilpotency_class(Lp) == 3
    assert len({env.rref_canonical(K0), env.rref_canonical(K1), env.rref_canonical(Lp)}) == 3


def test_verification_json_present_and_clean() -> None:
    p = os.path.join(ROOT, "data", "verification_results.json")
    assert os.path.isfile(p)
    with open(p, encoding="utf-8") as f:
        d = json.load(f)
    assert d["ast_audit"]["verify_zero_float_py"] == [0, 0, 0]
    assert d["ast_audit"]["zassenhaus_char2_py"] == [0, 0, 0]
    assert d["theorem2"]["n2_census_F2"]["pairs_3_2"] == 6
    assert d["theorem2"]["n2_census_F2"]["pairs_3_3"] == 0
    assert d["theorem4"]["branch2_tr_M3"] == 1
    assert d["theorem4"]["n3_allfields_CW_abelian_verified"] is True
    assert d["theorem4"]["n3_allfields_phi_equations_verified"] is True
    assert d["theorem3"]["3"]["omega_tilde_verified"] is True
    assert d["theorem3"]["3"]["dim_pi_V_K0"] == 2
    assert d["theorem3"]["3"]["dim_pi_V_K1"] == 4
    assert d["theorem3"]["4"]["dim_pi_V_K1"] == 5
    assert d["theorem5"]["solver_encoding"] == "normalizer_extension_and_direct_complement"
    assert d["theorem5"]["F2_decomposition_exists"] is False
    assert d["theorem5"]["F2_num_closed_dim6_avoid_em1"] == 21
    assert d["theorem5"]["F2_num_nilp_dim6_avoid_em1"] == 3
    assert d["theorem5"]["F2_nilp_census_all"] == {
        "1": 1023,
        "2": 1835,
        "3": 691,
        "4": 135,
        "5": 33,
        "6": 3,
        "7": 0,
    }
    assert d["theorem5"]["F2_nilp_census_with_em1"] == {
        "1": 512,
        "2": 1056,
        "3": 224,
        "4": 8,
        "5": 0,
        "6": 0,
        "7": 0,
    }
    assert d["theorem5"]["F4_K0_K1_Lp_complement_exists"] is False
    for status in d["theorem5"]["solver_statuses"].values():
        assert status in ("sat", "unsat")
