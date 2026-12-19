"""Exact zero-float verification suite for:
  On Two-Nilpotent Decompositions of Characteristic-Two Zassenhaus Algebras
  and Their 2-Envelopes (Lluis Eriksson, 2026).

Strictly zero floating-point operations (AST-checked).
"""

from __future__ import annotations

import ast
import json
import os
import sys
from itertools import combinations

import sympy as sp
import z3

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "src"))
from zassenhaus_char2 import ZassenhausEnv, binom_mod2


def gf2_rank(rows: list[int]) -> int:
    piv: dict[int, int] = {}
    for r in rows:
        x = r
        while x:
            hb = x.bit_length() - 1
            if hb in piv:
                x ^= piv[hb]
            else:
                piv[hb] = x
                break
    return len(piv)


def xor_list(xs: list[z3.BoolRef]) -> z3.BoolRef:
    res: z3.BoolRef = z3.BoolVal(False)
    for x in xs:
        res = z3.Xor(res, x)
    return res


def z3_br(
    u: list[z3.BoolRef],
    v: list[z3.BoolRef],
    br_t: list[list[list[int]]],
    dim: int,
) -> list[z3.BoolRef]:
    out: list[z3.BoolRef] = []
    for c in range(dim):
        terms = [
            z3.And(u[a], v[b])
            for a in range(dim)
            for b in range(dim)
            if br_t[a][b][c]
        ]
        out.append(xor_list(terms))
    return out


def verify_theorem1_structure() -> dict:
    """Verify faithful Der(O(1;n)) realization, Jacobi, derived alg, [2]-map for n=2..5."""
    out = {}
    for n in [2, 3, 4, 5]:
        env = ZassenhausEnv(n)
        N, dim = env.N, env.dim
        basis_mats = [env.deriv_matrix(1 << i) for i in range(dim)]
        packed = []
        for mat in basis_mats:
            v = 0
            for m in range(N):
                v |= mat[m] << (m * N)
            packed.append(v)
        assert gf2_rank(packed) == dim, f"Basis not linearly independent at n={n}"

        for a in range(dim):
            for b in range(a + 1, dim):
                ab = env.compose_mat(basis_mats[a], basis_mats[b])
                ba = env.compose_mat(basis_mats[b], basis_mats[a])
                comm = [ab[m] ^ ba[m] for m in range(N)]
                exp_mat = env.deriv_matrix(env.br[a][b])
                assert comm == exp_mat, f"Bracket mismatch n={n}: {a}, {b}"
            sq_mat = env.compose_mat(basis_mats[a], basis_mats[a])
            exp_sq = env.deriv_matrix(env.sq_tab[a])
            assert sq_mat == exp_sq, f"Square mismatch n={n}: {a}"

        comm_vecs = []
        for a in range(dim):
            for b in range(a + 1, dim):
                if env.br[a][b]:
                    comm_vecs.append(env.br[a][b])
        w1p_expected = tuple(1 << a for a in range(N - 1))
        assert env.rref_canonical(comm_vecs) == w1p_expected, f"[L,L] != W_1'({n})"

        for k in range(1, N):
            assert binom_mod2(N, k) == 0

        if n <= 4:
            for a in range(dim):
                for b in range(a + 1, dim):
                    for c in range(b + 1, dim):
                        j = (
                            env.bracket(1 << a, env.br[b][c])
                            ^ env.bracket(1 << b, env.br[c][a])
                            ^ env.bracket(1 << c, env.br[a][b])
                        )
                        assert j == 0, f"Jacobi failed n={n}: {a},{b},{c}"

        out[str(n)] = {
            "dim_W1p": N - 1,
            "dim_env": dim,
            "codim_derived": dim - (N - 1),
            "faithful_rank": dim,
            "jacobi_verified": n <= 4,
            "nonzero_squares": [
                [env.names[i], env.fmt(env.sq_tab[i])]
                for i in range(dim)
                if env.sq_tab[i]
            ],
        }
    return out


def verify_theorem2_w1p_and_n2() -> dict:
    """Verify W_1'(n) valuation property (n=2..5) and complete n=2 F_2 census."""
    w1p_checks = {}
    for n in [2, 3, 4, 5]:
        env = ZassenhausEnv(n)
        for i in range(0, env.N - 2):
            assert env.bracket(1 << env.idx_e(-1), 1 << env.idx_e(i)) == (
                1 << env.idx_e(i - 1)
            )
        assert env.bracket(1 << env.idx_e(0), 1 << env.idx_e(1)) == (1 << env.idx_e(1))
        w1p_checks[str(n)] = {"dim": env.N - 1, "shift_verified": True}

    env2 = ZassenhausEnv(2)
    N_pet = [
        (1 << env2.idx_e(0)) | (1 << env2.idx_e(-1)) | (1 << env2.idx_d(1)),
        (1 << env2.idx_e(0)) | (1 << env2.idx_e(1)) | (1 << env2.idx_e(2)),
    ]
    M_pet = [
        1 << env2.idx_d(1),
        1 << env2.idx_e(0),
        1 << env2.idx_e(2),
    ]
    assert env2.nilpotency_class(N_pet) == 1
    assert env2.nilpotency_class(M_pet) == 2
    assert len(env2.span_pivots(N_pet + M_pet)) == 5
    assert env2.sq(N_pet[0]) == N_pet[0]
    assert env2.sq(N_pet[1]) == N_pet[1]
    assert env2.bracket(N_pet[0], N_pet[1]) == 0

    d2 = env2.dim
    nilp: dict[int, set[tuple[int, ...]]] = {2: set(), 3: set(), 4: set()}
    for k in (2, 3, 4):
        for S in combinations(range(d2), k):
            free = [j for j in range(d2) if j not in S]
            var_pos = [(r, j) for r, p in enumerate(S) for j in free if j > p]
            for mask in range(1 << len(var_pos)):
                bs = [1 << p for p in S]
                for bit, (r, j) in enumerate(var_pos):
                    if (mask >> bit) & 1:
                        bs[r] |= 1 << j
                if env2.nilpotency_class(bs) >= 1:
                    nilp[k].add(tuple(bs))

    pairs_32 = 0
    for s3 in nilp[3]:
        for s2 in nilp[2]:
            if len(env2.span_pivots(list(s3) + list(s2))) == 5:
                pairs_32 += 1
    pairs_33 = 0
    l3 = list(nilp[3])
    for i in range(len(l3)):
        for j in range(i + 1, len(l3)):
            if len(env2.span_pivots(list(l3[i]) + list(l3[j]))) == 5:
                pairs_33 += 1

    e0_bit = 1 << env2.idx_e(0)
    all_3_contain_e0 = all(
        env2.in_span(env2.span_pivots(list(s3)), e0_bit) for s3 in nilp[3]
    )
    assert all_3_contain_e0
    assert all(env2.nilpotency_class(list(s2)) == 1 for s2 in nilp[2])
    assert len(nilp[4]) == 0

    return {
        "w1p_checks": w1p_checks,
        "n2_census_F2": {
            "num_dim2_nilp": len(nilp[2]),
            "num_dim3_nilp": len(nilp[3]),
            "num_dim4_nilp": len(nilp[4]),
            "pairs_3_2": pairs_32,
            "pairs_3_3": pairs_33,
            "all_dim3_contain_e0": all_3_contain_e0,
            "petravchuk_verified": True,
        },
    }


def verify_theorem3_omega_and_families() -> dict:
    """Verify omega_n ranks, K_lambda family (symbolic lam), K_lam ~= L_0, and L_+ class."""
    lam = sp.Symbol("lam")
    res = {}
    for n in [2, 3, 4, 5, 6]:
        env = ZassenhausEnv(n)
        N, dim = env.N, env.dim
        target = env.idx_e(N - 4)
        for a in range(dim):
            for b in range(dim):
                actual = (env.br[a][b] >> target) & 1
                exp = 0
                if (a == env.idx_d(1) and b == env.idx_e(N - 2)) or (
                    b == env.idx_d(1) and a == env.idx_e(N - 2)
                ):
                    exp = 1
                elif a < N and b < N:
                    ia, ib = a - 1, b - 1
                    if ia + ib == N - 4 and (ia % 2 != 0):
                        exp = 1
                assert actual == exp, f"omega mismatch n={n}: {a}, {b}"
        omega_full = [
            sum((((env.br[a][b] >> target) & 1) << b) for b in range(dim))
            for a in range(dim)
        ]
        r_full = gf2_rank(omega_full)
        assert r_full == (N // 2) + 2

        L0 = [1 << a for a in range(N) if (a - 1) % 2 == 0] + [
            1 << a for a in range(N, dim)
        ]
        L1 = [1 << a for a in range(N) if (a - 1) % 2 == 1]
        Lp = [1 << a for a in range(2, N)]
        c_L0 = env.nilpotency_class(L0)
        c_Lp = env.nilpotency_class(Lp)
        assert c_L0 == N // 2
        assert c_Lp == 2 * n - 3

        def omega_rank_on(basis: list[int]) -> int:
            mat = [
                sum(
                    (((env.bracket(u, v) >> target) & 1) << j)
                    for j, v in enumerate(basis)
                )
                for u in basis
            ]
            return gf2_rank(mat)

        r_L0 = omega_rank_on(L0)
        r_L1 = omega_rank_on(L1)
        assert r_L0 == 2
        assert r_L1 == N // 2

        entry: dict = {
            "dim_L": dim,
            "omega_rank_L": r_full,
            "dim_L0": len(L0),
            "class_L0": c_L0,
            "omega_rank_L0": r_L0,
            "omega_rank_L1": r_L1,
            "dim_Lp": len(Lp),
            "class_Lp": c_Lp,
            "iso_threshold": (N // 4) + 1,
        }

        if n in (3, 4, 5):
            def pl(e):
                return sp.Poly(e, lam, domain=sp.GF(2)).as_expr()

            def brl(u, v):
                out = [sp.Integer(0)] * dim
                for a in range(dim):
                    if u[a] == 0:
                        continue
                    for b in range(dim):
                        if v[b] == 0:
                            continue
                        for c in range(dim):
                            if env.br_tensor[a][b][c]:
                                out[c] += u[a] * v[b]
                return [pl(x) for x in out]

            def unit(i):
                return [sp.Integer(1 if k == i else 0) for k in range(dim)]

            t = [pl(unit(1)[m] + lam * unit(N - 2)[m]) for m in range(dim)]
            assert env.sq_tab[1] == (1 << 1)
            assert env.sq_tab[N - 2] == 0
            assert env.bracket(1 << 1, 1 << (N - 2)) == (1 << (N - 2))

            evens = [unit(env.idx_e(2 * j)) for j in range(1, N // 2)]
            Ds = []
            for k in range(1, n):
                p = 1 << k
                dv = [
                    pl(unit(env.idx_d(k))[m] + lam * unit(env.idx_e(N - 3 - p))[m])
                    for m in range(dim)
                ]
                if n == 3 and k == 2:
                    dv = [pl(dv[m] + lam**2 * unit(env.idx_e(6))[m]) for m in range(dim)]
                Ds.append((k, dv))
            K_basis = [t] + evens + [dv for _, dv in Ds]
            assert all(all(x == 0 for x in brl(t, b)) for b in K_basis)
            assert all(all(x == 0 for x in brl(u, v)) for u in evens for v in evens)
            for i in range(len(Ds)):
                for j in range(i + 1, len(Ds)):
                    assert all(x == 0 for x in brl(Ds[i][1], Ds[j][1]))
            for k, dv in Ds:
                p = 1 << k
                for j in range(1, N // 2):
                    idx_e = 2 * j
                    w = brl(dv, unit(env.idx_e(idx_e)))
                    if idx_e - p == 0:
                        exp = t
                    elif idx_e - p > 0:
                        exp = unit(env.idx_e(idx_e - p))
                    else:
                        exp = [sp.Integer(0)] * dim
                    assert w == exp
            for u_b in K_basis:
                for v_b in K_basis:
                    val = brl(u_b, v_b)[target]
                    is_pair = (u_b == Ds[0][1] and v_b == evens[-1]) or (
                        v_b == Ds[0][1] and u_b == evens[-1]
                    )
                    assert val == (sp.Integer(1) if is_pair else sp.Integer(0))
            L1_K = [
                [pl(unit(0)[m] + lam * unit(env.idx_e(N - 4))[m]) for m in range(dim)]
            ] + [unit(env.idx_e(2 * j - 1)) for j in range(1, N // 2)]
            for b in L1_K:
                assert brl(t, b) == b
            for i in range(N // 2):
                for j in range(N // 2):
                    val = brl(L1_K[i], L1_K[j])[target]
                    assert val == (
                        sp.Integer(1) if i + j == (N // 2) - 1 else sp.Integer(0)
                    )
            entry["K_lambda_iso_L0_verified"] = True
            entry["K_lambda_omega_rank_2_verified"] = True
            entry["L1_K_lambda_omega_J_verified"] = True
            # Verify repaired functional f_lam = e_{N-4}^* + lam * e_{-1}^* and omega_tilde
            # Also verify exact dim pi_{V_n}(K_lam): 2 for lam=0, n+1 for lam != 0
            def omega_tilde_val(u, v):
                buv = brl(u, v)
                return pl(buv[target] + lam * buv[0])
            for ub in K_basis:
                for wb in L1_K:
                    assert omega_tilde_val(ub, wb) == 0
            for i_u, ub in enumerate(K_basis):
                for j_v, vb in enumerate(K_basis):
                    val = omega_tilde_val(ub, vb)
                    is_pair = (ub == Ds[0][1] and vb == evens[-1]) or (
                        vb == Ds[0][1] and ub == evens[-1]
                    )
                    assert val == (sp.Integer(1) if is_pair else sp.Integer(0))
            for i_u in range(N // 2):
                for j_v in range(N // 2):
                    val = omega_tilde_val(L1_K[i_u], L1_K[j_v])
                    assert val == (
                        sp.Integer(1) if i_u + j_v == (N // 2) - 1 else sp.Integer(0)
                    )
            V_idx = [env.idx_e(2 * i - 1) for i in range(N // 2)] + [
                env.idx_d(1),
                env.idx_e(N - 2),
            ]
            def rk_eval(val_lam: int) -> int:
                rows = []
                for ub in K_basis:
                    row = 0
                    for pos, c in enumerate(V_idx):
                        v_int = int(ub[c].subs(lam, val_lam)) & 1
                        if v_int:
                            row |= 1 << pos
                    rows.append(row)
                return gf2_rank(rows)
            d_pi_0 = rk_eval(0)
            d_pi_1 = rk_eval(1)
            assert d_pi_0 == 2 and d_pi_1 == n + 1
            entry["dim_pi_V_K0"] = d_pi_0
            entry["dim_pi_V_K1"] = d_pi_1
            entry["omega_tilde_verified"] = True
            # Verify corrected radical ker(omega_n) = span{e_0, e_2, ..., e_{N-4}, d_2, ..., d_{n-1}}
            ker_basis = [env.idx_e(2 * j) for j in range(0, (N // 2) - 1)] + [
                env.idx_d(k) for k in range(2, n)
            ]
            assert len(ker_basis) == dim - r_full
            for kb in ker_basis:
                for b in range(dim):
                    assert ((env.br[kb][b] >> target) & 1) == 0
            entry["ker_omega_dim"] = len(ker_basis)
            entry["ker_omega_verified"] = True
        res[str(n)] = entry
    return res


def verify_theorem4_symbolic_toral() -> dict:
    """Symbolic verification over GF(2)[a, c1, c3, c5] of Theorem 4 for W_1'(3)^[2]."""
    env = ZassenhausEnv(3)
    dim = env.dim
    a, c1, c3, c5, x = sp.symbols("a c1 c3 c5 x")
    sq_map = {0: 8, 1: 1, 2: 3, 4: 7, 8: 9}

    def p_all(e):
        return sp.Poly(e, a, c1, c3, c5, domain=sp.GF(2)).as_expr()

    def p1(e):
        return sp.Poly(e, c1, c3, c5, domain=sp.GF(2)).as_expr()

    def br_s(u, v, proj):
        out = [sp.Integer(0)] * dim
        for i in range(dim):
            if u[i] == 0:
                continue
            for j in range(dim):
                if v[j] == 0:
                    continue
                for c in range(dim):
                    if env.br_tensor[i][j][c]:
                        out[c] += u[i] * v[j]
        return [proj(z) for z in out]

    def unit(i):
        return [sp.Integer(1 if k == i else 0) for k in range(dim)]

    vt0 = [
        sp.Integer(0),
        sp.Integer(1),
        c1,
        c1**2,
        c3,
        c1 * c3,
        c5,
        c3**2,
        sp.Integer(0),
        sp.Integer(0),
    ]
    for c in range(dim):
        lhs = sp.Integer(0)
        for i, j in sq_map.items():
            if j == c:
                lhs += vt0[i] ** 2
        for i in range(dim):
            for j in range(i + 1, dim):
                if env.br_tensor[i][j][c]:
                    lhs += vt0[i] * vt0[j]
        assert p1(lhs + vt0[c]) == 0

    def P0(v):
        w = br_s(vt0, v, p1)
        return [p1(v[k] + w[k]) for k in range(dim)]

    Pe2_0, Pe4_0, Pe6_0, Pd2_0 = P0(unit(3)), P0(unit(5)), P0(unit(7)), P0(unit(8))
    for bv in (Pe2_0, Pe4_0, Pe6_0, Pd2_0):
        assert all(z == 0 for z in br_s(vt0, bv, p1))
    assert br_s(Pd2_0, Pe4_0, p1) == [
        p1(Pe2_0[k] + c1**2 * Pe4_0[k]) for k in range(dim)
    ]
    assert br_s(Pd2_0, Pe2_0, p1) == [
        p1(vt0[k] + c1**2 * Pe2_0[k] + c3**2 * Pe6_0[k]) for k in range(dim)
    ]
    assert br_s(Pd2_0, Pe6_0, p1) == Pe4_0
    M_indep = sp.Matrix(
        [
            [vt0[1], Pe4_0[1], Pe2_0[1], Pe6_0[1]],
            [vt0[5], Pe4_0[5], Pe2_0[5], Pe6_0[5]],
            [vt0[3], Pe4_0[3], Pe2_0[3], Pe6_0[3]],
            [vt0[7], Pe4_0[7], Pe2_0[7], Pe6_0[7]],
        ]
    )
    assert p1(M_indep.det()) == 1
    A3 = sp.Matrix([[x + c1**2, 0, 1], [1, x + c1**2, 0], [0, c3**2, x]])
    cp1 = sp.Poly(A3.det(), x, c1, c3, domain=sp.GF(2)).as_expr()
    assert sp.Poly(cp1 - (x**3 + c1**4 * x + c3**2), x, c1, c3, domain=sp.GF(2)).is_zero

    c6 = c3**2
    d2 = a**2
    d4 = a**4
    c0 = 1 + a * c1 + a**3 * c3
    c4 = a * c5 + c1 * c3 + a**2 * c3**2
    c2 = a * c3 + c1**2 + a**2 * c4 + a**4 * c3**2
    vt_a = [a, c0, c1, c2, c3, c4, c5, c6, d2, d4]
    for c in range(dim):
        lhs = sp.Integer(0)
        for i, j in sq_map.items():
            if j == c:
                lhs += vt_a[i] ** 2
        for i in range(dim):
            for j in range(i + 1, dim):
                if env.br_tensor[i][j][c]:
                    lhs += vt_a[i] * vt_a[j]
        assert p_all(lhs + vt_a[c]) == 0

    vt1 = [p_all(z).subs(a, 1) for z in vt_a]

    def P1(v):
        w = br_s(vt1, v, p1)
        return [p1(v[k] + w[k]) for k in range(dim)]

    b_idx = [1, 3, 5, 7, 8, 9]
    B = [P1(unit(j)) for j in b_idx]
    for bv in B:
        assert all(z == 0 for z in br_s(vt1, bv, p1))
    S = sp.Matrix([[B[j][r] for j in range(6)] for r in b_idx])
    assert p1(S.det()) == 1
    u06 = [p1(B[0][k] + B[3][k]) for k in range(dim)]
    W = sp.Matrix(6, 6, lambda r, j: br_s(u06, B[j], p1)[b_idx[r]])
    M_true = (S.inv() * W).applyfunc(p1)
    for j in range(6):
        lhs = br_s(u06, B[j], p1)
        rhs = [p1(sum(M_true[r, j] * B[r][k] for r in range(6))) for k in range(dim)]
        assert lhs == rhs
    w_eig = [p1(B[0][k] + B[2][k]) for k in range(dim)]
    assert br_s(u06, w_eig, p1) == w_eig
    assert w_eig[5] == 1
    tr3 = p1((M_true**3).trace())
    cp2 = sp.Poly((x * sp.eye(6) + M_true).det(), x, c1, c3, c5, domain=sp.GF(2)).as_expr()
    assert tr3 == 1
    assert sp.Poly(cp2 - (x**6 + x**3), x, c1, c3, c5, domain=sp.GF(2)).is_zero

    for i in range(dim):
        wi = -(i - 1) if i < 8 else (1 << (i - 7))
        for j in range(i + 1, dim):
            wj = -(j - 1) if j < 8 else (1 << (j - 7))
            if env.br[i][j]:
                c = env.br[i][j].bit_length() - 1
                wc = -(c - 1) if c < 8 else (1 << (c - 7))
                assert wi + wj == wc
        if env.sq_tab[i]:
            c = env.sq_tab[i].bit_length() - 1
            wc = -(c - 1) if c < 8 else (1 << (c - 7))
            assert 2 * wi == wc

    # Verify arbitrary-field n=3 analytical proof identities (Theorem n3-allfields)
    p_s, q_s, s_s, lam_s = sp.symbols("p_s q_s s_s lam_s")
    xs = sp.symbols("x_m1 x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_d1 x_d2")

    def p_n3(e):
        return sp.Poly(e, p_s, q_s, s_s, lam_s, *xs, domain=sp.GF(2)).as_expr()

    def br_n3(u, v):
        out = [sp.Integer(0)] * dim
        for i in range(dim):
            if u[i] == 0:
                continue
            for j in range(dim):
                if v[j] == 0:
                    continue
                for c in range(dim):
                    if env.br_tensor[i][j][c]:
                        out[c] += u[i] * v[j]
        return [p_n3(z) for z in out]

    t_pqs = [
        sp.Integer(0), sp.Integer(1), p_s, p_s**2, q_s, p_s * q_s, s_s, q_s**2,
        sp.Integer(0), sp.Integer(0),
    ]
    def P_pqs(v):
        w = br_n3(t_pqs, v)
        return [p_n3(v[k] + w[k]) for k in range(dim)]
    P2_g, P4_g, P6_g = P_pqs(unit(3)), P_pqs(unit(5)), P_pqs(unit(7))
    assert all(z == 0 for z in br_n3(P2_g, P4_g))
    assert all(z == 0 for z in br_n3(P2_g, P6_g))
    assert all(z == 0 for z in br_n3(P4_g, P6_g))

    t_p0s = [
        sp.Integer(0), sp.Integer(1), p_s, p_s**2, sp.Integer(0), sp.Integer(0), s_s,
        sp.Integer(0), sp.Integer(0), sp.Integer(0),
    ]
    comm_p0s = br_n3(t_p0s, list(xs))
    assert p_n3(comm_p0s[0] + xs[0] + p_s * xs[8]) == 0
    assert p_n3(comm_p0s[4] + xs[4] + s_s * xs[8]) == 0

    K_lam_b = [
        [sp.Integer(0), sp.Integer(1), sp.Integer(0), sp.Integer(0), sp.Integer(0),
         sp.Integer(0), lam_s, sp.Integer(0), sp.Integer(0), sp.Integer(0)],
        unit(3), unit(5), unit(7),
        [sp.Integer(0), sp.Integer(0), sp.Integer(0), sp.Integer(0), lam_s,
         sp.Integer(0), sp.Integer(0), sp.Integer(0), sp.Integer(1), sp.Integer(0)],
        [sp.Integer(0), sp.Integer(0), lam_s, sp.Integer(0), sp.Integer(0),
         sp.Integer(0), sp.Integer(0), lam_s**2, sp.Integer(0), sp.Integer(1)],
    ]
    for kb in K_lam_b:
        assert kb[0] == 0
        assert p_n3(kb[4] + lam_s * kb[8]) == 0

    # Verify h = e_0 + w (w in L_+) satisfies c_{-1}(h^[2]) = 0, c_0(h^[2]) = 1
    h_vec = [sp.Integer(0), sp.Integer(1), xs[2], xs[3], xs[4], xs[5], xs[6], xs[7], sp.Integer(0), sp.Integer(0)]
    h_sq = [sp.Integer(0)] * dim
    for i, j in sq_map.items():
        h_sq[j] += h_vec[i] ** 2
    for i in range(dim):
        for j in range(i + 1, dim):
            for c in range(dim):
                if env.br_tensor[i][j][c]:
                    h_sq[c] += h_vec[i] * h_vec[j]
    assert p_n3(h_sq[0]) == 0 and p_n3(h_sq[1]) == 1

    return {
        "branch1_charpoly": "x^3 + c1^4*x + c3^2",
        "branch1_all_10_eqs_zero": True,
        "branch2_all_10_eqs_zero": True,
        "branch2_S_det": 1,
        "branch2_M3": [[int(M_true[r, c]) for c in range(3)] for r in range(3)],
        "branch2_eigenvector_verified": True,
        "branch2_charpoly": "x^6 + x^3",
        "branch2_tr_M3": 1,
        "scaling_automorphism_verified": True,
        "n3_allfields_CW_abelian_verified": True,
        "n3_allfields_phi_equations_verified": True,
        "n3_allfields_h_sq_e0_verified": True,
    }


def verify_theorem5_n3_exhaustive() -> dict:
    """Exhaustive F_2 census (normalizer extension + canonical RREF) and
    F_2 / F_4 Z3 direct-complement checks for W_1'(3)^[2] (dim 10).
    """
    env = ZassenhausEnv(3)
    dim = env.dim
    br_t = env.br_tensor
    solver_statuses: dict[str, str] = {}

    def nullspace_gf2(eqs: list[int], nvars: int) -> list[int]:
        piv: dict[int, int] = {}
        for r in eqs:
            x = r
            while x:
                hb = x.bit_length() - 1
                if hb in piv:
                    x ^= piv[hb]
                else:
                    piv[hb] = x
                    break
        rb: dict[int, int] = {}
        for k_p in sorted(piv.keys()):
            v = piv[k_p]
            for k2, v2 in rb.items():
                if (v >> k2) & 1:
                    v ^= v2
            rb[k_p] = v
        free = [j for j in range(nvars) if j not in rb]
        out = []
        for fv in free:
            vec = 1 << fv
            for p, row in rb.items():
                if (row >> fv) & 1:
                    vec |= 1 << p
            out.append(vec)
        return out

    # Complete F_2 nilpotent-subalgebra census by normalizer extension (dimensions 1..7)
    f2_nilp_by_dim: dict[int, set[tuple[int, ...]]] = {d: set() for d in range(1, 8)}
    for v in range(1, 1 << dim):
        f2_nilp_by_dim[1].add((v,))
    for k in range(1, 7):
        seen = f2_nilp_by_dim[k + 1]
        for basis in f2_nilp_by_dim[k]:
            pivs = env.span_pivots(list(basis))
            eqs: list[int] = []
            for b in basis:
                red = []
                for j in range(dim):
                    x = env.bracket(1 << j, b)
                    for p in sorted(pivs.keys(), reverse=True):
                        if (x >> p) & 1:
                            x ^= pivs[p]
                    red.append(x)
                for bit in range(dim):
                    row = 0
                    for j in range(dim):
                        if (red[j] >> bit) & 1:
                            row |= 1 << j
                    if row:
                        eqs.append(row)
            norm_basis = nullspace_gf2(eqs, dim)
            quot = []
            qp = dict(pivs)
            for nb in norm_basis:
                x = nb
                for p in sorted(qp.keys(), reverse=True):
                    if (x >> p) & 1:
                        x ^= qp[p]
                if x:
                    hb = x.bit_length() - 1
                    qp[hb] = x
                    quot.append(nb)
            for mask in range(1, 1 << len(quot)):
                vec = 0
                for idx_q, qv in enumerate(quot):
                    if (mask >> idx_q) & 1:
                        vec ^= qv
                cand = list(basis) + [vec]
                if env.nilpotency_class(cand) >= 1:
                    seen.add(env.rref_canonical(cand))
    f2_census_all = {str(k): len(f2_nilp_by_dim[k]) for k in range(1, 8)}
    f2_census_em1 = {
        str(k): sum(1 for bs in f2_nilp_by_dim[k] if any((v & 1) for v in bs))
        for k in range(1, 8)
    }
    print(f"  [diag] F2 nilp census all={f2_census_all}, with_em1={f2_census_em1}")
    assert f2_census_all == {
        "1": 1023,
        "2": 1835,
        "3": 691,
        "4": 135,
        "5": 33,
        "6": 3,
        "7": 0,
    }
    assert f2_census_em1 == {
        "1": 512,
        "2": 1056,
        "3": 224,
        "4": 8,
        "5": 0,
        "6": 0,
        "7": 0,
    }

    closed_subs: set[tuple[int, ...]] = set()
    for S in combinations(range(1, dim), 6):
        free = [j for j in range(dim) if j not in S]
        sc = z3.Solver()
        B = [[z3.BoolVal(False)] * dim for _ in range(6)]
        X: dict[tuple[int, int], z3.BoolRef] = {}
        for r, p in enumerate(S):
            B[r][p] = z3.BoolVal(True)
            for j in free:
                if j > p:
                    X[(r, j)] = z3.Bool(f"x_{r}_{j}")
                    B[r][j] = X[(r, j)]
        for r1 in range(6):
            for r2 in range(r1 + 1, 6):
                w = z3_br(B[r1], B[r2], br_t, dim)
                alpha = [w[S[t]] for t in range(6)]
                for j in free:
                    sc.add(
                        w[j] == xor_list([z3.And(alpha[t], B[t][j]) for t in range(6)])
                    )
        while sc.check() == z3.sat:
            m = sc.model()
            vecs = []
            for r in range(6):
                v = 0
                for c in range(dim):
                    if z3.is_true(m.eval(B[r][c], model_completion=True)):
                        v |= 1 << c
                vecs.append(v)
            closed_subs.add(tuple(vecs))
            if not X:
                break
            sc.add(z3.Or([X[k] != m.eval(X[k], model_completion=True) for k in X]))

    nilp_subs = []
    for bs in sorted(closed_subs):
        cl = env.nilpotency_class(list(bs))
        if cl >= 1:
            nilp_subs.append((cl, bs, [env.fmt(v) for v in bs]))
    print(f'  [diag] closed_subs={len(closed_subs)}, nilp_subs={len(nilp_subs)}')
    for _cl, _bs, _bf in nilp_subs:
        print(f'    nilp cl={_cl}: {_bf}')
    assert len(nilp_subs) == 3
    assert len(closed_subs) == 21

    def mat_vec(M, v):
        return [xor_list([z3.And(M[r][c], v[c]) for c in range(4)]) for r in range(4)]

    def proj_functionals_f2(B_vecs: list[int], C_cols: list[int]) -> list[int]:
        """Return 4 bitmasks ell_0..ell_3 over GF(2) with ell_t(v_{C[s]}) = delta_{ts}, ell_t(B_m) = 0."""
        cols = [1 << c for c in C_cols] + list(B_vecs)
        assert len(cols) == dim
        # Build augmented rows [M | I] where M[r, j] = (cols[j] >> r) & 1
        aug = []
        for r in range(dim):
            row = sum((((cols[j] >> r) & 1) << j) for j in range(dim))
            aug.append((row, 1 << r))
        # Gauss-Jordan elimination over GF(2)
        for col in range(dim):
            piv_r = None
            for r in range(col, dim):
                if (aug[r][0] >> col) & 1:
                    piv_r = r
                    break
            assert piv_r is not None, "Matrix not invertible"
            aug[col], aug[piv_r] = aug[piv_r], aug[col]
            pm, pi = aug[col]
            for r in range(dim):
                if r != col and ((aug[r][0] >> col) & 1):
                    aug[r] = (aug[r][0] ^ pm, aug[r][1] ^ pi)
        ell = [aug[t][1] for t in range(4)]
        # Verify ell_t(v_{C[s]}) == delta_{ts} and ell_t(B_m) == 0
        for t in range(4):
            for s_i, c in enumerate(C_cols):
                assert ((ell[t] >> c) & 1) == (1 if t == s_i else 0)
            for bv in B_vecs:
                assert ((ell[t] & bv).bit_count() & 1) == 0
        return ell

    comp_checks = []
    for cl, B, bfmt in nilp_subs:
        chosen = None
        for C in combinations(range(dim), 4):
            if len(env.span_pivots(list(B) + [1 << c for c in C])) == dim:
                chosen = list(C)
                break
        assert chosen is not None
        ell_masks = proj_functionals_f2(list(B), chosen)
        s = z3.Solver()
        X = [[z3.Bool(f"x_{t}_{m}") for m in range(6)] for t in range(4)]
        A = []
        for t in range(4):
            vec = []
            for c in range(dim):
                init = z3.BoolVal(c == chosen[t])
                vec.append(
                    xor_list([init] + [X[t][m] for m in range(6) if (B[m] >> c) & 1])
                )
            A.append(vec)
        ad = [[[z3.BoolVal(False) for _ in range(4)] for _ in range(4)] for _ in range(4)]
        for i in range(4):
            for j in range(i + 1, 4):
                w = z3_br(A[i], A[j], br_t, dim)
                alpha = [
                    xor_list([w[c] for c in range(dim) if (ell_masks[t] >> c) & 1])
                    for t in range(4)
                ]
                for t in range(4):
                    ad[i][t][j] = alpha[t]
                    ad[j][t][i] = alpha[t]
                for c in range(dim):
                    s.add(
                        w[c] == xor_list([z3.And(alpha[t], A[t][c]) for t in range(4)])
                    )
        for k in range(4):
            for l in range(k + 1, 4):
                v_kl = [ad[k][t][l] for t in range(4)]
                for j in range(4):
                    v_jkl = mat_vec(ad[j], v_kl)
                    for i in range(4):
                        res = mat_vec(ad[i], v_jkl)
                        for r in range(4):
                            s.add(z3.Not(res[r]))
        st = s.check()
        assert st == z3.unsat, f"Unexpected Z3 status {st} for F2 complement cl={cl}"
        solver_statuses[f"F2_comp_cl{cl}_{len(comp_checks)}"] = str(st)
        comp_checks.append(
            {
                "class": cl,
                "basis": bfmt,
                "comp_cols": [env.names[c] for c in chosen],
                "nilp_complement_exists": False,
            }
        )

    toral_f2 = [u for u in range(1, 1 << dim) if env.sq(u) == u]
    assert len(toral_f2) == 16
    nilp_toral_f2 = [
        env.fmt(t) for t in toral_f2 if env.nilpotency_class(env.centralizer(t)) >= 1
    ]
    assert len(nilp_toral_f2) == 2

    def f4_xor(xs):
        r0: z3.BoolRef = z3.BoolVal(False)
        r1: z3.BoolRef = z3.BoolVal(False)
        for p0, p1 in xs:
            r0 = z3.Xor(r0, p0)
            r1 = z3.Xor(r1, p1)
        return (r0, r1)

    def f4_mul(x, y):
        ac = z3.And(x[0], y[0])
        bd = z3.And(x[1], y[1])
        ad = z3.And(x[0], y[1])
        bc = z3.And(x[1], y[0])
        return (z3.Xor(ac, bd), z3.Xor(z3.Xor(ad, bc), bd))

    def f4_eq(x, y):
        return z3.And(x[0] == y[0], x[1] == y[1])

    def f4_zero(x):
        return z3.And(z3.Not(x[0]), z3.Not(x[1]))

    def f4_br(u, v):
        out = []
        for c in range(dim):
            terms = [
                f4_mul(u[i], v[j])
                for i in range(dim)
                for j in range(dim)
                if br_t[i][j][c]
            ]
            out.append(f4_xor(terms))
        return out

    def f4_mv(M, v):
        return [f4_xor([f4_mul(M[r][c], v[c]) for c in range(4)]) for r in range(4)]

    Z4 = (z3.BoolVal(False), z3.BoolVal(False))
    O4 = (z3.BoolVal(True), z3.BoolVal(False))

    for cl, B, bfmt in nilp_subs:
        chosen = None
        for C in combinations(range(dim), 4):
            if len(env.span_pivots(list(B) + [1 << c for c in C])) == dim:
                chosen = list(C)
                break
        assert chosen is not None
        ell_masks = proj_functionals_f2(list(B), chosen)
        s = z3.Solver()
        X = [
            [(z3.Bool(f"x_{t}_{m}_0"), z3.Bool(f"x_{t}_{m}_1")) for m in range(6)]
            for t in range(4)
        ]
        A = []
        for t in range(4):
            vec = []
            for c in range(dim):
                init = O4 if c == chosen[t] else Z4
                vec.append(
                    f4_xor([init] + [X[t][m] for m in range(6) if (B[m] >> c) & 1])
                )
            A.append(vec)
        ad = [[[Z4 for _ in range(4)] for _ in range(4)] for _ in range(4)]
        for i in range(4):
            for j in range(i + 1, 4):
                w = f4_br(A[i], A[j])
                alpha = [
                    f4_xor([w[c] for c in range(dim) if (ell_masks[t] >> c) & 1])
                    for t in range(4)
                ]
                for t in range(4):
                    ad[i][t][j] = alpha[t]
                    ad[j][t][i] = alpha[t]
                for c in range(dim):
                    s.add(
                        f4_eq(w[c], f4_xor([f4_mul(alpha[t], A[t][c]) for t in range(4)]))
                    )
        for k in range(4):
            for l in range(k + 1, 4):
                v_kl = [ad[k][t][l] for t in range(4)]
                for j in range(4):
                    v_jkl = f4_mv(ad[j], v_kl)
                    for i in range(4):
                        res = f4_mv(ad[i], v_jkl)
                        for r in range(4):
                            s.add(f4_zero(res[r]))
        st = s.check()
        assert st == z3.unsat, f"Unexpected Z3 status {st} for F4 complement cl={cl}"
        solver_statuses[f"F4_comp_cl{cl}_{bfmt[0][:6]}"] = str(st)

    return {
        "z3_version": z3.get_version_string(),
        "f4_defining_poly": "w^2 + w + 1 = 0",
        "solver_encoding": "normalizer_extension_and_direct_complement",
        "solver_statuses": solver_statuses,
        "F2_nilp_census_all": f2_census_all,
        "F2_nilp_census_with_em1": f2_census_em1,
        "F2_max_nilp_dim": 6,
        "F2_dim5_has_em1_exists": False,
        "F2_dim6_has_em1_exists": False,
        "F2_dim4_has_em1_exists": True,
        "F2_num_closed_dim6_avoid_em1": len(closed_subs),
        "F2_num_nilp_dim6_avoid_em1": len(nilp_subs),
        "F2_dim6_nilp_complement_checks": comp_checks,
        "F2_num_toral": len(toral_f2),
        "F2_nilp_toral": nilp_toral_f2,
        "F2_decomposition_exists": False,
        "F4_K0_K1_Lp_complement_exists": False,
        "F4_num_toral_formula": 256,
        "F4_num_nilp_toral_formula": 4,
    }


def ast_audit(path: str) -> tuple[int, int, int]:
    """Return (float_calls, float_literals, math_float_calls)."""
    with open(path, encoding="utf-8") as f:
        tree = ast.parse(f.read(), filename=path)
    float_calls = 0
    float_lits = 0
    math_calls = 0
    banned_math = {"sqrt", "log", "log2", "log10", "exp", "sin", "cos", "tan", "pi", "e"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr in banned_math:
                math_calls += 1
    return (float_calls, float_lits, math_calls)


def main() -> None:
    audit_self = ast_audit(__file__)
    audit_src = ast_audit(os.path.join(ROOT, "src", "zassenhaus_char2.py"))
    assert audit_self == (0, 0, 0), f"AST audit failed on self: {audit_self}"
    assert audit_src == (0, 0, 0), f"AST audit failed on src: {audit_src}"

    print("[1/5] Verifying Theorem 1 (structure, Der(O(1;n)), [2]-map, n=2..5)...")
    t1 = verify_theorem1_structure()
    print("[2/5] Verifying Theorem 2 (W_1'(n) valuation + n=2 F_2 census)...")
    t2 = verify_theorem2_w1p_and_n2()
    print("[3/5] Verifying Theorem 3 (omega_n rank, K_lambda symbolic, L_+ class, n=2..6)...")
    t3 = verify_theorem3_omega_and_families()
    print("[4/5] Verifying Theorem 4 (symbolic toral classification over ANY char 2 field)...")
    t4 = verify_theorem4_symbolic_toral()
    print("[5/5] Verifying Theorem 5 (exhaustive F_2 + partial F_4 for W_1'(3)^[2])...")
    t5 = verify_theorem5_n3_exhaustive()

    data = {
        "ast_audit": {
            "verify_zero_float_py": list(audit_self),
            "zassenhaus_char2_py": list(audit_src),
        },
        "theorem1": t1,
        "theorem2": t2,
        "theorem3": t3,
        "theorem4": t4,
        "theorem5": t5,
    }
    out_path = os.path.join(ROOT, "data", "verification_results.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(data, f, indent=2, sort_keys=True)
    print(f"ALL CHECKS PASSED! AST={audit_self}/{audit_src}. Wrote {out_path}")


if __name__ == "__main__":
    main()
