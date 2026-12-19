"""Exact zero-float implementation of characteristic-2 Zassenhaus algebras W_1'(n)
and their 2-envelopes W_1'(n)^[2] inside Der(O(1; n)).
"""

from __future__ import annotations


def binom_mod2(n: int, k: int) -> int:
    """Return binomial(n, k) mod 2 via Lucas's theorem."""
    if k < 0 or k > n:
        return 0
    return 1 if (n & k) == k else 0


class ZassenhausEnv:
    """Characteristic-2 restricted Lie algebra W_1'(n)^[2] of dimension 2^n + n - 1.

    Basis ordering:
      0 .. 2^n - 1         : e_{-1}, e_0, ..., e_{2^n - 2}  (e_i = x^(i+1) * d)
      2^n .. 2^n + n - 2   : d_1, d_2, ..., d_{n-1}         (d_k = d^{2^k})
    """

    def __init__(self, n: int) -> None:
        if n < 2:
            raise ValueError("Require n >= 2")
        self.n = n
        self.N = 1 << n
        self.dim = self.N + n - 1
        self.names = [f"e_{i}" for i in range(-1, self.N - 1)] + [
            f"d_{k}" for k in range(1, n)
        ]
        self.br = [[0] * self.dim for _ in range(self.dim)]
        self.br_tensor = [[[0] * self.dim for _ in range(self.dim)] for _ in range(self.dim)]
        for a in range(self.N):
            i = a - 1
            for b in range(self.N):
                j = b - 1
                s = i + j
                if -1 <= s <= self.N - 2 and binom_mod2(s + 2, i + 1):
                    self.br[a][b] = 1 << (s + 1)
                    self.br_tensor[a][b][s + 1] = 1
        for ki, k in enumerate(range(1, n)):
            p = 1 << k
            da = self.N + ki
            for b in range(self.N):
                j = b - 1
                t = j - p
                if t >= -1:
                    self.br[da][b] ^= 1 << (t + 1)
                    self.br[b][da] ^= 1 << (t + 1)
                    self.br_tensor[da][b][t + 1] ^= 1
                    self.br_tensor[b][da][t + 1] ^= 1

        # Exact [2]-map on basis vectors:
        # e_{-1}^[2] = d_1, d_k^[2] = d_{k+1} (k <= n-2), d_{n-1}^[2] = 0,
        # e_0^[2] = e_0, e_{2^k - 1}^[2] = e_{2^{k+1} - 2} (1 <= k <= n-1).
        self.sq_tab = [0] * self.dim
        self.sq_tab[0] = 1 << self.N
        self.sq_tab[1] = 1 << 1
        for k in range(1, n):
            self.sq_tab[1 << k] = 1 << ((1 << (k + 1)) - 1)
        for ki in range(n - 2):
            self.sq_tab[self.N + ki] = 1 << (self.N + ki + 1)

    def idx_e(self, i: int) -> int:
        if not (-1 <= i <= self.N - 2):
            raise ValueError(f"Index i={i} out of range")
        return i + 1

    def idx_d(self, k: int) -> int:
        if not (1 <= k <= self.n - 1):
            raise ValueError(f"Derivation power k={k} out of range")
        return self.N + (k - 1)

    def bracket(self, u: int, v: int) -> int:
        res = 0
        uu = u
        while uu:
            la = uu & -uu
            a = la.bit_length() - 1
            uu ^= la
            vv = v
            while vv:
                lb = vv & -vv
                b = lb.bit_length() - 1
                vv ^= lb
                res ^= self.br[a][b]
        return res

    def sq(self, u: int) -> int:
        res = 0
        bits = [i for i in range(self.dim) if (u >> i) & 1]
        for i in bits:
            res ^= self.sq_tab[i]
        for a in range(len(bits)):
            for b in range(a + 1, len(bits)):
                res ^= self.br[bits[a]][bits[b]]
        return res

    def deriv_matrix(self, u: int) -> list[int]:
        """Exact matrix of u acting on O(1; n) = span{x^(0), ..., x^(2^n - 1)}."""
        N = self.N
        mat = [0] * N
        for idx in range(N):
            if (u >> idx) & 1:
                a_pow = idx
                for m in range(1, N):
                    dst = a_pow + m - 1
                    if dst < N and binom_mod2(dst, a_pow):
                        mat[m] ^= 1 << dst
        for ki, k in enumerate(range(1, self.n)):
            if (u >> (self.N + ki)) & 1:
                p = 1 << k
                for m in range(p, N):
                    mat[m] ^= 1 << (m - p)
        return mat

    def compose_mat(self, A: list[int], B: list[int]) -> list[int]:
        N = self.N
        res = [0] * N
        for m in range(N):
            v = B[m]
            out = 0
            while v:
                lsb = v & -v
                out ^= A[lsb.bit_length() - 1]
                v ^= lsb
            res[m] = out
        return res

    def fmt(self, u: int) -> str:
        if u == 0:
            return "0"
        return " + ".join(self.names[i] for i in range(self.dim) if (u >> i) & 1)

    def span_pivots(self, vs: list[int]) -> dict[int, int]:
        piv: dict[int, int] = {}
        for v in vs:
            x = v
            while x:
                hb = x.bit_length() - 1
                if hb in piv:
                    x ^= piv[hb]
                else:
                    piv[hb] = x
                    break
        return piv

    def in_span(self, piv: dict[int, int], v: int) -> bool:
        x = v
        while x:
            hb = x.bit_length() - 1
            if hb in piv:
                x ^= piv[hb]
            else:
                return False
        return True

    def rref_canonical(self, vs: list[int]) -> tuple[int, ...]:
        piv = self.span_pivots(vs)
        keys = sorted(piv.keys(), reverse=True)
        rb: dict[int, int] = {}
        for k in keys:
            v = piv[k]
            for k2, v2 in rb.items():
                if (v >> k2) & 1:
                    v ^= v2
            rb[k] = v
        return tuple(rb[k] for k in sorted(rb.keys()))

    def nilpotency_class(self, vs: list[int]) -> int:
        """Return nilpotency class (>= 0) if span(vs) is a nilpotent subalgebra, else -1."""
        piv = self.span_pivots(vs)
        basis = list(piv.values())
        if not basis:
            return 0
        for i in range(len(basis)):
            for j in range(i + 1, len(basis)):
                if not self.in_span(piv, self.bracket(basis[i], basis[j])):
                    return -1
        cur = list(basis)
        for step in range(1, len(basis) + 2):
            nxt = list(
                self.span_pivots(
                    [self.bracket(u, v) for u in basis for v in cur]
                ).values()
            )
            if not nxt:
                return step
            cur = nxt
        return -1

    def centralizer(self, t: int) -> list[int]:
        cols = [self.bracket(t, 1 << j) for j in range(self.dim)]
        rows: dict[int, tuple[int, int]] = {}
        ker: list[int] = []
        for j in range(self.dim):
            x = cols[j]
            tj = 1 << j
            while x:
                hb = x.bit_length() - 1
                if hb in rows:
                    px, pt = rows[hb]
                    x ^= px
                    tj ^= pt
                else:
                    rows[hb] = (x, tj)
                    break
            else:
                ker.append(tj)
        return ker
