# zassenhaus-char2-two-nilpotent

Exact algebraic analysis, zero-float verification, and Pure-`Init` Lean 4.36.0 formalization resolving at $n = 3$ (over every field of characteristic $2$) the open question of P. Zusmanovich (*Lie algebras and around: selected questions*, Mat. Zh. (Almaty) **16**(2), 2016, pp. 231-245; `arXiv:1608.05863`, Section 2, Question 3):

> Is it true that $W_1'(n)^{[2]}$ admits a decomposition into the sum of two nilpotent subalgebras?

**Author:** Lluis Eriksson  
**License:** MIT

## Summary of Results

1. **Theorem 2.2 (All $n \ge 2$, all fields $\mathbb{K}$ of characteristic $2$, analytical proof; consistent with Lancellotti and Weigel 2015):** Exact faithful coordinate realization of $L = W_1'(n)^{[2]}$ ($\dim_{\mathbb{K}} L = 2^n + n - 1$) inside $\operatorname{Der}(\mathcal{O}(1; n))$, derived subalgebra $[L, L] = W_1'(n)$ of codimension $n$, exact $[2]$-map, semilinear quotient $[2]$-map on $L/[L, L] \cong \mathbb{K}^n$, restricted scaling automorphisms $\sigma_a$, and clarification of the minor upper-index typographical slip in Zusmanovich (2016).
2. **Theorem 3.1 (All $n \ge 2$, all fields $\mathbb{K}$ of characteristic $2$, analytical proof):** Valuation lemma proving every nilpotent subalgebra of $W_1(n)$ containing an element with $c_{-1} \neq 0$ is $1$-dimensional; corollary that $W_1'(n)$ itself never decomposes as a sum of two nilpotent subalgebras.
3. **Theorem 4.1 (All $n \ge 2$ resp. $n \ge 3$, all fields $\mathbb{K}$ of characteristic $2$, analytical proof):** Alternating bilinear form $\omega_n(x, y) := ([x, y])_{e_{2^n - 4}}$ of exact rank $2^{n-1} + 2$ with radical $\operatorname{span}\{e_0, e_2, \dots, e_{2^n-4}, d_2, \dots, d_{n-1}\}$ yields:
   - (a) Universal isotropic lower bound $\dim \pi_{V_n}(B) \ge 2^{n-2} + 1$ for abelian complements (sharp at $n = 2$; all $6$ direct $(3, 2)$ decompositions over $\mathbb{F}_2$ enumerated in Proposition 4.3, including Petravchuk's example).
   - (b) For all $n \ge 3$ and $\lambda \in \mathbb{K}$, the Cartan subalgebra $K_\lambda = C_L(e_0 + \lambda e_{2^n-3}) \cong L_0$ (dimension $2^{n-1} + n - 1$, class $2^{n-1}$) satisfies $\dim \pi_{V_n}(K_\lambda) = 2$ ($\lambda = 0$) or $n + 1$ ($\lambda \neq 0$), and the adapted alternating form $\widetilde{\omega}_\lambda(x, y) := (e_{2^n-4}^* + \lambda e_{-1}^*)([x, y])$ proves $W_1'(n)^{[2]} \neq K_\lambda + A$ for every abelian subalgebra $A$.
   - (c) For all $n \ge 2$, the positive nilpotent subalgebra $L_+ = \operatorname{span}\{e_1, \dots, e_{2^n-2}\}$ ($\dim = 2^n - 2$, verified class $2n - 3$ for $n = 2, \dots, 6$) admits no direct nilpotent complement via an adjoint-eigenvalue argument.
4. **Theorem 5.2 ($n = 3$, all fields $\mathbb{K}$ of characteristic $2$, analytical proof + symbolic SymPy + Lean `Char2Ring` identities):** Explicit coordinate exhaustion of all nonzero toral elements of $W_1'(3)^{[2]}$ (recovering the specialization of Krutov and Lebedev 2018, Theorem 6.2), and proof that $C_L(t)$ is nilpotent if and only if $t = e_0 + \lambda e_5$ ($\lambda \in \mathbb{K}$).
5. **Theorem 6.3 ($n = 3$, all fields $\mathbb{K}$ of characteristic $2$, purely analytical proof):** Using restricted closures of nilpotent subalgebras (Lemma 6.1) and an associative $8$th-power toral lift (Lemma 6.2), we prove unconditionally over every field $\mathbb{K}$ of characteristic $2$ that every nilpotent subalgebra of $W_1'(3)^{[2]}$ has dimension at most $6$, every $6$-dimensional one is either $L_+$ or $K_\lambda$ ($\lambda \in \mathbb{K}$), none of dimension $5$ or $6$ contains an element with nonzero $e_{-1}$-coordinate, and $W_1'(3)^{[2]} \neq N + M$ for any two nilpotent subalgebras $N, M$ over $\mathbb{K}$.
6. **Theorem 7.1 ($n = 3$, independent computer-assisted verification and census):** Exact normalizer-extension enumeration (with canonical RREF) classifies all nilpotent subalgebras of $W_1'(3)^{[2]}$ over $\mathbb{F}_2$ in dimensions $1..7$ (`1023, 1835, 691, 135, 33, 3, 0`; with $c_{-1} \neq 0$: `512, 1056, 224, 8, 0, 0, 0`), canonical RREF enumerates all $21$ closed / $3$ nilpotent dim-$6$ subalgebras avoiding $e_{-1}$, and Z3 direct-complement checks confirm none of $\{K_0, K_1, L_+\}$ admits a $4$-dimensional nilpotent complement over $\mathbb{F}_2$ or $\mathbb{F}_4 = \mathbb{F}_2[\omega]/(\omega^2 + \omega + 1)$.

## Verification Layers

- **Zero-float exact script:** `python scripts/verify_zero_float.py` (AST check `(0, 0, 0)` for `float()`, float literals, and listed `math` attributes on `verify_zero_float.py` and `src/zassenhaus_char2.py`; writes `data/verification_results.json`)
- **Numerical consistency check (separate category, 50 dps `mpmath`):** `python scripts/hp_check.py`
- **Unit tests:** `pytest -W error -v`
- **Pure-`Init` Lean 4.36.0 (`-DwarningAsError=true`):** `cd lean && lake build && lake env lean AuditAxioms.lean && lake env leanchecker --fresh ZassenhausChar2`
- **Paper parity check & PDF build:** `python scripts/check_tex_parity.py` and `pdflatex` (two passes)
- **Checksums:** `sha256sum -c SHA256SUMS`

## Scope Note

This repository resolves $W_1'(3)^{[2]} \neq N + M$ unconditionally over every field of characteristic $2$, and does **not** claim to resolve $W_1'(n)^{[2]} \neq N + M$ for general $n \ge 4$.
