# zassenhaus-char2-two-nilpotent

Exact algebraic analysis, zero-float verification, and Pure-`Init` Lean 4.36.0 formalization addressing the open question of P. Zusmanovich (*Lie algebras and around: selected questions*, Mat. Zh. (Almaty) **16**(2), 2016, pp. 231-245; `arXiv:1608.05863`, Section 2, Question 2):

> Is it true that $W_1'(n)^{[2]}$ admits a decomposition into the sum of two nilpotent subalgebras?

**Author:** Lluis Eriksson  
**License:** MIT

## Summary of Results

1. **Theorem 1 (All $n \ge 2$, all fields $\mathbb{K}$ of characteristic $2$, analytical proof + Lean-checked arithmetic/finite cases):** Exact faithful realization of $L = W_1'(n)^{[2]}$ ($\dim_{\mathbb{K}} L = 2^n + n - 1$) inside $\operatorname{Der}(\mathcal{O}(1; n))$, derived subalgebra $[L, L] = W_1'(n)$ of codimension $n$, exact $[2]$-map, semilinear quotient $[2]$-map on $L/[L, L] \cong \mathbb{K}^n$, restricted scaling automorphisms $\sigma_a$, and clarification of the minor upper-index typographical slip in Zusmanovich (2016).
2. **Theorem 2 (All $n \ge 2$, all fields $\mathbb{K}$ of characteristic $2$, analytical proof):** Valuation lemma proving every nilpotent subalgebra of $W_1'(n)$ containing an element with $c_{-1} \neq 0$ is $1$-dimensional; corollary that $W_1'(n)$ itself never decomposes as a sum of two nilpotent subalgebras.
3. **Theorem 3 (All $n \ge 3$ resp. $n \ge 2$, all fields $\mathbb{K}$ of characteristic $2$, analytical proof + Lean-checked arithmetic/finite cases):** Alternating bilinear form $\omega_n(x, y) := ([x, y])_{e_{2^n - 4}}$ of exact rank $2^{n-1} + 2$ yields:
   - (a) For all $n \ge 3$ and $\lambda \in \mathbb{K}$, $K_\lambda = C_L(e_0 + \lambda e_{2^n-3}) \cong L_0$ is nilpotent of dimension $2^{n-1} + n - 1$ and class $2^{n-1}$, and $W_1'(n)^{[2]} \neq K_\lambda + A$ for any abelian subalgebra $A$ (more generally, $W_1'(n)^{[2]} \neq B + A$ whenever $A$ is abelian and $\dim \pi_{V_n}(B) \le 2^{n-2}$). Sharp at $n = 2$ (all $6$ direct $(3, 2)$ decompositions over $\mathbb{F}_2$ enumerated, including Petravchuk's 2D-torus example).
   - (b) For all $n \ge 2$, the positive nilpotent subalgebra $L_+ = \operatorname{span}\{e_1, \dots, e_{2^n-2}\}$ ($\dim = 2^n - 2$, verified class $2n - 3$ for $n = 2, \dots, 6$) admits no direct nilpotent complement.
4. **Theorem 4 ($n = 3$, all fields $\mathbb{K}$ of characteristic $2$, analytical proof + symbolic SymPy + Lean `Char2Ring` identities):** Complete classification of all nonzero toral elements of $W_1'(3)^{[2]}$ into Branch 1 ($c_{-1} = 0$, 3-parameter family, characteristic polynomial $x^3 + c_1^4 x + c_3^2$) and Branch 2 ($c_{-1} = a \neq 0$, scaled to $a = 1$, explicit 1-eigenvector $P_1(e_0) + P_1(e_4)$ and $\operatorname{tr}(M^3) = 1$). A nonzero toral element $t$ has nilpotent centralizer if and only if $t = e_0 + \lambda e_5$ ($\lambda \in \mathbb{K}$).
5. **Theorem 5 ($n = 3$, computer-assisted exact verification):**
   - Over $\mathbb{F}_2$ (exhaustive): $\max \dim N = 6$, no nilpotent subalgebra of dim $5$ or $6$ contains an element with $c_{-1} \neq 0$, exactly $21$ closed $6$-dimensional subalgebras avoid $e_{-1}$ of which exactly $3$ are nilpotent ($K_0, K_1, L_+$), and none admits a $4$-dimensional nilpotent complement. Hence $W_1'(3)^{[2]}$ admits no decomposition into two nilpotent subalgebras over $\mathbb{F}_2$.
   - Over $\mathbb{F}_4$ (partial): $\max \dim N = 6$, no nilpotent subalgebra of dim $5$ or $6$ contains an element with $c_{-1} \neq 0$, and none of $\{K_0, K_1, L_+\}$ admits a $4$-dimensional nilpotent complement. (Full classification of all dim-$6$ nilpotent subalgebras avoiding $e_{-1}$ over $\mathbb{F}_4$ is not performed.)

## Verification Layers

- **Zero-float exact script:** `python scripts/verify_zero_float.py` (AST audit `(0, 0, 0)` on both `verify_zero_float.py` and `src/zassenhaus_char2.py`, writes `data/verification_results.json`)
- **High-precision check (50 dps `mpmath`):** `python scripts/hp_check.py`
- **Unit tests:** `pytest -W error -v`
- **Pure-`Init` Lean 4.36.0 (`-DwarningAsError=true`):** `cd lean && lake build && lake env lean AuditAxioms.lean && lake env leanchecker --fresh ZassenhausChar2`
- **Paper parity check & PDF build:** `python scripts/check_tex_parity.py` and `pdflatex` (two passes)
- **Checksums:** `sha256sum -c SHA256SUMS`

## Scope Note

This repository does **not** claim to resolve $W_1'(n)^{[2]} \neq N + M$ for general $n \ge 4$, nor for $n = 3$ over arbitrary field extensions of $\mathbb{F}_2$ beyond the complete toral-centralizer classification (Theorem 4), the $\mathbb{F}_2$ exhaustion, and the partial $\mathbb{F}_4$ verification (Theorem 5).
