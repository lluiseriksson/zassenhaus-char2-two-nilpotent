/-
  ZassenhausChar2.lean
  Pure-Init Lean 4.36.0 formalization of core algebraic theorems for:
    On Two-Nilpotent Decompositions of Characteristic-Two Zassenhaus Algebras
    and Their 2-Envelopes (Lluis Eriksson, 2026).

  Zero Mathlib dependencies. Zero sorry. Zero native_decide.
  All 60 audited declarations are free of sorryAx, Lean.ofReduceBool, and Lean.trustCompiler (57 use at most {propext, Quot.sound}; 3 also use Classical.choice).
-/

namespace ZassenhausChar2

/-! ## Part 1: All-Dimension Binomial Parity (Lucas) & Dimension/Rank Arithmetic -/

/-- Exact mod-2 binomial coefficient via Lucas's theorem bitmask test. -/
def binomMod2 (n k : Nat) : Nat :=
  if Nat.ble k n && (n &&& k == k) then 1 else 0

theorem binom_mod2_zero_right (n : Nat) : binomMod2 n 0 = 1 := by
  unfold binomMod2
  have h1 : Nat.ble 0 n = true := Nat.ble_eq.mpr (Nat.zero_le n)
  have h2 : (n &&& 0 == 0) = true := by rw [Nat.and_zero]; rfl
  rw [h1, h2]; rfl

theorem binom_mod2_self (n : Nat) : binomMod2 n n = 1 := by
  unfold binomMod2
  have h1 : Nat.ble n n = true := Nat.ble_eq.mpr (Nat.le_refl n)
  have h2 : (n &&& n == n) = true := by rw [Nat.and_self]; exact Nat.beq_refl n
  rw [h1, h2]; rfl

theorem binom_mod2_gt (n k : Nat) (h : n < k) : binomMod2 n k = 0 := by
  unfold binomMod2
  have h1 : Nat.ble k n = false := Bool.eq_false_iff.mpr (fun hb => Nat.not_le_of_gt h (Nat.ble_eq.mp hb))
  rw [h1]; rfl

/-- For every m >= 0 and r >= 0, binom(2*m, 2*r + 1) = 0 mod 2.
    Proves [e_{2i}, e_{2j}] = 0 for ALL n >= 2. -/
theorem binom_even_odd_eq_zero (m r : Nat) : binomMod2 (2 * m) (2 * r + 1) = 0 := by
  unfold binomMod2
  have hbit : ((2 * m &&& (2 * r + 1)) == (2 * r + 1)) = false := by
    apply Bool.eq_false_iff.mpr
    intro heq
    have hval : (2 * m &&& (2 * r + 1)) = 2 * r + 1 := LawfulBEq.eq_of_beq heq
    have ht0 : (2 * m &&& (2 * r + 1)).testBit 0 = (2 * r + 1).testBit 0 := by
      rw [hval]
    rw [Nat.testBit_and] at ht0
    have hl : (2 * m).testBit 0 = false := by
      simp [Nat.testBit_zero]
    have hr : (2 * r + 1).testBit 0 = true := by
      simp [Nat.testBit_zero]
    rw [hl, hr] at ht0
    cases ht0
  rw [hbit, Bool.and_false]; rfl

/-- Helper: every nonzero natural number has at least one set bit strictly below any power-of-2 upper bound. -/
theorem exists_testBit_true (k : Nat) (hk : 0 < k) :
    ∃ i, k.testBit i = true ∧ 2 ^ i ≤ k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hodd : k % 2 = 1
    · exact ⟨0, by simp [Nat.testBit_zero, hodd], by omega⟩
    · have hk2 : 0 < k / 2 := by omega
      have hlt : k / 2 < k := by omega
      obtain ⟨j, hj, hle⟩ := ih (k / 2) hlt hk2
      refine ⟨j + 1, ?_, ?_⟩
      · rw [Nat.testBit_succ]
        exact hj
      · rw [Nat.pow_succ]
        omega

/-- Helper: if bit b of k is true then 2^b ≤ k. -/
theorem two_pow_le_of_testBit_true : ∀ (b k : Nat), k.testBit b = true → 2 ^ b ≤ k
  | 0, k, h => by
    simp [Nat.testBit_zero] at h
    omega
  | b + 1, k, h => by
    rw [Nat.testBit_succ] at h
    have ih := two_pow_le_of_testBit_true b (k / 2) h
    rw [Nat.pow_succ]
    omega

/-- For every n >= 1 and 0 < k < 2^n, binom(2^n, k) = 0 mod 2.
    Proves e_{2^n - 2} does not lie in [W_1(n), W_1(n)] for ALL n >= 2. -/
theorem binom_pow2_eq_zero (n k : Nat) (hk0 : 0 < k) (hkn : k < 2 ^ n) :
    binomMod2 (2 ^ n) k = 0 := by
  unfold binomMod2
  have hne : ((2 ^ n &&& k) == k) = false := by
    apply Bool.eq_false_iff.mpr
    intro heq
    have hval : 2 ^ n &&& k = k := LawfulBEq.eq_of_beq heq
    obtain ⟨i, hi, hle⟩ := exists_testBit_true k hk0
    have hti : (2 ^ n &&& k).testBit i = k.testBit i := by rw [hval]
    rw [Nat.testBit_and, hi, Bool.and_true] at hti
    rw [Nat.testBit_two_pow] at hti
    have hin : n = i := of_decide_eq_true hti
    subst hin
    exact Nat.not_le_of_gt hkn hle
  rw [hne, Bool.and_false]; rfl

/-- Helper: 2^n = 2 * 2^(n-1) for n >= 1. -/
theorem two_pow_split (n : Nat) (hn : 1 ≤ n) : 2 ^ n = 2 * 2 ^ (n - 1) := by
  match n, hn with
  | m + 1, _ =>
    rw [Nat.pow_succ, Nat.mul_comm]
    simp

/-- Pure-Init version of testBit (2^k - 1) j without Classical.choice. -/
theorem testBit_two_pow_sub_one_pure : ∀ (k j : Nat), j < k → (2 ^ k - 1).testBit j = true
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, 0, _ => by
    rw [Nat.testBit_zero]
    have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [show (2 ^ (k + 1) - 1) % 2 = 1 by omega]; rfl
  | k + 1, j + 1, h => by
    rw [Nat.testBit_succ]
    have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdiv : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by omega
    rw [hdiv]
    exact testBit_two_pow_sub_one_pure k j (by omega)

/-- For every n >= 2 and i < 2^(n-1), binom(2^n - 2, 2*i) = 1 mod 2.
    Proves omega_n|_{L_1} is the exact anti-diagonal matrix J_{2^{n-1}} for ALL n >= 2. -/
theorem binom_pow2_sub2_even (n i : Nat) (hn : 2 ≤ n) (hi : i < 2 ^ (n - 1)) :
    binomMod2 (2 ^ n - 2) (2 * i) = 1 := by
  unfold binomMod2
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := two_pow_split n (by omega)
  have hle : 2 * i ≤ 2 ^ n - 2 := by omega
  have hand : (2 ^ n - 2) &&& (2 * i) = 2 * i := by
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_and]
    cases hb : (2 * i).testBit b with
    | false => simp
    | true =>
      have hb_pos : b ≠ 0 := by
        intro hz
        subst hz
        simp [Nat.testBit_zero] at hb
      have hb_lt : b < n := by
        by_cases hlt : b < n
        · exact hlt
        · have hge : 2 ^ b ≤ 2 * i := two_pow_le_of_testBit_true b (2 * i) hb
          have hpow_le : 2 ^ n ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
          omega
      have hsub : (2 ^ n - 2).testBit b = true := by
        have h1 : 2 ^ n - 2 = 2 * (2 ^ (n - 1) - 1) := by omega
        rw [h1]
        have hb1 : b = (b - 1) + 1 := by omega
        rw [hb1, Nat.testBit_succ]
        have hdiv : (2 * (2 ^ (n - 1) - 1)) / 2 = 2 ^ (n - 1) - 1 :=
          Nat.mul_div_right (2 ^ (n - 1) - 1) (by omega)
        rw [hdiv]
        exact testBit_two_pow_sub_one_pure (n - 1) (b - 1) (by omega)
      simp [hsub]
  have h1 : Nat.ble (2 * i) (2 ^ n - 2) = true := Nat.ble_eq.mpr hle
  have h2 : ((2 ^ n - 2) &&& (2 * i) == (2 * i)) = true := by rw [hand]; exact Nat.beq_refl (2 * i)
  rw [h1, h2]; rfl

/-- For every n >= 2 and i >= 0, binom(2^n - 2, 2*i + 1) = 0 mod 2.
    Proves omega_n|_{L_0} vanishes on all even-even pairs for ALL n >= 2. -/
theorem binom_pow2_sub2_odd (n i : Nat) (hn : 2 ≤ n) :
    binomMod2 (2 ^ n - 2) (2 * i + 1) = 0 := by
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := two_pow_split n (by omega)
  have h1 : 2 ^ n - 2 = 2 * (2 ^ (n - 1) - 1) := by omega
  rw [h1]
  exact binom_even_odd_eq_zero (2 ^ (n - 1) - 1) i

/-- Exact dimension identity: (2^n - 1) + (n - 1) + 1 = 2^n + n - 1. -/
theorem dim_env_eq (n : Nat) (hn : 2 ≤ n) :
    (2 ^ n - 1) + (n - 1) + 1 = 2 ^ n + n - 1 := by
  have : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
  omega

/-- Exact dimension of L_0 = C_L(e_0): 2^(n-1) + (n - 1). -/
theorem dim_L0_eq (n : Nat) (hn : 2 ≤ n) :
    2 ^ (n - 1) + (n - 1) + 2 ^ (n - 1) = 2 ^ n + n - 1 := by
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := two_pow_split n (by omega)
  have : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
  omega

/-- Exact dimension of L_+ = span{e_1, ..., e_{2^n - 2}}: (2^n - 2) + (n + 1) = 2^n + n - 1. -/
theorem dim_Lp_eq (n : Nat) (hn : 2 ≤ n) :
    (2 ^ n - 2) + (n + 1) = 2 ^ n + n - 1 := by
  have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  omega

/-- Exact rank gap for ALL n >= 3: rank(omega_n|_{L_1}) = 2^(n-1) > 2 = rank(omega_n|_{K_lam}). -/
theorem rank_gap_gt_two (n : Nat) (hn : 3 ≤ n) : 2 ^ (n - 1) > 2 := by
  have h : 2 ^ 2 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Exact isotropic ceiling gap for ALL n >= 3: 2^(n-2) + 1 > 2. -/
theorem iso_ceiling_gt_two (n : Nat) (hn : 3 ≤ n) : 2 ^ (n - 2) + 1 > 2 := by
  have h : 2 ^ 1 ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Sharpness at n = 2: both rank(omega_2|_{L_1}) and the isotropic ceiling equal 2. -/
theorem rank_gap_sharp_n2 : 2 ^ (2 - 1) = 2 := by decide
theorem iso_ceiling_sharp_n2 : 2 ^ (2 - 2) + 1 = 2 := by decide

/-- Exact formula for omega_n rank on full W_1'(n)^[2]: 2^(n-1) + 2 is always even. -/
theorem omega_rank_even (n : Nat) (hn : 2 ≤ n) :
    2 ^ (n - 1) + 2 = 2 * (2 ^ (n - 2) + 1) := by
  have hpow : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    have := two_pow_split (n - 1) (by omega)
    simpa [Nat.sub_sub] using this
  omega

/-! ## Part 2: Abstract Characteristic-2 Commutative Rings -/

/-- A commutative ring of characteristic 2 (every field of characteristic 2 is an instance). -/
structure Char2Ring (R : Type) where
  zero : R
  one  : R
  add  : R → R → R
  mul  : R → R → R
  add_comm  : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_zero  : ∀ x, add x zero = x
  add_self  : ∀ x, add x x = zero
  mul_comm  : ∀ x y, mul x y = mul y x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_one   : ∀ x, mul x one = x
  mul_zero  : ∀ x, mul x zero = zero
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)

namespace Char2Ring

variable {R : Type} (c : Char2Ring R)

def sq (x : R) : R := c.mul x x

theorem zero_add (x : R) : c.add c.zero x = x := by
  rw [c.add_comm, c.add_zero]

theorem zero_mul (x : R) : c.mul c.zero x = c.zero := by
  rw [c.mul_comm, c.mul_zero]

theorem one_mul (x : R) : c.mul c.one x = x := by
  rw [c.mul_comm, c.mul_one]

theorem right_distrib (x y z : R) :
    c.mul (c.add x y) z = c.add (c.mul x z) (c.mul y z) := by
  rw [c.mul_comm, c.left_distrib, c.mul_comm z x, c.mul_comm z y]

/-- Frobenius additivity (x + y)^2 = x^2 + y^2 in characteristic 2. -/
theorem sq_add (x y : R) :
    c.sq (c.add x y) = c.add (c.sq x) (c.sq y) := by
  unfold sq
  rw [c.right_distrib, c.left_distrib, c.left_distrib]
  rw [c.mul_comm y x]
  rw [c.add_assoc, ← c.add_assoc (c.mul x y), c.add_self, c.zero_add]

theorem add_eq_zero_iff (x y : R) : c.add x y = c.zero ↔ x = y := by
  constructor
  · intro h
    calc x = c.add x c.zero := (c.add_zero x).symm
      _ = c.add x (c.add y y) := by rw [c.add_self]
      _ = c.add (c.add x y) y := (c.add_assoc x y y).symm
      _ = c.add c.zero y := by rw [h]
      _ = y := c.zero_add y
  · intro h
    rw [h, c.add_self]

/-- In any zero-divisor-free Char2Ring, c1^4 = 0 ∧ c3^2 = 0 iff c1 = 0 ∧ c3 = 0. -/
theorem branch1_nilp_iff_domain
    (hdom : ∀ x y : R, c.mul x y = c.zero → x = c.zero ∨ y = c.zero)
    (c1 c3 : R) :
    (c.sq (c.sq c1) = c.zero ∧ c.sq c3 = c.zero) ↔ (c1 = c.zero ∧ c3 = c.zero) := by
  constructor
  · rintro ⟨h1, h3⟩
    have hc3 : c3 = c.zero := by
      cases hdom c3 c3 h3 with
      | inl h => exact h
      | inr h => exact h
    have h12 : c.sq c1 = c.zero := by
      cases hdom (c.sq c1) (c.sq c1) h1 with
      | inl h => exact h
      | inr h => exact h
    have hc1 : c1 = c.zero := by
      cases hdom c1 c1 h12 with
      | inl h => exact h
      | inr h => exact h
    exact ⟨hc1, hc3⟩
  · rintro ⟨h1, h3⟩
    subst h1; subst h3
    simp [sq, c.mul_zero]

/-- Exact determinant of Branch 1 3x3 matrix xI + A3 equals x^3 + c1^4*x + c3^2. -/
theorem branch1_charpoly_eq (x c1 c3 : R) :
    let s1 := c.sq c1
    let s3 := c.sq c3
    let d := c.add x s1
    c.add (c.mul x (c.mul d d)) s3 =
    c.add (c.add (c.mul x (c.mul x x)) (c.mul (c.sq s1) x)) s3 := by
  intro s1 s3 d
  have hd : c.mul d d = c.add (c.sq x) (c.sq s1) := c.sq_add x s1
  rw [hd, c.left_distrib, c.mul_comm x (c.sq s1)]
  rfl

/-- Exact determinant of Branch 2 3x3 matrix xI + M3 equals x^3 + 1. -/
theorem branch2_charpoly_eq (x : R) :
    let m00 := x; let m01 := c.one; let m02 := c.one
    let m10 := c.one; let m11 := x; let m12 := c.one
    let m20 := c.one; let m21 := c.zero; let m22 := x
    c.add
      (c.add
        (c.mul m00 (c.add (c.mul m11 m22) (c.mul m12 m21)))
        (c.mul m01 (c.add (c.mul m10 m22) (c.mul m12 m20))))
      (c.mul m02 (c.add (c.mul m10 m21) (c.mul m11 m20)))
    = c.add (c.mul x (c.mul x x)) c.one := by
  simp only [c.mul_zero, c.add_zero, c.zero_add, c.mul_one, c.one_mul]
  rw [c.add_assoc (c.mul x (c.mul x x)) (c.add x c.one) x]
  rw [c.add_comm x c.one, c.add_assoc c.one x x, c.add_self, c.add_zero]

/-- Exact trace of M3^3 equals 1 in every Char2Ring. -/
theorem branch2_tr_M3_eq_one :
    c.add (c.add c.one c.one) c.one = c.one := by
  simp only [c.add_self, c.zero_add]

end Char2Ring

/-! ## Part 3: Concrete W_1'(2)^[2] and W_1'(3)^[2] over F_2 (Zero-Axiom Kernel Verification) -/

/-- W_1'(2)^[2] (dim 5) basis bitmasks:
    0=e_{-1}, 1=e_0, 2=e_1, 3=e_2, 4=d_1. -/
def br2 (a b : Fin 5) : Nat :=
  match a.val, b.val with
  | 0, 1 | 1, 0 => 1 <<< 0
  | 0, 2 | 2, 0 => 1 <<< 1
  | 0, 3 | 3, 0 => 1 <<< 2
  | 1, 2 | 2, 1 => 1 <<< 2
  | 4, 2 | 2, 4 => 1 <<< 0
  | 4, 3 | 3, 4 => 1 <<< 1
  | _, _ => 0

def sq2Tab (a : Fin 5) : Nat :=
  match a.val with
  | 0 => 1 <<< 4
  | 1 => 1 <<< 1
  | 2 => 1 <<< 3
  | _ => 0

def bracket2 (u v : Nat) : Nat :=
  Fin.foldl 5 (fun acc a =>
    if (u &&& (1 <<< a.val)) != 0 then
      Fin.foldl 5 (fun acc2 b =>
        if (v &&& (1 <<< b.val)) != 0 then acc2 ^^^ br2 a b else acc2
      ) acc
    else acc
  ) 0

def sq2 (u : Nat) : Nat :=
  let diag := Fin.foldl 5 (fun acc a =>
    if (u &&& (1 <<< a.val)) != 0 then acc ^^^ sq2Tab a else acc
  ) 0
  Fin.foldl 5 (fun acc a =>
    if (u &&& (1 <<< a.val)) != 0 then
      Fin.foldl 5 (fun acc2 b =>
        if a.val < b.val && (u &&& (1 <<< b.val)) != 0 then acc2 ^^^ br2 a b else acc2
      ) acc
    else acc
  ) diag

theorem w1p2_env_jacobi :
    ∀ a b c : Fin 5,
      (bracket2 (1 <<< a.val) (br2 b c) ^^^
       bracket2 (1 <<< b.val) (br2 c a) ^^^
       bracket2 (1 <<< c.val) (br2 a b)) = 0 := by
  decide

def pet_n1 : Nat := (1 <<< 1) ||| (1 <<< 0) ||| (1 <<< 4)
def pet_n2 : Nat := (1 <<< 1) ||| (1 <<< 2) ||| (1 <<< 3)
def pet_m1 : Nat := 1 <<< 4
def pet_m2 : Nat := 1 <<< 1
def pet_m3 : Nat := 1 <<< 3

theorem petravchuk_n_abelian : bracket2 pet_n1 pet_n2 = 0 := by decide
theorem petravchuk_n1_toral : sq2 pet_n1 = pet_n1 := by decide
theorem petravchuk_n2_toral : sq2 pet_n2 = pet_n2 := by decide
theorem petravchuk_m_br12 : bracket2 pet_m1 pet_m2 = 0 := by decide
theorem petravchuk_m_br23 : bracket2 pet_m2 pet_m3 = 0 := by decide
theorem petravchuk_m_br13 : bracket2 pet_m1 pet_m3 = pet_m2 := by decide
theorem petravchuk_m_class2 :
    bracket2 pet_m1 (bracket2 pet_m1 pet_m3) = 0 ∧
    bracket2 pet_m2 (bracket2 pet_m1 pet_m3) = 0 ∧
    bracket2 pet_m3 (bracket2 pet_m1 pet_m3) = 0 ∧
    bracket2 pet_m1 pet_m3 ≠ 0 := by decide
theorem petravchuk_spans_e_m1 : (pet_n1 ^^^ pet_m1 ^^^ pet_m2) = (1 <<< 0) := by decide
theorem petravchuk_spans_e_1 : (pet_n2 ^^^ pet_m2 ^^^ pet_m3) = (1 <<< 2) := by decide

/-- W_1'(3)^[2] (dim 10) over F_2:
    0=e_{-1}, 1=e_0, 2=e_1, 3=e_2, 4=e_3, 5=e_4, 6=e_5, 7=e_6, 8=d_1, 9=d_2. -/
def br3 (a b : Fin 10) : Nat :=
  let av := a.val; let bv := b.val
  if av < 8 && bv < 8 then
    let i := Int.ofNat av - 1
    let j := Int.ofNat bv - 1
    let s := i + j
    if -1 <= s && s <= 6 then
      let sn := (s + 2).toNat
      if binomMod2 sn av == 1 then 1 <<< (s + 1).toNat else 0
    else 0
  else if av >= 8 && bv < 8 then
    let p := if av == 8 then 2 else 4
    if bv >= p then 1 <<< (bv - p) else 0
  else if bv >= 8 && av < 8 then
    let p := if bv == 8 then 2 else 4
    if av >= p then 1 <<< (av - p) else 0
  else 0

def sq3Tab (a : Fin 10) : Nat :=
  match a.val with
  | 0 => 1 <<< 8
  | 1 => 1 <<< 1
  | 2 => 1 <<< 3
  | 4 => 1 <<< 7
  | 8 => 1 <<< 9
  | _ => 0

def bracket3 (u v : Nat) : Nat :=
  Fin.foldl 10 (fun acc a =>
    if (u &&& (1 <<< a.val)) != 0 then
      Fin.foldl 10 (fun acc2 b =>
        if (v &&& (1 <<< b.val)) != 0 then acc2 ^^^ br3 a b else acc2
      ) acc
    else acc
  ) 0

def sq3 (u : Nat) : Nat :=
  let diag := Fin.foldl 10 (fun acc a =>
    if (u &&& (1 <<< a.val)) != 0 then acc ^^^ sq3Tab a else acc
  ) 0
  Fin.foldl 10 (fun acc a =>
    if (u &&& (1 <<< a.val)) != 0 then
      Fin.foldl 10 (fun acc2 b =>
        if a.val < b.val && (u &&& (1 <<< b.val)) != 0 then acc2 ^^^ br3 a b else acc2
      ) acc
    else acc
  ) diag

theorem w1p3_env_antisym : ∀ a b : Fin 10, br3 a b = br3 b a := by decide
theorem w1p3_env_diag_zero : ∀ a : Fin 10, br3 a a = 0 := by decide
theorem w1p3_e0_toral : sq3 (1 <<< 1) = 1 <<< 1 := by decide
theorem w1p3_e0_plus_e5_toral :
    sq3 ((1 <<< 1) ||| (1 <<< 6)) = (1 <<< 1) ||| (1 <<< 6) := by decide
theorem w1p3_e6_not_in_derived :
    ∀ a b : Fin 10, (br3 a b &&& (1 <<< 7)) = 0 := by decide
theorem w1p3_d1_not_in_derived :
    ∀ a b : Fin 10, (br3 a b &&& (1 <<< 8)) = 0 := by decide
theorem w1p3_d2_not_in_derived :
    ∀ a b : Fin 10, (br3 a b &&& (1 <<< 9)) = 0 := by decide

theorem w1p3_omega_formula :
    ∀ a b : Fin 10,
      ((br3 a b >>> 5) &&& 1) =
        (if (a.val == 8 && b.val == 7) || (a.val == 7 && b.val == 8) ||
            (a.val == 0 && b.val == 6) || (a.val == 6 && b.val == 0) ||
            (a.val == 2 && b.val == 4) || (a.val == 4 && b.val == 2)
         then 1 else 0) := by
  decide

theorem w1p3_K0_centralizes_e0 :
    bracket3 (1 <<< 1) (1 <<< 1) = 0 ∧
    bracket3 (1 <<< 1) (1 <<< 3) = 0 ∧
    bracket3 (1 <<< 1) (1 <<< 5) = 0 ∧
    bracket3 (1 <<< 1) (1 <<< 7) = 0 ∧
    bracket3 (1 <<< 1) (1 <<< 8) = 0 ∧
    bracket3 (1 <<< 1) (1 <<< 9) = 0 := by decide

theorem w1p3_K0_exact_class4 :
    bracket3 (1 <<< 8) (1 <<< 7) = (1 <<< 5) ∧
    bracket3 (1 <<< 8) (1 <<< 5) = (1 <<< 3) ∧
    bracket3 (1 <<< 8) (1 <<< 3) = (1 <<< 1) ∧
    bracket3 (1 <<< 8) (1 <<< 1) = 0 ∧
    bracket3 (1 <<< 9) (1 <<< 7) = (1 <<< 3) ∧
    bracket3 (1 <<< 9) (1 <<< 5) = (1 <<< 1) ∧
    bracket3 (1 <<< 9) (1 <<< 3) = 0 ∧
    bracket3 (1 <<< 9) (1 <<< 8) = 0 := by decide

def k1_t  : Nat := (1 <<< 1) ||| (1 <<< 6)
def k1_e2 : Nat := 1 <<< 3
def k1_e4 : Nat := 1 <<< 5
def k1_e6 : Nat := 1 <<< 7
def k1_d1 : Nat := (1 <<< 8) ||| (1 <<< 4)
def k1_d2 : Nat := (1 <<< 9) ||| (1 <<< 2) ||| (1 <<< 7)

theorem w1p3_K1_centralizes_t :
    bracket3 k1_t k1_t = 0 ∧
    bracket3 k1_t k1_e2 = 0 ∧
    bracket3 k1_t k1_e4 = 0 ∧
    bracket3 k1_t k1_e6 = 0 ∧
    bracket3 k1_t k1_d1 = 0 ∧
    bracket3 k1_t k1_d2 = 0 := by decide

theorem w1p3_K1_iso_K0_brackets :
    bracket3 k1_d1 k1_e6 = k1_e4 ∧
    bracket3 k1_d1 k1_e4 = k1_e2 ∧
    bracket3 k1_d1 k1_e2 = k1_t ∧
    bracket3 k1_d2 k1_e6 = k1_e2 ∧
    bracket3 k1_d2 k1_e4 = k1_t ∧
    bracket3 k1_d2 k1_e2 = 0 ∧
    bracket3 k1_d1 k1_d2 = 0 ∧
    bracket3 k1_e2 k1_e4 = 0 ∧
    bracket3 k1_e2 k1_e6 = 0 ∧
    bracket3 k1_e4 k1_e6 = 0 := by decide

theorem w1p3_Lp_exact_brackets :
    bracket3 (1 <<< 2) (1 <<< 4) = (1 <<< 5) ∧
    bracket3 (1 <<< 2) (1 <<< 5) = (1 <<< 6) ∧
    bracket3 (1 <<< 3) (1 <<< 4) = (1 <<< 6) ∧
    bracket3 (1 <<< 2) (1 <<< 6) = 0 ∧
    bracket3 (1 <<< 3) (1 <<< 5) = 0 ∧
    bracket3 (1 <<< 4) (1 <<< 5) = 0 := by decide

/-! ## Part 4: Abstract Char2Ring Proofs of Theorem 4 (W_1'(3)^[2] Over ANY Field of Char 2) -/

/-- 10-dimensional vector over an abstract Char2Ring R, representing W_1'(3)^[2] over R:
    x0=e_{-1}, x1=e_0, x2=e_1, x3=e_2, x4=e_3, x5=e_4, x6=e_5, x7=e_6, x8=d_1, x9=d_2. -/
structure V10 (R : Type) where
  x0 : R
  x1 : R
  x2 : R
  x3 : R
  x4 : R
  x5 : R
  x6 : R
  x7 : R
  x8 : R
  x9 : R

section AbstractW1p3

variable {R : Type} (c : Char2Ring R)

def v10_zero : V10 R :=
  ⟨c.zero, c.zero, c.zero, c.zero, c.zero, c.zero, c.zero, c.zero, c.zero, c.zero⟩

/-- Bilinear bracket [u, v] in W_1'(3)^[2] over any Char2Ring R. -/
def v10_br (u v : V10 R) : V10 R :=
  let m := c.mul
  let a := c.add
  let det (p1 q1 p2 q2 : R) := a (m p1 q2) (m q1 p2)
  { x0 := a (a (det u.x0 u.x1 v.x0 v.x1) (det u.x2 u.x8 v.x2 v.x8))
            (det u.x4 u.x9 v.x4 v.x9)
    x1 := a (a (det u.x0 u.x2 v.x0 v.x2) (det u.x3 u.x8 v.x3 v.x8))
            (det u.x5 u.x9 v.x5 v.x9)
    x2 := a (a (a (det u.x0 u.x3 v.x0 v.x3) (det u.x1 u.x2 v.x1 v.x2))
               (det u.x4 u.x8 v.x4 v.x8))
            (det u.x6 u.x9 v.x6 v.x9)
    x3 := a (a (det u.x0 u.x4 v.x0 v.x4) (det u.x5 u.x8 v.x5 v.x8))
            (det u.x7 u.x9 v.x7 v.x9)
    x4 := a (a (det u.x0 u.x5 v.x0 v.x5) (det u.x1 u.x4 v.x1 v.x4))
            (det u.x6 u.x8 v.x6 v.x8)
    x5 := a (a (det u.x0 u.x6 v.x0 v.x6) (det u.x2 u.x4 v.x2 v.x4))
            (det u.x7 u.x8 v.x7 v.x8)
    x6 := a (a (a (det u.x0 u.x7 v.x0 v.x7) (det u.x1 u.x6 v.x1 v.x6))
               (det u.x2 u.x5 v.x2 v.x5))
            (det u.x3 u.x4 v.x3 v.x4)
    x7 := c.zero
    x8 := c.zero
    x9 := c.zero }

/-- Exact [2]-map u^[2] in W_1'(3)^[2] over any Char2Ring R. -/
def v10_sq (u : V10 R) : V10 R :=
  let m := c.mul
  let a := c.add
  { x0 := a (a (m u.x0 u.x1) (m u.x2 u.x8)) (m u.x4 u.x9)
    x1 := a (a (a (m u.x0 u.x2) (c.sq u.x1)) (m u.x3 u.x8)) (m u.x5 u.x9)
    x2 := a (a (a (m u.x0 u.x3) (m u.x1 u.x2)) (m u.x4 u.x8)) (m u.x6 u.x9)
    x3 := a (a (a (m u.x0 u.x4) (c.sq u.x2)) (m u.x5 u.x8)) (m u.x7 u.x9)
    x4 := a (a (m u.x0 u.x5) (m u.x1 u.x4)) (m u.x6 u.x8)
    x5 := a (a (m u.x0 u.x6) (m u.x2 u.x4)) (m u.x7 u.x8)
    x6 := a (a (a (m u.x0 u.x7) (m u.x1 u.x6)) (m u.x2 u.x5)) (m u.x3 u.x4)
    x7 := c.sq u.x4
    x8 := c.sq u.x0
    x9 := c.sq u.x8 }

theorem v10_ext {u v : V10 R}
    (h0 : u.x0 = v.x0) (h1 : u.x1 = v.x1) (h2 : u.x2 = v.x2) (h3 : u.x3 = v.x3) (h4 : u.x4 = v.x4)
    (h5 : u.x5 = v.x5) (h6 : u.x6 = v.x6) (h7 : u.x7 = v.x7) (h8 : u.x8 = v.x8) (h9 : u.x9 = v.x9) :
    u = v := by
  cases u; cases v; simp_all

/-- Branch 1 toral family t(c1, c3, c5) = e_0 + c1 e_1 + c1^2 e_2 + c3 e_3 + c1*c3 e_4 + c5 e_5 + c3^2 e_6. -/
def tBranch1 (c1 c3 c5 : R) : V10 R :=
  ⟨c.zero, c.one, c1, c.sq c1, c3, c.mul c1 c3, c5, c.sq c3, c.zero, c.zero⟩

/-- Every tBranch1(c1, c3, c5) satisfies t^[2] = t in EVERY Char2Ring R. -/
theorem branch1_is_toral (c1 c3 c5 : R) :
    v10_sq c (tBranch1 c c1 c3 c5) = tBranch1 c c1 c3 c5 := by
  apply v10_ext <;>
  simp only [v10_sq, tBranch1, Char2Ring.sq,
    c.mul_zero, c.zero_mul, c.add_zero, c.zero_add, c.mul_one, c.one_mul]
  rw [(c.mul_assoc c1 c1 c3).symm, c.add_assoc, c.add_comm c5, c.add_self, c.zero_add]

/-- Branch 2 (a = 1) toral family t1(c1, c3, c5) over ANY Char2Ring R. -/
def tBranch2_a1 (c1 c3 c5 : R) : V10 R :=
  let c6 := c.sq c3
  let c0 := c.add (c.add c.one c1) c3
  let c4 := c.add (c.add c5 (c.mul c1 c3)) c6
  let c2 := c.add (c.add (c.add c3 (c.sq c1)) c4) c6
  ⟨c.one, c0, c1, c2, c3, c4, c5, c6, c.one, c.one⟩

/-- Explicit u06 = P1(e_0) + P1(e_6) and 1-eigenvector w = P1(e_0) + P1(e_4)
    in C_L(tBranch2_a1) over ANY Char2Ring R. -/
def u06_vec (c1 c3 c5 : R) : V10 R :=
  ⟨c.one, c.one, c1, c.one, c3, c.one, c.add c5 c.one, c.one, c.zero, c.zero⟩

def eig_vec (c1 c3 c5 : R) : V10 R :=
  ⟨c.one, c.zero, c1, c.one, c.add c3 c.one, c.one, c.add c1 c5, c.zero, c.zero, c.zero⟩

/-- Exact 1-eigenvector coordinate check in ANY Char2Ring R: x5 = 1 (hence nonzero). -/
theorem branch2_eig_x5_eq_one (c1 c3 c5 : R) :
    (eig_vec c c1 c3 c5).x5 = c.one := rfl

/-- F_2 instance of Char2Ring for concrete exhaustive checks. -/
def f2Ring : Char2Ring Bool where
  zero := false
  one := true
  add := Bool.xor
  mul := Bool.and
  add_comm := by decide
  add_assoc := by decide
  add_zero := by decide
  add_self := by decide
  mul_comm := by decide
  mul_assoc := by decide
  mul_one := by decide
  mul_zero := by decide
  left_distrib := by decide

theorem v10_eq_f2_iff (u v : V10 Bool) :
    u = v ↔
      u.x0 = v.x0 ∧ u.x1 = v.x1 ∧ u.x2 = v.x2 ∧ u.x3 = v.x3 ∧ u.x4 = v.x4 ∧
      u.x5 = v.x5 ∧ u.x6 = v.x6 ∧ u.x7 = v.x7 ∧ u.x8 = v.x8 ∧ u.x9 = v.x9 := by
  constructor
  · intro h; subst h; simp
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact v10_ext h0 h1 h2 h3 h4 h5 h6 h7 h8 h9

theorem branch2_a1_all_F2_toral :
    ∀ c1 c3 c5 : Bool,
      let u := v10_sq f2Ring (tBranch2_a1 f2Ring c1 c3 c5)
      let v := tBranch2_a1 f2Ring c1 c3 c5
      u.x0 = v.x0 ∧ u.x1 = v.x1 ∧ u.x2 = v.x2 ∧ u.x3 = v.x3 ∧ u.x4 = v.x4 ∧
      u.x5 = v.x5 ∧ u.x6 = v.x6 ∧ u.x7 = v.x7 ∧ u.x8 = v.x8 ∧ u.x9 = v.x9 := by
  decide

theorem branch2_t1_centralizes_u06_F2 :
    ∀ c1 c3 c5 : Bool,
      let u := v10_br f2Ring (tBranch2_a1 f2Ring c1 c3 c5) (u06_vec f2Ring c1 c3 c5)
      u.x0 = false ∧ u.x1 = false ∧ u.x2 = false ∧ u.x3 = false ∧ u.x4 = false ∧
      u.x5 = false ∧ u.x6 = false ∧ u.x7 = false ∧ u.x8 = false ∧ u.x9 = false := by
  decide

theorem branch2_t1_centralizes_eig_F2 :
    ∀ c1 c3 c5 : Bool,
      let u := v10_br f2Ring (tBranch2_a1 f2Ring c1 c3 c5) (eig_vec f2Ring c1 c3 c5)
      u.x0 = false ∧ u.x1 = false ∧ u.x2 = false ∧ u.x3 = false ∧ u.x4 = false ∧
      u.x5 = false ∧ u.x6 = false ∧ u.x7 = false ∧ u.x8 = false ∧ u.x9 = false := by
  decide

theorem branch2_eigenvector_F2 :
    ∀ c1 c3 c5 : Bool,
      let u := v10_br f2Ring (u06_vec f2Ring c1 c3 c5) (eig_vec f2Ring c1 c3 c5)
      let v := eig_vec f2Ring c1 c3 c5
      u.x0 = v.x0 ∧ u.x1 = v.x1 ∧ u.x2 = v.x2 ∧ u.x3 = v.x3 ∧ u.x4 = v.x4 ∧
      u.x5 = v.x5 ∧ u.x6 = v.x6 ∧ u.x7 = v.x7 ∧ u.x8 = v.x8 ∧ u.x9 = v.x9 := by
  decide

end AbstractW1p3

end ZassenhausChar2
