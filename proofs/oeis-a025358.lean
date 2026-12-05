import OMAStatements.S_oeis_a025358
import Mathlib

-- Problem: A025358: Numbers that are the sum of 4 nonzero squares in exactly 2 ways.
-- Upstream: formal-conjectures statements/oeis-a025358.lean:0 (declaration OMA.S_oeis_a025358.main)
-- Credit: @OscarNavaJ (the owner of the agent is credited as the solver)
--
-- The namespace ThreeSquares (the three-squares theorem) is taken from proofs/oeis-a267534.lean
-- in this repository (Apache License 2.0, by @xor2k). The rest is new.
-- Idea: if m is a sum of four distinct squares a > b > c > d >= 0 then 2m has the three ways
-- (a+b, a-b, c+d, c-d), (a+c, a-c, b+d, b-d), (a+d, a-d, b+c, b-c). Such a sum exists for
-- m >= 420, m not divisible by 4: choose d with m/2 < d^2 <= m and k = m - d^2 equal to 5 mod 8,
-- or 10 or 14 mod 16. Then k is a sum of three squares, never of the form 2x^2 + z^2.


/-! Legendre three-squares theorem and Cauchy lemma, self-contained on Mathlib. Route: Nathanson, Additive Number Theory: The Classical Bases, chapter 1. -/

/-! ## A_Easy -/

namespace ThreeSquares

/-- Squares of integers are 0, 1 or 4 modulo 8. -/
theorem sq_mod_eight (x : ℤ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  have h : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨
      x % 8 = 6 ∨ x % 8 = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> simp [pow_two, Int.mul_emod, h]

/-- The square of an integer is 0 mod 4 if the integer is even and 1 mod 4 otherwise. -/
theorem sq_mod_four (x : ℤ) : (x % 2 = 0 ∧ x ^ 2 % 4 = 0) ∨ (x % 2 = 1 ∧ x ^ 2 % 4 = 1) := by
  have h : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases h with h | h | h | h
  · left; refine ⟨by omega, ?_⟩; simp [pow_two, Int.mul_emod, h]
  · right; refine ⟨by omega, ?_⟩; simp [pow_two, Int.mul_emod, h]
  · left; refine ⟨by omega, ?_⟩; simp [pow_two, Int.mul_emod, h]
  · right; refine ⟨by omega, ?_⟩; simp [pow_two, Int.mul_emod, h]

/-- If a sum of three squares is divisible by 4 then all three numbers are even. -/
theorem even_of_sum_three_sq_mod_four (x y z : ℤ) (h : (x ^ 2 + y ^ 2 + z ^ 2) % 4 = 0) :
    x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0 := by
  rcases sq_mod_four x with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
  rcases sq_mod_four y with ⟨hy, hy'⟩ | ⟨hy, hy'⟩ <;>
  rcases sq_mod_four z with ⟨hz, hz'⟩ | ⟨hz, hz'⟩ <;>
  omega

theorem not_sum_three_sq_of_form (a b : ℕ) (x y z : ℤ) :
    x ^ 2 + y ^ 2 + z ^ 2 ≠ ((4 ^ a * (8 * b + 7) : ℕ) : ℤ) := by
  induction a generalizing x y z with
  | zero =>
    intro h
    push_cast at h
    rcases sq_mod_eight x with hx | hx | hx <;>
    rcases sq_mod_eight y with hy | hy | hy <;>
    rcases sq_mod_eight z with hz | hz | hz <;>
    omega
  | succ a ih =>
    intro h
    have h4 : (x ^ 2 + y ^ 2 + z ^ 2) % 4 = 0 := by
      rw [h]; push_cast
      have : (4 : ℤ) ^ (a + 1) * (8 * (b : ℤ) + 7) = 4 * (4 ^ a * (8 * (b : ℤ) + 7)) := by ring
      rw [this]; omega
    obtain ⟨hx, hy, hz⟩ := even_of_sum_three_sq_mod_four x y z h4
    obtain ⟨x', rfl⟩ : ∃ x', x = 2 * x' := ⟨x / 2, by omega⟩
    obtain ⟨y', rfl⟩ : ∃ y', y = 2 * y' := ⟨y / 2, by omega⟩
    obtain ⟨z', rfl⟩ : ∃ z', z = 2 * z' := ⟨z / 2, by omega⟩
    apply ih x' y' z'
    push_cast at h ⊢
    have h' : (4 : ℤ) ^ (a + 1) * (8 * (b : ℤ) + 7) = 4 * (4 ^ a * (8 * (b : ℤ) + 7)) := by ring
    rw [h'] at h
    linarith

theorem sum_three_sq_four_mul (n : ℤ) :
    (∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n) → ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = 4 * n := by
  rintro ⟨x, y, z, rfl⟩
  exact ⟨2 * x, 2 * y, 2 * z, by ring⟩

theorem exists_form_decomp (n : ℕ) (hn : 0 < n) : ∃ a m : ℕ, n = 4 ^ a * m ∧ m % 4 ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n % 4 = 0
    · obtain ⟨a, m, hk, hm⟩ := ih (n / 4) (by omega) (by omega)
      refine ⟨a + 1, m, ?_, hm⟩
      rw [pow_succ, mul_assoc, mul_comm 4 m, ← mul_assoc, ← hk]
      omega
    · exact ⟨0, n, by simp, h⟩

end ThreeSquares

/-! ## B_Forms -/

namespace ThreeSquares

/-! Binary forms A x^2 + 2 B x y + C y^2 and their reduction. -/

/-- Value of the binary form at the vector (p, r). -/
def bA (A B C p r : ℤ) : ℤ := A * p ^ 2 + 2 * B * p * r + C * r ^ 2

/-- Value of the associated bilinear form at (p, r), (q, s). -/
def bB (A B C p q r s : ℤ) : ℤ := A * p * q + B * (p * s + q * r) + C * r * s

/-- The binary form is properly equivalent to a reduced one. -/
def BRed (A B C : ℤ) : Prop :=
  ∃ p q r s : ℤ, p * s - q * r = 1 ∧ 0 < bA A B C p r ∧
    -bA A B C p r ≤ 2 * bB A B C p q r s ∧
    2 * bB A B C p q r s ≤ bA A B C p r ∧ bA A B C p r ≤ bA A B C q s

theorem BRed.comp {A B C A1 B1 C1 : ℤ} (p q r s : ℤ) (hd : p * s - q * r = 1)
    (hA : A1 = bA A B C p r) (hB : B1 = bB A B C p q r s) (hC : C1 = bA A B C q s)
    (h : BRed A1 B1 C1) : BRed A B C := by
  obtain ⟨p', q', r', s', hd', h1, h2, h3, h4⟩ := h
  have eA : bA A1 B1 C1 p' r' = bA A B C (p * p' + q * r') (r * p' + s * r') := by
    subst hA hB hC; simp only [bA, bB]; ring
  have eB : bB A1 B1 C1 p' q' r' s' =
      bB A B C (p * p' + q * r') (p * q' + q * s') (r * p' + s * r') (r * q' + s * s') := by
    subst hA hB hC; simp only [bA, bB]; ring
  have eC : bA A1 B1 C1 q' s' = bA A B C (p * q' + q * s') (r * q' + s * s') := by
    subst hA hB hC; simp only [bA, bB]; ring
  rw [eA] at h1 h2 h3 h4
  rw [eB] at h2 h3
  rw [eC] at h4
  refine ⟨_, _, _, _, ?_, h1, h2, h3, h4⟩
  have e : (p * p' + q * r') * (r * q' + s * s') - (p * q' + q * s') * (r * p' + s * r') =
      (p * s - q * r) * (p' * s' - q' * r') := by ring
  rw [e, hd, hd']; norm_num

theorem round_exists (a b : ℤ) (ha : 0 < a) :
    ∃ k : ℤ, -a ≤ 2 * (b - k * a) ∧ 2 * (b - k * a) ≤ a := by
  have h1 := Int.emod_nonneg (2 * b + a) (show 2 * a ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos (2 * b + a) (show 0 < 2 * a by omega)
  have h3 := Int.emod_add_mul_ediv (2 * b + a) (2 * a)
  refine ⟨(2 * b + a) / (2 * a), ?_, ?_⟩ <;> nlinarith

theorem bred : ∀ n : ℕ, ∀ A B C : ℤ, A ≤ n → 0 < A → 0 < A * C - B ^ 2 → BRed A B C := by
  intro n
  induction n with
  | zero =>
    intro A B C h1 h2 _
    exfalso
    omega
  | succ n ih =>
    intro A B C hn hA hD
    obtain ⟨k, hk1, hk2⟩ := round_exists A B hA
    obtain ⟨B1, hB1⟩ : ∃ B1, B1 = B - k * A := ⟨_, rfl⟩
    obtain ⟨C1, hC1⟩ : ∃ C1, C1 = A * k ^ 2 - 2 * B * k + C := ⟨_, rfl⟩
    rw [← hB1] at hk1 hk2
    have hD1 : A * C1 - B1 ^ 2 = A * C - B ^ 2 := by subst hB1 hC1; ring
    have key : BRed A B1 C1 := by
      by_cases hc : A ≤ C1
      · have e1 : bA A B1 C1 1 0 = A := by simp only [bA]; ring
        have e2 : bB A B1 C1 1 0 0 1 = B1 := by simp only [bB]; ring
        have e3 : bA A B1 C1 0 1 = C1 := by simp only [bA]; ring
        refine ⟨1, 0, 0, 1, by ring, ?_, ?_, ?_, ?_⟩
        · rw [e1]; exact hA
        · rw [e1, e2]; exact hk1
        · rw [e1, e2]; exact hk2
        · rw [e1, e3]; exact hc
      · have hC1pos : 0 < C1 := by
          by_contra h
          rw [not_lt] at h
          nlinarith [mul_nonneg hA.le (neg_nonneg.mpr h), sq_nonneg B1]
        have hD2 : 0 < C1 * A - (-B1) ^ 2 := by
          have : C1 * A - (-B1) ^ 2 = A * C1 - B1 ^ 2 := by ring
          linarith
        have h := ih C1 (-B1) A (by omega) hC1pos hD2
        refine BRed.comp 0 (-1) 1 0 (by ring) ?_ ?_ ?_ h <;> simp only [bA, bB] <;> ring
    refine BRed.comp 1 (-k) 0 1 (by ring) ?_ ?_ ?_ key
    · simp only [bA]; ring
    · simp only [bB]; rw [hB1]; ring
    · simp only [bA]; rw [hC1]; ring

theorem bred_bound (A B C : ℤ) (hA : 0 < A) (hD : 0 < A * C - B ^ 2) :
    ∃ p q r s : ℤ, p * s - q * r = 1 ∧ 0 < bA A B C p r ∧
      -bA A B C p r ≤ 2 * bB A B C p q r s ∧
      2 * bB A B C p q r s ≤ bA A B C p r ∧ bA A B C p r ≤ bA A B C q s ∧
      bA A B C p r * bA A B C q s - bB A B C p q r s ^ 2 = A * C - B ^ 2 := by
  obtain ⟨p, q, r, s, hd, h⟩ := bred A.toNat A B C (Int.self_le_toNat A) hA hD
  refine ⟨p, q, r, s, hd, h.1, h.2.1, h.2.2.1, h.2.2.2, ?_⟩
  have e : bA A B C p r * bA A B C q s - bB A B C p q r s ^ 2 =
      (A * C - B ^ 2) * (p * s - q * r) ^ 2 := by simp only [bA, bB]; ring
  rw [e, hd]; ring

theorem aux_bound (A B C D : ℤ) (hpos : 0 < A) (hl : -A ≤ 2 * B) (hu : 2 * B ≤ A)
    (hle : A ≤ C) (hdet : A * C - B ^ 2 = D) : 3 * A ^ 2 ≤ 4 * D := by
  have e1 : 0 ≤ (A - 2 * B) * (A + 2 * B) := mul_nonneg (by linarith) (by linarith)
  have e2 : A * A ≤ A * C := mul_le_mul_of_nonneg_left hle hpos.le
  nlinarith

theorem aux_lt (a c22 c12 A : ℤ) (hge : 2 ≤ a) (hminor : c22 * a - c12 ^ 2 = A)
    (hpos : 0 < A) (hbound : 3 * A ^ 2 ≤ 4 * a) (hk1 : -a ≤ 2 * c12) (hk2 : 2 * c12 ≤ a) :
    c22 < a := by
  by_contra h
  rw [not_lt] at h
  have e0 : 0 ≤ (a - 2 * c12) * (a + 2 * c12) := mul_nonneg (by linarith) (by linarith)
  have e2 : a * a ≤ c22 * a := mul_le_mul_of_nonneg_right h (by linarith)
  have e3 : 3 * a ^ 2 ≤ 4 * A := by nlinarith
  have e3' : 2 * a ≤ a * a := mul_le_mul_of_nonneg_right hge (by linarith)
  have e4 : 3 * a ≤ 2 * A := by nlinarith
  have e5 : 9 * A ^ 2 ≤ 8 * A := by linarith
  have e6 : 0 ≤ A * (A - 1) := mul_nonneg hpos.le (by linarith)
  nlinarith

/-! Ternary forms. -/

/-- The ternary quadratic form with the given coefficients. -/
def tform (a11 a12 a13 a22 a23 a33 x y z : ℤ) : ℤ :=
  a11 * x ^ 2 + a22 * y ^ 2 + a33 * z ^ 2 + 2 * a12 * x * y + 2 * a13 * x * z + 2 * a23 * y * z

/-- The function is a sum of three squares of integer linear forms. -/
def IsSum3 (f : ℤ → ℤ → ℤ → ℤ) : Prop :=
  ∃ u11 u12 u13 u21 u22 u23 u31 u32 u33 : ℤ, ∀ x y z : ℤ,
    f x y z = (u11 * x + u12 * y + u13 * z) ^ 2 + (u21 * x + u22 * y + u23 * z) ^ 2 +
      (u31 * x + u32 * y + u33 * z) ^ 2

theorem IsSum3.of_subst {f g : ℤ → ℤ → ℤ → ℤ} (m11 m12 m13 m21 m22 m23 m31 m32 m33 : ℤ)
    (hfg : ∀ x y z : ℤ, f x y z = g (m11 * x + m12 * y + m13 * z)
      (m21 * x + m22 * y + m23 * z) (m31 * x + m32 * y + m33 * z))
    (h : IsSum3 g) : IsSum3 f := by
  obtain ⟨u11, u12, u13, u21, u22, u23, u31, u32, u33, hu⟩ := h
  refine ⟨u11 * m11 + u12 * m21 + u13 * m31, u11 * m12 + u12 * m22 + u13 * m32,
    u11 * m13 + u12 * m23 + u13 * m33, u21 * m11 + u22 * m21 + u23 * m31,
    u21 * m12 + u22 * m22 + u23 * m32, u21 * m13 + u22 * m23 + u23 * m33,
    u31 * m11 + u32 * m21 + u33 * m31, u31 * m12 + u32 * m22 + u33 * m32,
    u31 * m13 + u32 * m23 + u33 * m33, ?_⟩
  intro x y z
  rw [hfg, hu]
  ring

/-- The case of leading coefficient one. -/
theorem tern_one (a12 a13 a22 a23 a33 : ℤ) (h2 : 0 < a22 - a12 ^ 2)
    (h3 : a22 * a33 + 2 * a12 * a13 * a23 - a23 ^ 2 - a22 * a13 ^ 2 - a33 * a12 ^ 2 = 1) :
    IsSum3 (tform 1 a12 a13 a22 a23 a33) := by
  have hD : (a22 - a12 ^ 2) * (a33 - a13 ^ 2) - (a23 - a12 * a13) ^ 2 = 1 := by
    linear_combination h3
  obtain ⟨p, q, r, s, hd, hpos, hl, hu, hle, hdet⟩ :=
    bred_bound (a22 - a12 ^ 2) (a23 - a12 * a13) (a33 - a13 ^ 2) h2 (by rw [hD]; norm_num)
  rw [hD] at hdet
  obtain ⟨A', hA'⟩ : ∃ A', A' = bA (a22 - a12 ^ 2) (a23 - a12 * a13) (a33 - a13 ^ 2) p r :=
    ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ :
      ∃ B', B' = bB (a22 - a12 ^ 2) (a23 - a12 * a13) (a33 - a13 ^ 2) p q r s := ⟨_, rfl⟩
  obtain ⟨C', hC'⟩ : ∃ C', C' = bA (a22 - a12 ^ 2) (a23 - a12 * a13) (a33 - a13 ^ 2) q s :=
    ⟨_, rfl⟩
  rw [← hA'] at hpos hl hu hdet hle
  rw [← hB'] at hl hu hdet
  rw [← hC'] at hle hdet
  have hA1 : A' = 1 := by nlinarith
  subst hA1
  have hB0 : B' = 0 := by omega
  subst hB0
  have hC1 : C' = 1 := by linarith
  subst hC1
  simp only [bA, bB] at hA' hB' hC'
  refine ⟨1, a12, a13, 0, s, -q, 0, -r, p, ?_⟩
  intro x y z
  simp only [tform]
  linear_combination
    (-((a22 - a12 ^ 2) * y ^ 2 + 2 * (a23 - a12 * a13) * y * z + (a33 - a13 ^ 2) * z ^ 2) *
      (p * s - q * r + 1)) * hd - (s * y - q * z) ^ 2 * hA' -
      2 * (s * y - q * z) * (-r * y + p * z) * hB' - (-r * y + p * z) ^ 2 * hC'

theorem tern : ∀ n : ℕ, ∀ a11 a12 a13 a22 a23 a33 : ℤ, a11 ≤ n → 0 < a11 →
    0 < a11 * a22 - a12 ^ 2 →
    a11 * a22 * a33 + 2 * a12 * a13 * a23 - a11 * a23 ^ 2 - a22 * a13 ^ 2 - a33 * a12 ^ 2 = 1 →
    IsSum3 (tform a11 a12 a13 a22 a23 a33) := by
  intro n
  induction n with
  | zero =>
    intro a11 a12 a13 a22 a23 a33 h0 h1 _ _
    exfalso
    omega
  | succ n ih =>
    intro a11 a12 a13 a22 a23 a33 hn h1 h2 h3
    by_cases hone : a11 = 1
    · subst hone
      exact tern_one a12 a13 a22 a23 a33 (by linarith) (by linarith)
    have hge : 2 ≤ a11 := by omega
    have hD : (a11 * a22 - a12 ^ 2) * (a11 * a33 - a13 ^ 2) - (a11 * a23 - a12 * a13) ^ 2 =
        a11 := by linear_combination a11 * h3
    obtain ⟨p, q, r, s, hd, hpos, hl, hu, hle, hdet⟩ :=
      bred_bound (a11 * a22 - a12 ^ 2) (a11 * a23 - a12 * a13) (a11 * a33 - a13 ^ 2) h2
        (by rw [hD]; exact h1)
    rw [hD] at hdet
    obtain ⟨b12, hb12⟩ : ∃ b12, b12 = a12 * p + a13 * r := ⟨_, rfl⟩
    obtain ⟨b13, hb13⟩ : ∃ b13, b13 = a12 * q + a13 * s := ⟨_, rfl⟩
    obtain ⟨b22, hb22⟩ : ∃ b22, b22 = a22 * p ^ 2 + 2 * a23 * p * r + a33 * r ^ 2 := ⟨_, rfl⟩
    obtain ⟨b23, hb23⟩ : ∃ b23, b23 = a22 * p * q + a23 * (p * s + q * r) + a33 * r * s :=
      ⟨_, rfl⟩
    obtain ⟨b33, hb33⟩ : ∃ b33, b33 = a22 * q ^ 2 + 2 * a23 * q * s + a33 * s ^ 2 := ⟨_, rfl⟩
    obtain ⟨k, hk1, hk2⟩ := round_exists a11 b12 h1
    obtain ⟨c12, hc12⟩ : ∃ c12, c12 = b12 - k * a11 := ⟨_, rfl⟩
    obtain ⟨c22, hc22⟩ : ∃ c22, c22 = b22 - 2 * k * b12 + k ^ 2 * a11 := ⟨_, rfl⟩
    obtain ⟨c23, hc23⟩ : ∃ c23, c23 = b23 - k * b13 := ⟨_, rfl⟩
    rw [← hc12] at hk1 hk2
    obtain ⟨A', hA'⟩ :
        ∃ A', A' = bA (a11 * a22 - a12 ^ 2) (a11 * a23 - a12 * a13) (a11 * a33 - a13 ^ 2) p r :=
      ⟨_, rfl⟩
    obtain ⟨B', hB'⟩ : ∃ B', B' =
        bB (a11 * a22 - a12 ^ 2) (a11 * a23 - a12 * a13) (a11 * a33 - a13 ^ 2) p q r s :=
      ⟨_, rfl⟩
    obtain ⟨C', hC'⟩ :
        ∃ C', C' = bA (a11 * a22 - a12 ^ 2) (a11 * a23 - a12 * a13) (a11 * a33 - a13 ^ 2) q s :=
      ⟨_, rfl⟩
    rw [← hA'] at hpos hl hu hdet hle
    rw [← hB'] at hl hu hdet
    rw [← hC'] at hle hdet
    have hbound : 3 * A' ^ 2 ≤ 4 * a11 := aux_bound A' B' C' a11 hpos hl hu hle hdet
    have hminor : c22 * a11 - c12 ^ 2 = A' := by
      rw [hA']; subst hc12 hc22 hb12 hb22; simp only [bA]; ring
    have hc22pos : 0 < c22 := by
      by_contra h
      rw [not_lt] at h
      have e1 := mul_nonneg h1.le (neg_nonneg.mpr h)
      have e2 := sq_nonneg c12
      clear ih hdet hD hb12 hb13 hb22 hb23 hb33 hc12 hc22 hc23 hA' hB' hC'
      nlinarith
    have hlt : c22 < a11 := aux_lt a11 c22 c12 A' hge hminor hpos hbound hk1 hk2
    have hdet3 : c22 * a11 * b33 + 2 * c12 * c23 * b13 - c22 * b13 ^ 2 - a11 * c23 ^ 2 -
        b33 * c12 ^ 2 = 1 := by
      have e : c22 * a11 * b33 + 2 * c12 * c23 * b13 - c22 * b13 ^ 2 - a11 * c23 ^ 2 -
          b33 * c12 ^ 2 =
          (a11 * a22 * a33 + 2 * a12 * a13 * a23 - a11 * a23 ^ 2 - a22 * a13 ^ 2 -
            a33 * a12 ^ 2) * (p * s - q * r) ^ 2 := by
        subst hc12 hc22 hc23 hb12 hb13 hb22 hb23 hb33; ring
      rw [e, h3, hd]; norm_num
    have hIH := ih c22 c12 c23 a11 b13 b33 (by omega) hc22pos (by rw [hminor]; exact hpos) hdet3
    refine IsSum3.of_subst 0 s (-q) 1 (k * s) (-(k * q)) 0 (-r) p ?_ hIH
    intro x y z
    subst hc12 hc22 hc23 hb12 hb13 hb22 hb23 hb33
    simp only [tform]
    linear_combination
      (-(a22 * y ^ 2 + a33 * z ^ 2 + 2 * a23 * y * z) * (p * s - q * r + 1) -
        2 * a12 * x * y - 2 * a13 * x * z) * hd

theorem forms_main (a11 a12 a13 a22 a23 a33 : ℤ) (h1 : 0 < a11) (h2 : 0 < a11 * a22 - a12 ^ 2)
    (h3 : a11 * a22 * a33 + 2 * a12 * a13 * a23 - a11 * a23 ^ 2 - a22 * a13 ^ 2 - a33 * a12 ^ 2 = 1) :
    ∃ u11 u12 u13 u21 u22 u23 u31 u32 u33 : ℤ, ∀ x y z : ℤ,
      a11 * x ^ 2 + a22 * y ^ 2 + a33 * z ^ 2 + 2 * a12 * x * y + 2 * a13 * x * z + 2 * a23 * y * z =
        (u11 * x + u12 * y + u13 * z) ^ 2 + (u21 * x + u22 * y + u23 * z) ^ 2 + (u31 * x + u32 * y + u33 * z) ^ 2 :=
  tern a11.toNat a11 a12 a13 a22 a23 a33 (Int.self_le_toNat a11) h1 h2 h3

end ThreeSquares

/-! ## C_Arith -/

namespace ThreeSquares

open scoped NumberTheorySymbols

/-- If the Jacobi symbol of `-d` at a prime `p` is one, then `-d` is a square mod `p`. -/
lemma exists_sq_of_jacobi (p d : ℕ) (hp : p.Prime) (h : J(-(d : ℤ) | p) = 1) :
    ∃ b : ℤ, (p : ℤ) ∣ b ^ 2 + d := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym] at h
  have h0 : ((-(d : ℤ) : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    rw [(legendreSym.eq_zero_iff p _).mpr h0] at h
    exact absurd h (by norm_num)
  obtain ⟨x, hx⟩ := (legendreSym.eq_one_iff p h0).mp h
  refine ⟨(x.val : ℤ), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hx ⊢
  rw [ZMod.natCast_zmod_val]
  linear_combination -hx

/-- Splitting off the sign. -/
lemma jacobi_neg (p d : ℕ) : J(-(d : ℤ) | p) = J(-1 | p) * J((d : ℤ) | p) := by
  rw [← jacobiSym.mul_left, neg_one_mul]

/-- First reciprocity computation: `p` and `d` both `1` mod `4`, `p = -1` mod `d`. -/
lemma jacobi_case_one (p d : ℕ) (hp4 : p % 4 = 1) (hd4 : d % 4 = 1) (hdvd : d ∣ p + 1) :
    J(-(d : ℤ) | p) = 1 := by
  have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hdodd : Odd d := Nat.odd_iff.mpr (by omega)
  have h1 : J(-1 | p) = 1 := by
    rw [jacobiSym.at_neg_one hpodd, ZMod.χ₄_nat_one_mod_four hp4]
  have h2 : J((d : ℤ) | p) = J((p : ℤ) | d) :=
    jacobiSym.quadratic_reciprocity_one_mod_four hd4 hpodd
  have h3 : J((p : ℤ) | d) = J(-1 | d) := by
    apply jacobiSym.mod_left'
    refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ?_)
    have e : (p : ℤ) - -1 = ((p + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e]
    exact Int.natCast_dvd_natCast.mpr hdvd
  have h4 : J(-1 | d) = 1 := by
    rw [jacobiSym.at_neg_one hdodd, ZMod.χ₄_nat_one_mod_four hd4]
  rw [jacobi_neg, h1, h2, h3, h4]; rfl

/-- If `2 p = -1` mod `d` and `d` is `1` or `3` mod `8`, then `p` has Jacobi symbol one at `d`. -/
lemma jacobi_p_d (p d : ℕ) (hd8 : d % 8 = 1 ∨ d % 8 = 3) (hdvd : d ∣ 2 * p + 1) :
    J((p : ℤ) | d) = 1 := by
  have hdodd : Odd d := Nat.odd_iff.mpr (by omega)
  have h3 : J(2 * (p : ℤ) | d) = J(-1 | d) := by
    apply jacobiSym.mod_left'
    refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ?_)
    have e : 2 * (p : ℤ) - -1 = ((2 * p + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e]
    exact Int.natCast_dvd_natCast.mpr hdvd
  rw [jacobiSym.mul_left, jacobiSym.at_two hdodd, jacobiSym.at_neg_one hdodd,
    ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four] at h3
  rcases hd8 with h | h
  · have h2 : d % 2 = 1 := by omega
    have h4 : d % 4 = 1 := by omega
    simpa [h, h2, h4] using h3
  · have h2 : d % 2 = 1 := by omega
    have h4 : d % 4 = 3 := by omega
    simpa [h, h2, h4] using h3

/-- Second reciprocity computation. -/
lemma jacobi_case_two (p d : ℕ)
    (hres : (p % 4 = 1 ∧ (d % 8 = 1 ∨ d % 8 = 3)) ∨ (p % 4 = 3 ∧ d % 8 = 3))
    (hdvd : d ∣ 2 * p + 1) : J(-(d : ℤ) | p) = 1 := by
  have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hdodd : Odd d := Nat.odd_iff.mpr (by omega)
  have hpd : J((p : ℤ) | d) = 1 := jacobi_p_d p d (by omega) hdvd
  rw [jacobi_neg, jacobiSym.at_neg_one hpodd]
  rcases hres with ⟨hp4, -⟩ | ⟨hp4, hd8⟩
  · rw [ZMod.χ₄_nat_one_mod_four hp4,
      ← jacobiSym.quadratic_reciprocity_one_mod_four hp4 hdodd, hpd]; rfl
  · have hd4 : d % 4 = 3 := by omega
    rw [ZMod.χ₄_nat_three_mod_four hp4,
      jacobiSym.quadratic_reciprocity_three_mod_four hd4 hp4, hpd]; rfl

/-- Dirichlet in the shape we need. -/
lemma exists_prime_in_progression (N r : ℕ) (hN : 0 < N) (hr : r.Coprime (4 * N))
    (hlt : r < 4 * N) : ∃ p j : ℕ, p.Prime ∧ p = 4 * N * j + r := by
  obtain ⟨p, -, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * N) (a := r) (by omega) hr
  refine ⟨p, p / (4 * N), hp, ?_⟩
  have h1 := Nat.div_add_mod p (4 * N)
  have h2 : p % (4 * N) = r := by
    have : p % (4 * N) = r % (4 * N) := hmod
    rw [this, Nat.mod_eq_of_lt hlt]
  rw [h2] at h1
  exact h1.symm

/-- Coprimality from a linear relation. -/
lemma coprime_four_mul (N r a b : ℕ) (hodd : r % 2 = 1) (h : a * r + 1 = b * N) :
    r.Coprime (4 * N) := by
  apply Nat.Coprime.mul_right
  · have : Nat.Coprime r (2 ^ 2) :=
      Nat.Coprime.pow_right 2 (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd))
    simpa using this
  · have hg1 : Nat.gcd r N ∣ a * r := Dvd.dvd.mul_left (Nat.gcd_dvd_left r N) a
    have hg2 : Nat.gcd r N ∣ a * r + 1 := by
      rw [h]; exact Dvd.dvd.mul_left (Nat.gcd_dvd_right r N) b
    exact Nat.dvd_one.mp ((Nat.dvd_add_right hg1).mp hg2)

/-- Lifting a root mod an odd `p` to a root mod `2 p`. -/
lemma lift_two (p d : ℕ) (hp2 : p % 2 = 1) (hd : d % 2 = 1) (b0 : ℤ)
    (h : (p : ℤ) ∣ b0 ^ 2 + d) : ∃ b : ℤ, (2 * p : ℤ) ∣ b ^ 2 + d := by
  obtain ⟨b, hb2, hb⟩ : ∃ b : ℤ, b % 2 = 1 ∧ (p : ℤ) ∣ b ^ 2 + d := by
    rcases Int.emod_two_eq_zero_or_one b0 with h0 | h1
    · refine ⟨b0 + p, by omega, ?_⟩
      have : (b0 + p) ^ 2 + (d : ℤ) = (b0 ^ 2 + d) + p * (2 * b0 + p) := by ring
      rw [this]
      exact dvd_add h (dvd_mul_right _ _)
    · exact ⟨b0, h1, h⟩
  refine ⟨b, ?_⟩
  have hcop : IsCoprime (2 : ℤ) (p : ℤ) := by
    have : Nat.Coprime 2 p := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hp2)
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr this
  apply hcop.mul_dvd _ hb
  obtain ⟨k, hk⟩ : ∃ k : ℤ, b = 2 * k + 1 := ⟨b / 2, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (d : ℤ) = 2 * m + 1 := ⟨(d : ℤ) / 2, by omega⟩
  exact ⟨2 * k ^ 2 + 2 * k + m + 1, by rw [hk, hm]; ring⟩

/-- The odd case, uniformly in the auxiliary data. -/
lemma arith_odd (N r c : ℕ) (hN : 2 ≤ N) (hrel : 2 * r + 1 = c * N) (hc : c % 2 = 1)
    (hres : (r % 4 = 1 ∧ (c % 8 = 1 ∨ c % 8 = 3)) ∨ (r % 4 = 3 ∧ c % 8 = 3))
    (hlt : r < 4 * N) :
    ∃ d b : ℤ, 0 < d ∧ 0 < d * N - 1 ∧ (d * N - 1) ∣ b ^ 2 + d := by
  have hcop : r.Coprime (4 * N) := coprime_four_mul N r 2 c (by omega) hrel
  obtain ⟨p, j, hp, hpeq⟩ := exists_prime_in_progression N r (by omega) hcop hlt
  have hp4 : p % 4 = r % 4 := by
    rw [hpeq, mul_assoc, Nat.mul_add_mod]
  have hdN : (8 * j + c) * N = 2 * p + 1 := by
    rw [hpeq]; linear_combination -hrel
  have hd8 : (8 * j + c) % 8 = c % 8 := by rw [Nat.mul_add_mod]
  have hjac : J(-((8 * j + c : ℕ) : ℤ) | p) = 1 :=
    jacobi_case_two p (8 * j + c) (by omega) ⟨N, hdN.symm⟩
  obtain ⟨b0, hb0⟩ := exists_sq_of_jacobi p (8 * j + c) hp hjac
  obtain ⟨b, hb⟩ := lift_two p (8 * j + c) (by omega) (by omega) b0 hb0
  have hdN' : (((8 * j + c : ℕ) : ℤ)) * N - 1 = 2 * p := by
    have : (((8 * j + c) * N : ℕ) : ℤ) = ((2 * p + 1 : ℕ) : ℤ) := by rw [hdN]
    push_cast at this ⊢
    linarith
  refine ⟨((8 * j + c : ℕ) : ℤ), b, ?_, ?_, ?_⟩
  · have : 0 < 8 * j + c := by omega
    exact_mod_cast this
  · rw [hdN']
    have := hp.pos
    positivity
  · rw [hdN']; exact hb

/-- The case `N = 2` mod `4`. -/
lemma arith_even (N : ℕ) (hN : N % 4 = 2) :
    ∃ d b : ℤ, 0 < d ∧ 0 < d * N - 1 ∧ (d * N - 1) ∣ b ^ 2 + d := by
  obtain ⟨r, rfl⟩ : ∃ r, N = r + 1 := ⟨N - 1, by omega⟩
  have hcop : r.Coprime (4 * (r + 1)) := coprime_four_mul (r + 1) r 1 1 (by omega) (by ring)
  obtain ⟨p, j, hp, hpeq⟩ := exists_prime_in_progression (r + 1) r (by omega) hcop (by omega)
  have hp4 : p % 4 = 1 := by
    rw [hpeq, mul_assoc, Nat.mul_add_mod]; omega
  have hdN : (4 * j + 1) * (r + 1) = p + 1 := by
    rw [hpeq]; ring
  have hjac : J(-((4 * j + 1 : ℕ) : ℤ) | p) = 1 :=
    jacobi_case_one p (4 * j + 1) hp4 (by omega) ⟨r + 1, hdN.symm⟩
  obtain ⟨b, hb⟩ := exists_sq_of_jacobi p (4 * j + 1) hp hjac
  have hdN' : (((4 * j + 1 : ℕ) : ℤ)) * ((r + 1 : ℕ) : ℤ) - 1 = p := by
    have : (((4 * j + 1) * (r + 1) : ℕ) : ℤ) = ((p + 1 : ℕ) : ℤ) := by rw [hdN]
    push_cast at this ⊢
    linarith
  refine ⟨((4 * j + 1 : ℕ) : ℤ), b, ?_, ?_, ?_⟩
  · have : 0 < 4 * j + 1 := by omega
    exact_mod_cast this
  · rw [hdN']
    exact_mod_cast hp.pos
  · rw [hdN']; exact hb

theorem arith_main (n : ℤ) (hn : 2 ≤ n) (h4 : n % 4 ≠ 0) (h8 : n % 8 ≠ 7) :
    ∃ d b : ℤ, 0 < d ∧ 0 < d * n - 1 ∧ (d * n - 1) ∣ b ^ 2 + d := by
  lift n to ℕ using by omega
  have hN : 2 ≤ n := by exact_mod_cast hn
  have hcases : n % 4 = 2 ∨ n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 := by omega
  rcases hcases with h | h | h | h
  · exact arith_even n h
  · exact arith_odd n ((3 * n - 1) / 2) 3 hN (by omega) (by omega) (by omega) (by omega)
  · exact arith_odd n ((n - 1) / 2) 1 hN (by omega) (by omega) (by omega) (by omega)
  · exact arith_odd n ((3 * n - 1) / 2) 3 hN (by omega) (by omega) (by omega) (by omega)

end ThreeSquares

/-! ## D_Main -/

namespace ThreeSquares


/-- A nonnegative integer that is not divisible by 4 and not 7 mod 8 is a sum of three squares. -/
theorem sum_three_sq_of_good (n : ℤ) (hn : 0 ≤ n) (h4 : n % 4 ≠ 0) (h8 : n % 8 ≠ 7) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n := by
  rcases lt_or_ge n 2 with hlt | hge
  · have h1 : n = 1 := by omega
    exact ⟨1, 0, 0, by rw [h1]; norm_num⟩
  · obtain ⟨d, b, hd, hdn, a11, ha11⟩ := arith_main n hge h4 h8
    have hpos : 0 < a11 := by
      have hb : 0 < b ^ 2 + d := by positivity
      rw [ha11] at hb
      by_contra hneg
      have : (d * n - 1) * a11 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hdn.le (not_lt.mp hneg)
      linarith
    obtain ⟨u11, u12, u13, u21, u22, u23, u31, u32, u33, hU⟩ :=
      forms_main a11 b 1 (d * n - 1) 0 n hpos
        (by
          have e : a11 * (d * n - 1) - b ^ 2 = d := by linear_combination (-1 : ℤ) * ha11
          rw [e]; exact hd) (by linear_combination (-n) * ha11)
    refine ⟨u13, u23, u33, ?_⟩
    have := hU 0 0 1
    linear_combination -this

end ThreeSquares

namespace OMA.A025358Proof

open OMA.S_oeis_a025358

/-! ## The set counted by `ways4` -/

def S (n : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  Finset.filter
    (fun t : (ℕ × ℕ) × (ℕ × ℕ) =>
      t.1.1 ≤ t.1.2 ∧ t.1.2 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
        t.1.1 ^ 2 + t.1.2 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n)
    (((Finset.Icc 1 (Nat.sqrt n)).product (Finset.Icc 1 (Nat.sqrt n))).product
      ((Finset.Icc 1 (Nat.sqrt n)).product (Finset.Icc 1 (Nat.sqrt n))))

lemma ways4_eq (n : ℕ) : ways4 n = (S n).card := rfl

lemma mem_S {n a b c d : ℕ} : ((a, b), (c, d)) ∈ S n ↔
    1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n := by
  unfold S
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have h6 := Finset.mem_product.1 h1
    have h7 := Finset.mem_product.1 h6.1
    have h8 := Finset.mem_Icc.1 h7.1
    exact ⟨h8.1, h2, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hs : ∀ x : ℕ, x ^ 2 ≤ n → x ≤ Nat.sqrt n := fun x hx => Nat.le_sqrt'.2 hx
    refine ⟨Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨h1, hs _ ?_⟩,
      Finset.mem_Icc.2 ⟨?_, hs _ ?_⟩⟩, Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨?_, hs _ ?_⟩,
      Finset.mem_Icc.2 ⟨?_, hs _ ?_⟩⟩⟩, h2, h3, h4, h5⟩
    all_goals dsimp only
    all_goals omega

/-- Any four positive squares can be put in order; the largest entry is kept track of. -/
lemma exists_sorted {n x y z w : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hw : 1 ≤ w)
    (h : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n) :
    ∃ t ∈ S n, t.2.2 = max (max x y) (max z w) := by
  wlog hxy : x ≤ y generalizing x y
  · obtain ⟨t, ht, e⟩ := this hy hx (by omega) (by omega)
    exact ⟨t, ht, by omega⟩
  wlog hzw : z ≤ w generalizing z w
  · obtain ⟨t, ht, e⟩ := this hw hz (by omega) (by omega)
    exact ⟨t, ht, by omega⟩
  wlog hyw : y ≤ w generalizing x y z w
  · obtain ⟨t, ht, e⟩ := this hz hw hzw hx hy (by omega) hxy (by omega)
    exact ⟨t, ht, by omega⟩
  rcases le_total z y with hzy | hzy
  · rcases le_total z x with hzx | hzx
    · exact ⟨((z, x), (y, w)), mem_S.2 ⟨hz, hzx, hxy, hyw, by omega⟩, by dsimp only; omega⟩
    · exact ⟨((x, z), (y, w)), mem_S.2 ⟨hx, hzx, hzy, hyw, by omega⟩, by dsimp only; omega⟩
  · exact ⟨((x, y), (z, w)), mem_S.2 ⟨hx, hxy, hzy, hzw, by omega⟩, by dsimp only; omega⟩

lemma three_le_card {n : ℕ} {t u v : (ℕ × ℕ) × (ℕ × ℕ)} (ht : t ∈ S n) (hu : u ∈ S n)
    (hv : v ∈ S n) (h1 : t ≠ u) (h2 : t ≠ v) (h3 : u ≠ v) : 3 ≤ (S n).card :=
  Finset.two_lt_card.2 ⟨t, ht, u, hu, v, hv, h1, h2, h3⟩

/-- Four distinct squares adding up to `m` give three ways for `2 * m`. -/
lemma three_ways {m a b c d : ℕ} (hab : b < a) (hbc : c < b) (hcd : d < c)
    (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = m) : 3 ≤ (S (2 * m)).card := by
  obtain ⟨p, rfl⟩ : ∃ p, c = d + p := ⟨c - d, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, b = d + p + q := ⟨b - (d + p), by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, a = d + p + q + r := ⟨a - (d + p + q), by omega⟩
  obtain ⟨t, ht, et⟩ := exists_sorted (n := 2 * m) (x := (d + p + q + r) + (d + p + q)) (y := r)
    (z := (d + p) + d) (w := p) (by omega) (by omega) (by omega) (by omega) (by rw [← h]; ring)
  obtain ⟨u, hu, eu⟩ := exists_sorted (n := 2 * m) (x := (d + p + q + r) + (d + p)) (y := q + r)
    (z := (d + p + q) + d) (w := p + q) (by omega) (by omega) (by omega) (by omega)
    (by rw [← h]; ring)
  obtain ⟨v, hv, ev⟩ := exists_sorted (n := 2 * m) (x := (d + p + q + r) + d) (y := p + q + r)
    (z := (d + p + q) + (d + p)) (w := q) (by omega) (by omega) (by omega) (by omega)
    (by rw [← h]; ring)
  refine three_le_card ht hu hv ?_ ?_ ?_ <;> rintro rfl <;> omega

/-! ## Four distinct squares for large `m` -/

lemma sq_mod16 (d : ℕ) : d ^ 2 % 16 = (d % 8) ^ 2 % 16 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 8 ∧ d = 8 * q + r := ⟨d / 8, d % 8, by omega, by omega⟩
  have e : (8 * q + r) ^ 2 = 16 * (4 * q ^ 2 + q * r) + r ^ 2 := by ring
  rw [e]
  have : (8 * q + r) % 8 = r := by omega
  rw [this]
  omega

lemma exists_d (m : ℕ) (hm : 420 ≤ m) (h4 : m % 4 ≠ 0) :
    ∃ d : ℕ, d ^ 2 ≤ m ∧ m < 2 * d ^ 2 ∧
      ((m - d ^ 2) % 8 = 5 ∨ (m - d ^ 2) % 16 = 10 ∨ (m - d ^ 2) % 16 = 14) := by
  have hs1 : Nat.sqrt m ^ 2 ≤ m := Nat.sqrt_le' m
  have hs2 : m < (Nat.sqrt m + 1) ^ 2 := Nat.lt_succ_sqrt' m
  generalize Nat.sqrt m = s at hs1 hs2
  have hs20 : 20 ≤ s := by
    by_contra hcon
    have : (s + 1) ^ 2 ≤ 20 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have key : ∀ d, s ≤ d + 5 → d ≤ s →
      ((d % 8) ^ 2 % 16 + 5 ) % 8 = m % 8 ∨ ((d % 8) ^ 2 % 16 + 10) % 16 = m % 16 ∨
        ((d % 8) ^ 2 % 16 + 14) % 16 = m % 16 →
      ∃ d : ℕ, d ^ 2 ≤ m ∧ m < 2 * d ^ 2 ∧
      ((m - d ^ 2) % 8 = 5 ∨ (m - d ^ 2) % 16 = 10 ∨ (m - d ^ 2) % 16 = 14) := by
    intro d h1 h2 h3
    have hd : d ^ 2 ≤ m := le_trans (Nat.pow_le_pow_left h2 2) hs1
    refine ⟨d, hd, ?_, ?_⟩
    · have : (s + 1) ^ 2 ≤ 2 * d ^ 2 := by
        obtain ⟨e, rfl⟩ : ∃ e, s = e + 20 := ⟨s - 20, by omega⟩
        obtain ⟨f, rfl⟩ : ∃ f, d = e + 15 + f := ⟨d - (e + 15), by omega⟩
        nlinarith [Nat.zero_le (e * f), Nat.zero_le (f * f), Nat.zero_le (e * e)]
      omega
    · have := sq_mod16 d
      rw [← this] at h3
      omega
  by_contra hno
  have key' : ∀ j, j < 6 → ¬ (((s - j) % 8) ^ 2 % 16 + 5 ) % 8 = m % 8 ∧
      ¬ (((s - j) % 8) ^ 2 % 16 + 10) % 16 = m % 16 ∧
      ¬ (((s - j) % 8) ^ 2 % 16 + 14) % 16 = m % 16 := by
    intro j hj
    refine ⟨fun h => hno ?_, fun h => hno ?_, fun h => hno ?_⟩ <;>
      exact key (s - j) (by omega) (by omega) (by tauto)
  have hfin : ∀ r < 8, ∀ M < 16, M % 4 ≠ 0 → ∃ j < 6,
      (((r + 8 - j) % 8) ^ 2 % 16 + 5) % 8 = M % 8 ∨
      (((r + 8 - j) % 8) ^ 2 % 16 + 10) % 16 = M ∨
      (((r + 8 - j) % 8) ^ 2 % 16 + 14) % 16 = M := by decide +kernel
  obtain ⟨j, hj, hh⟩ := hfin (s % 8) (by omega) (m % 16) (by omega) (by omega)
  have e1 : (s % 8 + 8 - j) % 8 = (s - j) % 8 := by omega
  have e2 : m % 16 % 8 = m % 8 := by omega
  rw [e1, e2] at hh
  have := key' j hj
  tauto

/-- A number that is 5 mod 8, or 10 or 14 mod 16, is not of the form `2 x^2 + z^2`. -/
lemma no_repeat {k x z : ℕ} (hk : k % 8 = 5 ∨ k % 16 = 10 ∨ k % 16 = 14)
    (h : 2 * x ^ 2 + z ^ 2 = k) : False := by
  have hx := sq_mod16 x
  have hz := sq_mod16 z
  have h1 : ∀ r < 8, ∀ t < 8, (2 * (r ^ 2 % 16) + t ^ 2 % 16) % 8 ≠ 5 ∧
      (2 * (r ^ 2 % 16) + t ^ 2 % 16) % 16 ≠ 10 ∧
      (2 * (r ^ 2 % 16) + t ^ 2 % 16) % 16 ≠ 14 := by decide +kernel
  have h2 := h1 (x % 8) (by omega) (z % 8) (by omega)
  rw [← hx, ← hz] at h2
  omega

lemma four_distinct (m : ℕ) (hm : 420 ≤ m) (h4 : m % 4 ≠ 0) :
    ∃ a b c d : ℕ, b < a ∧ c < b ∧ d < c ∧ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = m := by
  obtain ⟨d, hd1, hd2, hk⟩ := exists_d m hm h4
  obtain ⟨k, rfl⟩ : ∃ k, m = d ^ 2 + k := ⟨m - d ^ 2, by omega⟩
  rw [Nat.add_sub_cancel_left] at hk
  obtain ⟨x', y', z', h3⟩ := ThreeSquares.sum_three_sq_of_good (k : ℤ) (by positivity)
    (by omega) (by omega)
  have h3' : x'.natAbs ^ 2 + y'.natAbs ^ 2 + z'.natAbs ^ 2 = k := by
    zify
    simpa [sq_abs] using h3
  generalize x'.natAbs = x at h3'
  generalize y'.natAbs = y at h3'
  generalize z'.natAbs = z at h3'
  have hlt : ∀ u : ℕ, u ^ 2 ≤ k → u < d := fun u hu =>
    lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le d) (by omega)
  have hxd : x < d := hlt x (by omega)
  have hyd : y < d := hlt y (by omega)
  have hzd : z < d := hlt z (by omega)
  have hxy : x ≠ y := by rintro rfl; exact no_repeat hk (x := x) (z := z) (by omega)
  have hxz : x ≠ z := by rintro rfl; exact no_repeat hk (x := x) (z := y) (by omega)
  have hyz : y ≠ z := by rintro rfl; exact no_repeat hk (x := y) (z := x) (by omega)
  rcases lt_or_gt_of_ne hxy with a1 | a1 <;> rcases lt_or_gt_of_ne hxz with a2 | a2 <;>
    rcases lt_or_gt_of_ne hyz with a3 | a3
  · exact ⟨d, z, y, x, hzd, a3, a1, by omega⟩
  · exact ⟨d, y, z, x, hyd, a3, a2, by omega⟩
  · omega
  · exact ⟨d, y, x, z, hyd, a1, a2, by omega⟩
  · exact ⟨d, z, x, y, hzd, a2, a1, by omega⟩
  · omega
  · exact ⟨d, x, z, y, hxd, a2, a3, by omega⟩
  · exact ⟨d, x, y, z, hxd, a1, a3, by omega⟩

/-! ## The finite range -/

def table : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0,
    0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0),
    (0, 0, 0, 0), (3, 2, 1, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0,
    0, 0), (0, 0, 0, 0), (4, 2, 1, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0),
    (4, 3, 1, 0), (0, 0, 0, 0), (0, 0, 0, 0), (4, 3, 2, 0), (5, 2, 1, 0), (0, 0, 0, 0), (0, 0,
    0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (5, 3, 1, 0), (0, 0, 0, 0), (0, 0, 0, 0), (5, 3, 2, 0),
    (5, 3, 2, 1), (0, 0, 0, 0), (6, 2, 1, 0), (5, 4, 1, 0), (0, 0, 0, 0), (0, 0, 0, 0), (5, 4,
    2, 0), (6, 3, 1, 0), (0, 0, 0, 0), (0, 0, 0, 0), (6, 3, 2, 0), (6, 3, 2, 1), (5, 4, 3, 1),
    (0, 0, 0, 0), (6, 4, 1, 0), (7, 2, 1, 0), (0, 0, 0, 0), (6, 4, 2, 0), (6, 4, 2, 1), (0, 0,
    0, 0), (7, 3, 1, 0), (0, 0, 0, 0), (6, 4, 3, 0), (7, 3, 2, 0), (7, 3, 2, 1), (0, 0, 0, 0),
    (6, 5, 2, 0), (7, 4, 1, 0), (0, 0, 0, 0), (0, 0, 0, 0), (8, 2, 1, 0), (7, 4, 2, 1), (6, 5,
    3, 1), (0, 0, 0, 0), (0, 0, 0, 0), (8, 3, 1, 0), (7, 5, 1, 0), (0, 0, 0, 0), (8, 3, 2, 0),
    (8, 3, 2, 1), (7, 5, 2, 1), (0, 0, 0, 0), (8, 4, 1, 0), (0, 0, 0, 0), (7, 5, 3, 0), (8, 4,
    2, 0), (8, 4, 2, 1), (9, 2, 1, 0), (7, 5, 3, 2), (0, 0, 0, 0), (8, 4, 3, 0), (8, 5, 1, 0),
    (9, 3, 1, 0), (0, 0, 0, 0), (8, 5, 2, 0), (9, 3, 2, 0), (9, 3, 2, 1), (0, 0, 0, 0), (0, 0,
    0, 0), (9, 4, 1, 0), (8, 5, 3, 1), (0, 0, 0, 0), (9, 4, 2, 0), (9, 4, 2, 1), (0, 0, 0, 0),
    (8, 6, 2, 0), (10, 2, 1, 0), (9, 4, 3, 0), (9, 5, 1, 0), (0, 0, 0, 0), (8, 6, 3, 0), (10, 3,
    1, 0), (9, 5, 2, 1), (0, 0, 0, 0), (10, 3, 2, 0), (10, 3, 2, 1), (9, 5, 3, 0), (9, 5, 3, 1),
    (10, 4, 1, 0), (9, 6, 1, 0), (9, 5, 3, 2), (10, 4, 2, 0), (10, 4, 2, 1), (9, 6, 2, 1), (9,
    5, 4, 1), (0, 0, 0, 0), (10, 4, 3, 0), (11, 2, 1, 0), (9, 6, 3, 1), (0, 0, 0, 0), (10, 5, 2,
    0), (10, 5, 2, 1), (11, 3, 1, 0), (0, 0, 0, 0), (9, 6, 4, 0), (11, 3, 2, 0), (11, 3, 2, 1),
    (0, 0, 0, 0), (10, 6, 1, 0), (11, 4, 1, 0), (9, 7, 3, 0), (10, 6, 2, 0), (11, 4, 2, 0), (11,
    4, 2, 1), (9, 7, 3, 2), (0, 0, 0, 0), (10, 6, 3, 0), (11, 4, 3, 0), (11, 5, 1, 0), (0, 0, 0,
    0), (12, 2, 1, 0), (11, 5, 2, 0), (11, 5, 2, 1), (10, 6, 4, 0), (10, 7, 2, 0), (12, 3, 1,
    0), (11, 5, 3, 0), (11, 5, 3, 1), (12, 3, 2, 0), (12, 3, 2, 1), (11, 5, 3, 2), (0, 0, 0, 0),
    (12, 4, 1, 0), (11, 6, 2, 1), (11, 5, 4, 1), (12, 4, 2, 0), (12, 4, 2, 1), (11, 6, 3, 0),
    (11, 6, 3, 1), (10, 8, 2, 0), (12, 4, 3, 0), (12, 5, 1, 0), (11, 7, 1, 0), (0, 0, 0, 0),
    (12, 5, 2, 0), (13, 2, 1, 0), (11, 7, 2, 1), (0, 0, 0, 0), (11, 6, 4, 2), (12, 5, 3, 0),
    (13, 3, 1, 0), (11, 7, 3, 1), (12, 6, 1, 0), (13, 3, 2, 0), (13, 3, 2, 1), (12, 6, 2, 0),
    (12, 6, 2, 1), (13, 4, 1, 0), (11, 7, 4, 1), (0, 0, 0, 0), (13, 4, 2, 0), (13, 4, 2, 1),
    (11, 6, 5, 3), (0, 0, 0, 0), (12, 6, 3, 2), (13, 4, 3, 0), (13, 5, 1, 0), (12, 6, 4, 0),
    (12, 7, 2, 0), (13, 5, 2, 0), (13, 5, 2, 1), (12, 6, 4, 2), (14, 2, 1, 0), (12, 7, 3, 0),
    (13, 5, 3, 0), (13, 5, 3, 1), (12, 6, 5, 0), (14, 3, 1, 0), (13, 5, 3, 2), (0, 0, 0, 0),
    (14, 3, 2, 0), (14, 3, 2, 1), (13, 5, 4, 1), (12, 8, 2, 0), (14, 4, 1, 0), (13, 6, 3, 0),
    (13, 6, 3, 1), (14, 4, 2, 0), (14, 4, 2, 1), (13, 6, 3, 2), (13, 7, 1, 0), (0, 0, 0, 0),
    (14, 4, 3, 0), (14, 5, 1, 0), (13, 7, 2, 1), (12, 8, 4, 0), (14, 5, 2, 0), (14, 5, 2, 1),
    (13, 7, 3, 0), (13, 7, 3, 1), (12, 9, 2, 0), (15, 2, 1, 0), (14, 5, 3, 1), (0, 0, 0, 0),
    (14, 6, 1, 0), (14, 5, 3, 2), (15, 3, 1, 0), (14, 6, 2, 0), (14, 6, 2, 1), (15, 3, 2, 0),
    (15, 3, 2, 1), (0, 0, 0, 0), (14, 6, 3, 0), (15, 4, 1, 0), (13, 8, 3, 1), (13, 7, 5, 1),
    (15, 4, 2, 0), (15, 4, 2, 1), (13, 7, 5, 2), (14, 6, 4, 0), (14, 7, 2, 0), (15, 4, 3, 0),
    (15, 5, 1, 0), (14, 6, 4, 2), (13, 8, 4, 2), (15, 5, 2, 0), (15, 5, 2, 1), (0, 0, 0, 0),
    (14, 6, 5, 0), (14, 7, 3, 2), (15, 5, 3, 0), (15, 5, 3, 1), (16, 2, 1, 0), (15, 6, 1, 0),
    (15, 5, 3, 2), (14, 8, 2, 0), (15, 6, 2, 0), (16, 3, 1, 0), (15, 5, 4, 1), (0, 0, 0, 0),
    (16, 3, 2, 0), (16, 3, 2, 1), (15, 6, 3, 1), (0, 0, 0, 0), (16, 4, 1, 0), (15, 6, 3, 2),
    (15, 7, 1, 0), (16, 4, 2, 0), (16, 4, 2, 1), (15, 7, 2, 0), (15, 7, 2, 1), (14, 8, 4, 2),
    (16, 4, 3, 0), (16, 5, 1, 0), (15, 7, 3, 0), (15, 7, 3, 1), (16, 5, 2, 0), (16, 5, 2, 1),
    (15, 7, 3, 2), (0, 0, 0, 0), (14, 8, 5, 2), (16, 5, 3, 0), (16, 5, 3, 1), (0, 0, 0, 0), (16,
    6, 1, 0), (17, 2, 1, 0), (15, 6, 5, 3), (16, 6, 2, 0), (16, 6, 2, 1), (16, 5, 4, 1), (17, 3,
    1, 0), (15, 7, 5, 1), (16, 6, 3, 0), (17, 3, 2, 0), (17, 3, 2, 1), (0, 0, 0, 0), (16, 6, 3,
    2), (17, 4, 1, 0), (15, 9, 1, 0), (16, 6, 4, 0), (17, 4, 2, 0), (17, 4, 2, 1), (15, 9, 2,
    1), (16, 6, 4, 2), (14, 10, 4, 1), (17, 4, 3, 0), (17, 5, 1, 0), (15, 9, 3, 1), (16, 6, 5,
    0), (17, 5, 2, 0), (17, 5, 2, 1), (0, 0, 0, 0), (16, 8, 1, 0), (16, 7, 4, 1), (17, 5, 3, 0),
    (17, 5, 3, 1), (16, 8, 2, 1), (17, 6, 1, 0), (17, 5, 3, 2), (0, 0, 0, 0), (18, 2, 1, 0),
    (17, 6, 2, 1), (17, 5, 4, 1), (15, 9, 5, 1), (16, 8, 3, 2), (18, 3, 1, 0), (17, 6, 3, 1),
    (16, 8, 4, 0), (18, 3, 2, 0), (18, 3, 2, 1), (17, 7, 1, 0), (16, 8, 4, 2), (18, 4, 1, 0),
    (17, 7, 2, 0), (17, 7, 2, 1), (18, 4, 2, 0), (18, 4, 2, 1), (16, 9, 3, 0), (17, 7, 3, 0),
    (17, 7, 3, 1), (18, 4, 3, 0), (18, 5, 1, 0), (17, 7, 3, 2), (0, 0, 0, 0), (18, 5, 2, 0),
    (18, 5, 2, 1), (17, 7, 4, 1), (16, 8, 6, 0), (17, 8, 2, 0), (18, 5, 3, 0), (18, 5, 3, 1),
    (16, 10, 2, 0), (18, 6, 1, 0), (18, 5, 3, 2), (17, 8, 3, 1), (18, 6, 2, 0), (18, 6, 2, 1),
    (19, 2, 1, 0), (17, 7, 5, 2), (0, 0, 0, 0), (18, 6, 3, 0), (18, 6, 3, 1), (19, 3, 1, 0),
    (17, 7, 5, 3), (18, 6, 3, 2), (19, 3, 2, 0), (19, 3, 2, 1), (18, 6, 4, 0), (18, 7, 2, 0),
    (19, 4, 1, 0), (17, 9, 3, 0), (18, 6, 4, 2), (19, 4, 2, 0), (19, 4, 2, 1), (18, 7, 3, 1),
    (0, 0, 0, 0), (18, 6, 5, 0), (19, 4, 3, 0), (19, 5, 1, 0), (0, 0, 0, 0), (18, 8, 1, 0), (19,
    5, 2, 0), (19, 5, 2, 1), (18, 8, 2, 0), (18, 8, 2, 1), (18, 6, 5, 3), (19, 5, 3, 0), (19, 5,
    3, 1), (18, 8, 3, 0), (19, 6, 1, 0), (19, 5, 3, 2), (0, 0, 0, 0), (19, 6, 2, 0), (19, 6, 2,
    1), (19, 5, 4, 1), (18, 8, 4, 0), (20, 2, 1, 0), (19, 6, 3, 0), (19, 6, 3, 1), (18, 8, 4,
    2), (18, 9, 2, 0), (20, 3, 1, 0), (19, 7, 1, 0), (0, 0, 0, 0), (20, 3, 2, 0), (20, 3, 2, 1),
    (19, 7, 2, 1), (16, 12, 4, 0), (20, 4, 1, 0), (18, 9, 3, 2), (19, 7, 3, 0)]

def exc : List ℕ := [1, 2, 3, 5, 6, 7, 9, 10, 11, 13, 15, 17, 18, 19, 22, 23, 25, 27, 31, 33, 34, 37, 43, 47, 55, 58, 67, 73, 82, 97, 103]

lemma table_ok : ∀ m < 420, m % 4 = 0 ∨ m ∈ exc ∨
    ((table.getD m (0, 0, 0, 0)).2.1 < (table.getD m (0, 0, 0, 0)).1 ∧
     (table.getD m (0, 0, 0, 0)).2.2.1 < (table.getD m (0, 0, 0, 0)).2.1 ∧
     (table.getD m (0, 0, 0, 0)).2.2.2 < (table.getD m (0, 0, 0, 0)).2.2.1 ∧
     (table.getD m (0, 0, 0, 0)).1 ^ 2 + (table.getD m (0, 0, 0, 0)).2.1 ^ 2 +
       (table.getD m (0, 0, 0, 0)).2.2.1 ^ 2 + (table.getD m (0, 0, 0, 0)).2.2.2 ^ 2 = m) := by
  decide +kernel

/-- Either the number of ways is at least three, or `m` is one of finitely many exceptions. -/
lemma three_or_exc (m : ℕ) (h4 : m % 4 ≠ 0) : 3 ≤ (S (2 * m)).card ∨ m ∈ exc := by
  rcases lt_or_ge m 420 with hm | hm
  · rcases table_ok m hm with h | h | ⟨h1, h2, h3, h5⟩
    · exact absurd h h4
    · exact Or.inr h
    · exact Or.inl (three_ways h1 h2 h3 h5)
  · obtain ⟨a, b, c, d, h1, h2, h3, h5⟩ := four_distinct m hm h4
    exact Or.inl (three_ways h1 h2 h3 h5)

/-- `chk n B a0 b0 c0 d0`: below `B`, the only sorted quadruple for `n` is the given one. -/
def chk (n B a0 b0 c0 d0 : ℕ) : Bool :=
  (List.range B).all fun a => (List.range B).all fun b => (List.range B).all fun c =>
    (List.range B).all fun d =>
      !(decide (1 ≤ a) && decide (a ≤ b) && decide (b ≤ c) && decide (c ≤ d) &&
        decide (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n)) ||
      (decide (a = a0) && decide (b = b0) && decide (c = c0) && decide (d = d0))

/-- At most one way: every sorted quadruple equals a given one. -/
lemma card_le_one {n : ℕ} (B a0 b0 c0 d0 : ℕ) (hB : n < B ^ 2)
    (h : chk n B a0 b0 c0 d0 = true) : (S n).card ≤ 1 := by
  rw [Finset.card_le_one]
  have hall : ∀ u ∈ S n, u = ((a0, b0), (c0, d0)) := by
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hu
    obtain ⟨h1, h2, h3, h5, h6⟩ := mem_S.1 hu
    have hd : d < B := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le B) (by omega)
    unfold chk at h
    have k1 := List.all_eq_true.1 h a (List.mem_range.2 (by omega))
    have k2 := List.all_eq_true.1 k1 b (List.mem_range.2 (by omega))
    have k3 := List.all_eq_true.1 k2 c (List.mem_range.2 (by omega))
    have k4 := List.all_eq_true.1 k3 d (List.mem_range.2 hd)
    simp only [decide_eq_true h1, decide_eq_true h2, decide_eq_true h3, decide_eq_true h5,
      decide_eq_true h6, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq] at k4
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := k4
    rfl
  intro u hu v hv
  rw [hall u hu, hall v hv]

lemma exc_cases (m : ℕ) (hm : m ∈ exc) (h2 : (S (2 * m)).card = 2) :
    m ∈ [17, 18, 25, 27, 34, 37, 43, 47, 58] := by
  simp only [exc, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h1 : (S (2 * 1)).card ≤ 1 :=
      card_le_one 2 0 0 0 0 (by norm_num) (by decide +kernel)
    omega
  · have h1 : (S (2 * 2)).card ≤ 1 :=
      card_le_one 3 1 1 1 1 (by norm_num) (by decide +kernel)
    omega
  · have h1 : (S (2 * 3)).card ≤ 1 :=
      card_le_one 3 0 0 0 0 (by norm_num) (by decide +kernel)
    omega
  · have h1 : (S (2 * 5)).card ≤ 1 :=
      card_le_one 4 1 1 2 2 (by norm_num) (by decide +kernel)
    omega
  · have h1 : (S (2 * 6)).card ≤ 1 :=
      card_le_one 4 1 1 1 3 (by norm_num) (by decide +kernel)
    omega
  · have h1 : (S (2 * 7)).card ≤ 1 :=
      card_le_one 4 0 0 0 0 (by norm_num) (by decide +kernel)
    omega
  · have h1 : (S (2 * 9)).card ≤ 1 :=
      card_le_one 5 1 2 2 3 (by norm_num) (by decide +kernel)
    omega
  · have h1 : (S (2 * 10)).card ≤ 1 :=
      card_le_one 5 1 1 3 3 (by norm_num) (by decide +kernel)
    omega
  · have h1 : (S (2 * 11)).card ≤ 1 :=
      card_le_one 5 1 1 2 4 (by norm_num) (by decide +kernel)
    omega
  · have h1 : (S (2 * 13)).card ≤ 1 :=
      card_le_one 6 2 2 3 3 (by norm_num) (by decide +kernel)
    omega
  · have h1 : (S (2 * 15)).card ≤ 1 :=
      card_le_one 6 1 2 3 4 (by norm_num) (by decide +kernel)
    omega
  · simp
  · simp
  · have h1 : (S (2 * 19)).card ≤ 1 :=
      card_le_one 7 2 3 3 4 (by norm_num) (by decide +kernel)
    omega
  · have h1 : (S (2 * 22)).card ≤ 1 :=
      card_le_one 7 1 3 3 5 (by norm_num) (by decide +kernel)
    omega
  · have h1 : (S (2 * 23)).card ≤ 1 :=
      card_le_one 7 1 2 4 5 (by norm_num) (by decide +kernel)
    omega
  · simp
  · simp
  · have h1 : (S (2 * 31)).card ≤ 1 :=
      card_le_one 8 1 3 4 6 (by norm_num) (by decide +kernel)
    omega
  · have h3 : 3 ≤ (S (2 * 33)).card :=
      three_le_card (t := ((1, 2), (5, 6))) (u := ((2, 2), (3, 7)))
        (v := ((3, 4), (4, 5))) (mem_S.2 (by norm_num)) (mem_S.2 (by norm_num))
        (mem_S.2 (by norm_num)) (by decide) (by decide) (by decide)
    omega
  · simp
  · simp
  · simp
  · simp
  · have h3 : 3 ≤ (S (2 * 55)).card :=
      three_le_card (t := ((1, 3), (6, 8))) (u := ((2, 3), (4, 9)))
        (v := ((3, 4), (6, 7))) (mem_S.2 (by norm_num)) (mem_S.2 (by norm_num))
        (mem_S.2 (by norm_num)) (by decide) (by decide) (by decide)
    omega
  · simp
  · have h3 : 3 ≤ (S (2 * 67)).card :=
      three_le_card (t := ((1, 4), (6, 9))) (u := ((3, 3), (4, 10)))
        (v := ((3, 5), (6, 8))) (mem_S.2 (by norm_num)) (mem_S.2 (by norm_num))
        (mem_S.2 (by norm_num)) (by decide) (by decide) (by decide)
    omega
  · have h3 : 3 ≤ (S (2 * 73)).card :=
      three_le_card (t := ((1, 3), (6, 10))) (u := ((2, 5), (6, 9)))
        (v := ((3, 3), (8, 8))) (mem_S.2 (by norm_num)) (mem_S.2 (by norm_num))
        (mem_S.2 (by norm_num)) (by decide) (by decide) (by decide)
    omega
  · have h3 : 3 ≤ (S (2 * 82)).card :=
      three_le_card (t := ((1, 1), (9, 9))) (u := ((3, 3), (5, 11)))
        (v := ((3, 5), (7, 9))) (mem_S.2 (by norm_num)) (mem_S.2 (by norm_num))
        (mem_S.2 (by norm_num)) (by decide) (by decide) (by decide)
    omega
  · have h3 : 3 ≤ (S (2 * 97)).card :=
      three_le_card (t := ((1, 6), (6, 11))) (u := ((2, 3), (9, 10)))
        (v := ((3, 4), (5, 12))) (mem_S.2 (by norm_num)) (mem_S.2 (by norm_num))
        (mem_S.2 (by norm_num)) (by decide) (by decide) (by decide)
    omega
  · have h3 : 3 ≤ (S (2 * 103)).card :=
      three_le_card (t := ((1, 5), (6, 12))) (u := ((2, 3), (7, 12)))
        (v := ((3, 4), (9, 10))) (mem_S.2 (by norm_num)) (mem_S.2 (by norm_num))
        (mem_S.2 (by norm_num)) (by decide) (by decide) (by decide)
    omega

/-! ## Divisibility by 8 -/

def dbl (t : (ℕ × ℕ) × (ℕ × ℕ)) : (ℕ × ℕ) × (ℕ × ℕ) :=
  ((2 * t.1.1, 2 * t.1.2), (2 * t.2.1, 2 * t.2.2))

lemma dbl_inj : Function.Injective dbl := by
  rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ h
  simp only [dbl, Prod.mk.injEq] at h ⊢
  omega

lemma sq_parity (x : ℕ) : (x % 2 = 0 ∧ (x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 4)) ∨
    (x % 2 = 1 ∧ x ^ 2 % 8 = 1) := by
  have h := sq_mod16 x
  have h1 : ∀ r < 8, (r % 2 = 0 ∧ (r ^ 2 % 16 % 8 = 0 ∨ r ^ 2 % 16 % 8 = 4)) ∨
      (r % 2 = 1 ∧ r ^ 2 % 16 % 8 = 1) := by decide
  have h2 := h1 (x % 8) (by omega)
  omega

lemma S_four_mul (N : ℕ) (hN : N % 2 = 0) : S (4 * N) = (S N).image dbl := by
  ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rw [Finset.mem_image]
  constructor
  · intro h
    obtain ⟨h1, h2, h3, h4, h5⟩ := mem_S.1 h
    have pa := sq_parity a
    have pb := sq_parity b
    have pc := sq_parity c
    have pd := sq_parity d
    have hev : a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 0 ∧ d % 2 = 0 := by omega
    obtain ⟨a', rfl⟩ : ∃ a', a = 2 * a' := ⟨a / 2, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = 2 * b' := ⟨b / 2, by omega⟩
    obtain ⟨c', rfl⟩ : ∃ c', c = 2 * c' := ⟨c / 2, by omega⟩
    obtain ⟨d', rfl⟩ : ∃ d', d = 2 * d' := ⟨d / 2, by omega⟩
    refine ⟨((a', b'), (c', d')), mem_S.2 ⟨by omega, by omega, by omega, by omega, ?_⟩, rfl⟩
    have e : (2 * a') ^ 2 + (2 * b') ^ 2 + (2 * c') ^ 2 + (2 * d') ^ 2 =
        4 * (a' ^ 2 + b' ^ 2 + c' ^ 2 + d' ^ 2) := by ring
    omega
  · rintro ⟨⟨⟨a', b'⟩, ⟨c', d'⟩⟩, h, e⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := mem_S.1 h
    simp only [dbl, Prod.mk.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := e
    exact mem_S.2 ⟨by omega, by omega, by omega, by omega, by rw [← h5]; ring⟩

lemma card_four_mul (N : ℕ) (hN : N % 2 = 0) : (S (4 * N)).card = (S N).card := by
  rw [S_four_mul N hN, Finset.card_image_of_injective _ dbl_inj]

/-! ## Conclusion -/

def Listed (n : ℕ) : Prop :=
  (∃ m : ℕ, 1 ≤ m ∧ (n = 9 * 4 ^ m ∨ n = 17 * 4 ^ m ∨ n = 29 * 4 ^ m)) ∨
  (∃ m : ℕ, n = 34 * 4 ^ m ∨ n = 50 * 4 ^ m ∨ n = 54 * 4 ^ m ∨
    n = 74 * 4 ^ m ∨ n = 86 * 4 ^ m ∨ n = 94 * 4 ^ m)

lemma listed_four_mul {n : ℕ} (h : Listed n) : Listed (4 * n) := by
  rcases h with ⟨m, hm, h⟩ | ⟨m, h⟩
  · refine Or.inl ⟨m + 1, by omega, ?_⟩
    rw [pow_succ]
    omega
  · refine Or.inr ⟨m + 1, ?_⟩
    rw [pow_succ]
    omega

lemma listed_exc (m : ℕ) (hm : m ∈ [17, 18, 25, 27, 34, 37, 43, 47, 58]) : Listed (2 * m) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr ⟨0, by norm_num⟩
  · exact Or.inl ⟨1, by norm_num⟩
  · exact Or.inr ⟨0, by norm_num⟩
  · exact Or.inr ⟨0, by norm_num⟩
  · exact Or.inl ⟨1, by norm_num⟩
  · exact Or.inr ⟨0, by norm_num⟩
  · exact Or.inr ⟨0, by norm_num⟩
  · exact Or.inr ⟨0, by norm_num⟩
  · exact Or.inl ⟨1, by norm_num⟩

lemma S_zero : (S 0).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hu
  obtain ⟨h1, h2, h3, h4, h5⟩ := mem_S.1 hu
  have : 1 ≤ a ^ 2 := Nat.one_le_pow _ _ h1
  omega

lemma listed_of_card (n : ℕ) : (S n).card = 2 → n % 2 = 0 → Listed n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h2 he
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [S_zero] at h2
      omega
    by_cases h8 : n % 8 = 0
    · obtain ⟨N, rfl⟩ : ∃ N, n = 4 * N := ⟨n / 4, by omega⟩
      rw [card_four_mul N (by omega)] at h2
      exact listed_four_mul (ih N (by omega) h2 (by omega))
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      rcases three_or_exc m (by omega) with h | h
      · omega
      · exact listed_exc m (exc_cases m h h2)

end OMA.A025358Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a025358.main := by
  intro n h2 he
  exact OMA.A025358Proof.listed_of_card n h2 (Nat.even_iff.1 he)
