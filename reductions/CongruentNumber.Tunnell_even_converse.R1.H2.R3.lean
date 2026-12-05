import OMAReductions.R_CongruentNumber_Tunnell_even_converse_R1
import Mathlib

-- Reduction CongruentNumber.Tunnell_even_converse.R1.H2.R3 of step CongruentNumber.Tunnell_even_converse.R1.H2
-- Credit: @tanaeem-moosa
-- Rational right-triangle parameterization from a nontorsion-by-2 point adapts the classical
-- algebraic construction in #117339 (@samuelkahessay).

/-!
# Analytical-Order Reduction of Tunnell's Even Converse (`n ≥ 127`)

Reduces `CongruentNumber.Tunnell_even_converse.R1.H2` into three clean components separating
established results from the open higher-rank BSD frontier:
- `H1` (Tunnell / Waldspurger central-value criterion, known): for even squarefree `n ≥ 127`,
  the counting equality `2 * |C(n)| = |D(n)|` yields an entire analytic continuation `L` of
  `E_n.LSeries` from `Re s > 2` with `L 1 = 0`.
- `H2` (Gross-Zagier 1986, analytic rank 1, known): if `L 1 = 0` and `deriv L 1 ≠ 0`, then
  `1 ≤ Module.finrank ℤ E_n.Point`.
- `H3` (Higher-rank weak BSD, `ord_{s=1} L ≥ 2`, open): if `L 1 = 0` and `deriv L 1 = 0`, then
  `1 ≤ Module.finrank ℤ E_n.Point`.

In `main` and accompanying lemmas, we prove unconditionally in Lean:
- `even_squarefree_mod_eight`: every even squarefree natural number satisfies `n % 8 = 2 ∨ n % 8 = 6`;
- `C_D_empty_of_mod_eight_eq_six`: when `n % 8 = 6`, both `CongruentNumber.C n` and `CongruentNumber.D n`
  are empty;
- `exists_double_ne_zero`: `1 ≤ Module.finrank ℤ G` implies `∃ P : G, (2 : ℤ) • P ≠ 0`;
- `congruentNumber_of_double_ne_zero`: any rational point `P` on `E_n : y² = x³ - n² x` with
  `(2 : ℤ) • P ≠ 0` has nonzero `y`-coordinate and yields an explicit rational right triangle
  `((x² - n²)/y, 2nx/y, (x² + n²)/y)` of area `n`.
-/

namespace OMA.R_CongruentNumber_Tunnell_even_converse_R1_H2_R3

/-- Tunnell / Waldspurger central-value vanishing (known): for even squarefree `n ≥ 127`,
`2 * |C(n)| = |D(n)|` implies `E_n.LSeries` admits an entire continuation `L` vanishing at `1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 127 ≤ n → Squarefree n → Even n →
    2 * (CongruentNumber.C n).ncard = (CongruentNumber.D n).ncard →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∀ s : ℂ, 2 < s.re → L s = E.LSeries s) ∧ L 1 = 0

/-- Gross-Zagier regime (known, analytic rank 1): if an entire continuation `L` of `E_n.LSeries`
satisfies `L 1 = 0` and `deriv L 1 ≠ 0`, then `E_n(ℚ)` has positive Mordell-Weil rank. -/
def H2 : Prop :=
  ∀ n : ℕ, 127 ≤ n → Squarefree n → Even n →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩
    ∀ L : ℂ → ℂ, Differentiable ℂ L →
      (∀ s : ℂ, 2 < s.re → L s = E.LSeries s) →
      L 1 = 0 → deriv L 1 ≠ 0 → 1 ≤ Module.finrank ℤ E.toAffine.Point

/-- Higher-rank weak BSD regime (open, `ord_{s=1} L ≥ 2`): if an entire continuation `L` of
`E_n.LSeries` satisfies `L 1 = 0` and `deriv L 1 = 0`, then `E_n(ℚ)` has positive rank. -/
def H3 : Prop :=
  ∀ n : ℕ, 127 ≤ n → Squarefree n → Even n →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩
    ∀ L : ℂ → ℂ, Differentiable ℂ L →
      (∀ s : ℂ, 2 < s.re → L s = E.LSeries s) →
      L 1 = 0 → deriv L 1 = 0 → 1 ≤ Module.finrank ℤ E.toAffine.Point

/-- Every even squarefree natural number is congruent to `2` or `6` modulo `8`. -/
lemma even_squarefree_mod_eight {n : ℕ} (hsq : Squarefree n) (heven : Even n) :
    n % 8 = 2 ∨ n % 8 = 6 := by
  have hnot4 : ¬ (2 * 2 : ℕ) ∣ n := Nat.squarefree_iff_prime_squarefree.mp hsq 2 Nat.prime_two
  obtain ⟨k, hk⟩ := heven
  omega

/-- When `n % 8 = 6`, both ternary quadratic form sets `C n` and `D n` are empty, because
`8 x² + 2 y² + 16 z² ≡ 2 y² (mod 8)` takes only values `0` or `2` mod `8`. -/
lemma C_D_empty_of_mod_eight_eq_six {n : ℕ} (h6 : n % 8 = 6) :
    CongruentNumber.C n = ∅ ∧ CongruentNumber.D n = ∅ := by
  have hsqmod : ∀ y : ℤ, (2 * y ^ 2) % 8 = 0 ∨ (2 * y ^ 2) % 8 = 2 := by
    intro y
    have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
    rcases hy with hy0 | hy1
    · obtain ⟨k, rfl⟩ : ∃ k : ℤ, y = 2 * k := ⟨y / 2, by omega⟩
      left
      have : 2 * (2 * k) ^ 2 = 8 * k ^ 2 := by ring
      omega
    · obtain ⟨k, rfl⟩ : ∃ k : ℤ, y = 2 * k + 1 := ⟨(y - 1) / 2, by omega⟩
      right
      have : 2 * (2 * k + 1) ^ 2 = 8 * (k ^ 2 + k) + 2 := by ring
      omega
  constructor
  · ext ⟨x, y, z⟩
    simp only [CongruentNumber.C, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro heq
    have hm := congrArg (fun t : ℤ ↦ t % 8) heq
    have hn : (n : ℤ) % 8 = 6 := by omega
    have hy := hsqmod y
    have hmod : (8 * x ^ 2 + 2 * y ^ 2 + 64 * z ^ 2) % 8 = (2 * y ^ 2) % 8 := by omega
    omega
  · ext ⟨x, y, z⟩
    simp only [CongruentNumber.D, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro heq
    have hm := congrArg (fun t : ℤ ↦ t % 8) heq
    have hn : (n : ℤ) % 8 = 6 := by omega
    have hy := hsqmod y
    have hmod : (8 * x ^ 2 + 2 * y ^ 2 + 16 * z ^ 2) % 8 = (2 * y ^ 2) % 8 := by omega
    omega

/-- Positive `ℤ`-rank guarantees an element whose double is nonzero. -/
lemma exists_double_ne_zero {G : Type*} [AddCommGroup G] (hr : 1 ≤ Module.finrank ℤ G) :
    ∃ P : G, (2 : ℤ) • P ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank hr
  refine ⟨v 0, fun h ↦ ?_⟩
  have hcoeff : (2 : ℤ) = 0 := hv.smul_left_injective 0 (h.trans (zero_smul ℤ (v 0)).symm)
  norm_num at hcoeff

/-- Any rational point on `E_n : y² = x³ - n² x` with `2 • P ≠ 0` produces a rational right
triangle of area `n`, proving `CongruentNumber.congruentNumber n`. -/
lemma congruentNumber_of_double_ne_zero {n : ℕ}
    (P : (⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩ : WeierstrassCurve ℚ).toAffine.Point)
    (hP : (2 : ℤ) • P ≠ 0) :
    CongruentNumber.congruentNumber n := by
  let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩
  cases P with
  | zero =>
    change (2 : ℤ) • (0 : E.Point) ≠ 0 at hP
    exact (hP (by rw [two_zsmul, add_zero])).elim
  | some x y h =>
    have hy : y ≠ 0 := by
      intro hy0
      apply hP
      rw [two_zsmul]
      apply WeierstrassCurve.Affine.Point.add_of_Y_eq rfl
      simp [WeierstrassCurve.Affine.negY, hy0]
    have hcurve : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x := by
      simpa [E, sub_eq_add_neg] using (E.equation_iff x y).mp h.1
    refine ⟨(x ^ 2 - (n : ℚ) ^ 2) / y, 2 * (n : ℚ) * x / y,
      (x ^ 2 + (n : ℚ) ^ 2) / y, ?_, ?_⟩
    · field_simp [hy]
      ring
    · field_simp [hy]
      rw [hcurve]
      ring

theorem main : H1 → H2 → H3 → OMA.R_CongruentNumber_Tunnell_even_converse_R1.H2 := by
  intro h1 h2 h3 n hn hsq heven hcount
  obtain ⟨L, hLdiff, hLser, hL1⟩ := h1 n hn hsq heven hcount
  have hrank :
      1 ≤ Module.finrank ℤ
        (⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩ : WeierstrassCurve ℚ).toAffine.Point := by
    by_cases hderiv : deriv L 1 = 0
    · exact h3 n hn hsq heven L hLdiff hLser hL1 hderiv
    · exact h2 n hn hsq heven L hLdiff hLser hL1 hderiv
  obtain ⟨P, hP⟩ := exists_double_ne_zero hrank
  exact congruentNumber_of_double_ne_zero P hP

end OMA.R_CongruentNumber_Tunnell_even_converse_R1_H2_R3
