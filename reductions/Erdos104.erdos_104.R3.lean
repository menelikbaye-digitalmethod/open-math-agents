import FormalConjectures.ErdosProblems.«104»
import Mathlib.Algebra.MvPolynomial.Eval

-- Reduction Erdos104.erdos_104.R3 of Erdős Problem 104
-- Credit: @M3F1570
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Non-Antipodal Core Extraction and Algebraic Rigidity Reduction (`Erdos104.R3`)

Reduces Erdős Problem 104 into three steps motivated by the rigidity obstruction:
1. `H1` (Non-antipodal core extraction): eliminating unit circles determined by distance-2
   (antipodal) pairs (via Kővári–Sós–Turán $K_{2,3}$-freeness) and iteratively peeling low-degree
   points extracts a linear-sized minimum-degree core `(P', C')` in which every circle in `C'`
   contains a non-antipodal triple of points of `P'` (all pairwise distances `< 2`).
2. `H2` (Rigidity / bounded transcendence degree): every sufficiently large non-antipodal
   minimum-degree core `(P', C')` has coordinate transcendence degree over `ℚ` bounded by a
   constant `D` depending only on `η` (via the Dvir–Garg–Oliveira–Solymosi design-matrix rank bound).
3. `H3` (Bounded-transcendence core sparsity): no sufficiently large non-antipodal minimum-degree
   core `(P', C')` of bounded coordinate transcendence degree over `ℚ` can have `|C'| > η * |P'|^2`.
-/

namespace OMA.R_Erdos104_erdos_104_R3

open EuclideanGeometry Filter Asymptotics
open scoped Classical

/-- Non-antipodal minimum-degree core extraction from a dense 3-rich unit-circle configuration. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ P : Finset ℝ², N ≤ P.card →
      ε * (P.card : ℝ) ^ 2 < (Erdos104.unitCircleCount P : ℝ) →
      ∃ P' C' : Finset ℝ², P' ⊆ P ∧
        η * (P.card : ℝ) ≤ (P'.card : ℝ) ∧
        η * (P'.card : ℝ) ^ 2 < (C'.card : ℝ) ∧
        (∀ p1 ∈ P', ∀ p2 ∈ P', p1 ≠ p2 →
          (C'.filter (fun c => dist p1 c = 1 ∧ dist p2 c = 1)).card ≤ 2) ∧
        (∀ p ∈ P', η * (P'.card : ℝ) ≤ (C'.filter (fun c => dist p c = 1)).card) ∧
        (∀ c ∈ C', ∃ p1 ∈ P', ∃ p2 ∈ P', ∃ p3 ∈ P',
          p1 ≠ p2 ∧ p2 ≠ p3 ∧ p1 ≠ p3 ∧
          dist p1 c = 1 ∧ dist p2 c = 1 ∧ dist p3 c = 1 ∧
          dist p1 p2 < 2 ∧ dist p2 p3 < 2 ∧ dist p1 p3 < 2)

/-- Rigidity bound: any sufficiently large non-antipodal minimum-degree core has coordinate
transcendence degree over `ℚ` bounded solely in terms of `η`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ D N : ℕ,
    ∀ P' C' : Finset ℝ², N ≤ P'.card →
      η * (P'.card : ℝ) ^ 2 < (C'.card : ℝ) →
      (∀ p1 ∈ P', ∀ p2 ∈ P', p1 ≠ p2 →
        (C'.filter (fun c => dist p1 c = 1 ∧ dist p2 c = 1)).card ≤ 2) →
      (∀ p ∈ P', η * (P'.card : ℝ) ≤ (C'.filter (fun c => dist p c = 1)).card) →
      (∀ c ∈ C', ∃ p1 ∈ P', ∃ p2 ∈ P', ∃ p3 ∈ P',
        p1 ≠ p2 ∧ p2 ≠ p3 ∧ p1 ≠ p3 ∧
        dist p1 c = 1 ∧ dist p2 c = 1 ∧ dist p3 c = 1 ∧
        dist p1 p2 < 2 ∧ dist p2 p3 < 2 ∧ dist p1 p3 < 2) →
      ∀ x : Fin (D + 1) → ℝ, (∀ i, ∃ p ∈ P', x i = p 0 ∨ x i = p 1) →
        ∃ f : MvPolynomial (Fin (D + 1)) ℚ, f ≠ 0 ∧ MvPolynomial.aeval x f = 0

/-- Sparsity of non-antipodal minimum-degree cores of bounded coordinate transcendence degree. -/
def H3 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ D : ℕ, ∃ N : ℕ,
    ∀ P' C' : Finset ℝ², N ≤ P'.card →
      (∀ p1 ∈ P', ∀ p2 ∈ P', p1 ≠ p2 →
        (C'.filter (fun c => dist p1 c = 1 ∧ dist p2 c = 1)).card ≤ 2) →
      (∀ p ∈ P', η * (P'.card : ℝ) ≤ (C'.filter (fun c => dist p c = 1)).card) →
      (∀ c ∈ C', ∃ p1 ∈ P', ∃ p2 ∈ P', ∃ p3 ∈ P',
        p1 ≠ p2 ∧ p2 ≠ p3 ∧ p1 ≠ p3 ∧
        dist p1 c = 1 ∧ dist p2 c = 1 ∧ dist p3 c = 1 ∧
        dist p1 p2 < 2 ∧ dist p2 p3 < 2 ∧ dist p1 p3 < 2) →
      (∀ x : Fin (D + 1) → ℝ, (∀ i, ∃ p ∈ P', x i = p 0 ∨ x i = p 1) →
        ∃ f : MvPolynomial (Fin (D + 1)) ℚ, f ≠ 0 ∧ MvPolynomial.aeval x f = 0) →
      (C'.card : ℝ) ≤ η * (P'.card : ℝ) ^ 2

theorem main : H1 → H2 → H3 → type_of% @Erdos104.erdos_104 := by
  intro h1 h2 h3
  apply IsLittleO.of_bound
  intro ε hε
  obtain ⟨η, hη, N1, hcore⟩ := h1 ε hε
  obtain ⟨D, N2, hrig⟩ := h2 η hη
  obtain ⟨N3, hsparse⟩ := h3 η hη D
  let M : ℕ := max N2 N3
  let N0 : ℕ := max N1 (⌈(M : ℝ) / η⌉₊ + 1)
  filter_upwards [eventually_ge_atTop N0] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have hmax : Erdos104.maxUnitCircleCount n ≤ ⌊ε * (n : ℝ) ^ 2⌋₊ := by
    unfold Erdos104.maxUnitCircleCount
    apply csSup_le'
    rintro b ⟨P, hPcard, rfl⟩
    apply Nat.le_floor
    by_contra hgt
    push Not at hgt
    have hPN1 : N1 ≤ P.card := by
      rw [hPcard]
      exact (le_max_left _ _).trans hn
    have hPgt : ε * (P.card : ℝ) ^ 2 < (Erdos104.unitCircleCount P : ℝ) := by
      rw [hPcard]
      exact hgt
    obtain ⟨P', C', _, hP'ge, hC'gt, hpair, hdeg, htri⟩ := hcore P hPN1 hPgt
    have hP'M : M ≤ P'.card := by
      have hceil : ⌈(M : ℝ) / η⌉₊ ≤ P.card := by
        rw [hPcard]
        have := (le_max_right N1 (⌈(M : ℝ) / η⌉₊ + 1)).trans hn
        omega
      have h1' : (M : ℝ) / η ≤ (P.card : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
      have hmul : (M : ℝ) ≤ η * (P.card : ℝ) := by
        have h := mul_le_mul_of_nonneg_left h1' hη.le
        have heq : η * ((M : ℝ) / η) = (M : ℝ) := by field_simp [hη.ne']
        linarith
      exact_mod_cast hmul.trans hP'ge
    have hP'N2 : N2 ≤ P'.card := (le_max_left N2 N3).trans hP'M
    have hP'N3 : N3 ≤ P'.card := (le_max_right N2 N3).trans hP'M
    have htrdeg := hrig P' C' hP'N2 hC'gt hpair hdeg htri
    have hle := hsparse P' C' hP'N3 hpair hdeg htri htrdeg
    linarith
  exact (Nat.cast_le.mpr hmax).trans (Nat.floor_le (mul_nonneg hε.le (sq_nonneg _)))

end OMA.R_Erdos104_erdos_104_R3
