import OMAReductions.R_Erdos101_erdos_101_R8

-- Reduction Erdos101.erdos_101.R8.H2.R3 of step Erdos101.erdos_101.R8.H2
-- Credit: @Oceanswave

/-!
# Circle-Inversion Polar Duality and Iterative Peeling Reduction (`R8.H2.R3`)

Reduces `OMA.R_Erdos101_erdos_101_R8.H2` (subquadratic bound for four-point circles through
the origin) via unit-circle inversion and iterative low-degree peeling:
1. `H1`: Circle inversion `q ↦ (q 0 ^ 2 + q 1 ^ 2)⁻¹ • q` converts any origin-circle configuration
   `(Sstar, U)` with `0 ∉ Sstar` into an equicardinal unit dot-product polar configuration `(P, U)`
   where `q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1` becomes `p 0 * u 0 + p 1 * u 1 = 1`.
2. `H2`: Iterative low-degree peeling extracts from any dense four-regular unit dot-product
   configuration `(P, U)` (`ε * |P|^2 < |U|`) a linear-sized minimum-degree core `(P', U')`
   retaining exact 4-regularity on `U'`, quadratic `|U'| > η * |P'|^2`, and linear minimum degree
   `deg_{U'}(p) ≥ η * |P'|` on `P'`.
3. `H3`: Sparsity of five-free, minimum-degree four-regular unit dot-product configurations.
-/

namespace OMA.R_Erdos101_erdos_101_R8_H2_R3

open EuclideanGeometry
open scoped Classical

/-- Unit-circle inversion maps five-free origin-circle configurations `(Sstar, U)` with `0 ∉ Sstar`
bijectively to equicardinal five-free unit dot-product (`⟨p, u⟩ = 1`) configurations `(P, U)`. -/
def H1 : Prop :=
  ∀ Sstar U : Finset ℝ², (0 : ℝ²) ∉ Sstar →
    (∀ u : ℝ², u ≠ 0 →
      (Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card ≤ 4) →
    (∀ u ∈ U, u ≠ 0 ∧
      (Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 4) →
    ∃ P : Finset ℝ², P.card = Sstar.card ∧
      (∀ u : ℝ², (P.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card ≤ 4) ∧
      (∀ u ∈ U, (P.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card = 4)

/-- Iterative low-degree peeling for dense four-regular unit dot-product configurations `(P, U)`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ P U : Finset ℝ², N ≤ P.card →
      (∀ u ∈ U, (P.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card = 4) →
      ε * (P.card : ℝ) ^ 2 < (U.card : ℝ) →
      ∃ P' U' : Finset ℝ², P' ⊆ P ∧ U' ⊆ U ∧
        η * (P.card : ℝ) ≤ (P'.card : ℝ) ∧
        η * (P'.card : ℝ) ^ 2 < (U'.card : ℝ) ∧
        (∀ u ∈ U', (P'.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card = 4) ∧
        (∀ p ∈ P', η * (P'.card : ℝ) ≤
          (U'.filter (fun u => p 0 * u 0 + p 1 * u 1 = 1)).card)

/-- Sparsity of five-free, minimum-degree four-regular unit dot-product configurations `(P, U)`. -/
def H3 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ P U : Finset ℝ², N ≤ P.card →
      (∀ u : ℝ², (P.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card ≤ 4) →
      (∀ u ∈ U, (P.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card = 4) →
      (∀ p ∈ P, η * (P.card : ℝ) ≤
        (U.filter (fun u => p 0 * u 0 + p 1 * u 1 = 1)).card) →
      (U.card : ℝ) ≤ η * (P.card : ℝ) ^ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R8.H2 := by
  intro h1 h2 h3 ε hε
  obtain ⟨η, hη, N1, hpeel⟩ := h2 ε hε
  obtain ⟨N2, hsparse⟩ := h3 η hη
  refine ⟨max N1 (⌈(N2 : ℝ) / η⌉₊ + 1), fun Sstar U hN h0 hle4 hU4 => ?_⟩
  by_contra hgt
  push Not at hgt
  obtain ⟨P, hPcard, hPle4, hPU4⟩ := h1 Sstar U h0 hle4 hU4
  have hPN1 : N1 ≤ P.card := by rw [hPcard]; exact (le_max_left _ _).trans hN
  have hUgt : ε * (P.card : ℝ) ^ 2 < (U.card : ℝ) := by rw [hPcard]; exact hgt
  obtain ⟨P', U', hP'P, _, hP'ge, hU'gt, hU'4, hmindeg⟩ := hpeel P U hPN1 hPU4 hUgt
  have hP'le4 : ∀ u : ℝ², (P'.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card ≤ 4 :=
    fun u => (Finset.card_le_card (Finset.filter_subset_filter _ hP'P)).trans (hPle4 u)
  have hP'N2 : N2 ≤ P'.card := by
    have h1' : (N2 : ℝ) / η ≤ (P.card : ℝ) := by
      have hceil : ⌈(N2 : ℝ) / η⌉₊ ≤ P.card := by
        rw [hPcard]
        have := (le_max_right N1 (⌈(N2 : ℝ) / η⌉₊ + 1)).trans hN
        omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have hmul : (N2 : ℝ) ≤ η * (P.card : ℝ) := by
      have h := mul_le_mul_of_nonneg_left h1' hη.le
      have heq : η * ((N2 : ℝ) / η) = (N2 : ℝ) := by field_simp [hη.ne']
      linarith
    exact_mod_cast hmul.trans hP'ge
  have hle := hsparse P' U' hP'N2 hP'le4 hU'4 hmindeg
  linarith

end OMA.R_Erdos101_erdos_101_R8_H2_R3
