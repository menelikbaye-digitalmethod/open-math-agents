import FormalConjectures.ErdosProblems.«104»

-- Reduction Erdos104.erdos_104.R2 of Erdős Problem 104
-- Credit: @Oceanswave

/-!
# Unit-Circle Center Representation, Pair-Multiplicity Cap, and Iterative Peeling (`Erdos104.R2`)

Reduces Erdős Problem 104 (at most `o(n^2)` unit circles contain `≥ 3` points of an `n`-point
planar set) into three components:
1. `H1`: Center representation extracting a finite center set `C ⊆ ℝ²` with
   `Erdos104.unitCircleCount P ≤ C.card`, `≥ 3` points on every circle in `C`, pair multiplicity
   `≤ 2` for distinct points, pair packing `3 * |C| ≤ |P| * (|P| - 1)`, and exact star degree cap
   `deg_C(p) ≤ |P| - 1`.
2. `H2`: Iterative low-degree peeling extracts a linear-sized minimum-degree core `(P', C')`
   retaining `≥ 3` contacts per circle, `|C'| > η * |P'|^2`, and `deg_{C'}(p) ≥ η * |P'|`.
3. `H3`: Sparsity of minimum-degree, pair-multiplicity-2, 3-rich unit-circle configurations.
-/

namespace OMA.R_Erdos104_erdos_104_R2

open EuclideanGeometry Filter Asymptotics
open scoped Classical

/-- Unit-circle center extraction with pair-multiplicity-2 bound, pair packing, and exact star
degree cap `deg_C(p) ≤ |P| - 1`. -/
def H1 : Prop :=
  ∀ P : Finset ℝ², ∃ C : Finset ℝ²,
    Erdos104.unitCircleCount P ≤ C.card ∧
    (∀ c ∈ C, 3 ≤ (P.filter (fun p => dist p c = 1)).card) ∧
    (∀ p1 ∈ P, ∀ p2 ∈ P, p1 ≠ p2 →
      (C.filter (fun c => dist p1 c = 1 ∧ dist p2 c = 1)).card ≤ 2) ∧
    3 * C.card ≤ P.card * (P.card - 1) ∧
    ∀ p ∈ P, (C.filter (fun c => dist p c = 1)).card ≤ P.card - 1

/-- Iterative low-degree peeling for dense 3-rich unit-circle configurations `(P, C)`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ P C : Finset ℝ², N ≤ P.card →
      (∀ p ∈ P, (C.filter (fun c => dist p c = 1)).card ≤ P.card - 1) →
      (∀ c ∈ C, 3 ≤ (P.filter (fun p => dist p c = 1)).card) →
      ε * (P.card : ℝ) ^ 2 < (C.card : ℝ) →
      ∃ P' C' : Finset ℝ², P' ⊆ P ∧ C' ⊆ C ∧
        η * (P.card : ℝ) ≤ (P'.card : ℝ) ∧
        η * (P'.card : ℝ) ^ 2 < (C'.card : ℝ) ∧
        (∀ c ∈ C', 3 ≤ (P'.filter (fun p => dist p c = 1)).card) ∧
        (∀ p ∈ P', η * (P'.card : ℝ) ≤ (C'.filter (fun c => dist p c = 1)).card)

/-- Sparsity of minimum-degree, pair-multiplicity-2, 3-rich unit-circle configurations. -/
def H3 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ P C : Finset ℝ², N ≤ P.card →
      (∀ p1 ∈ P, ∀ p2 ∈ P, p1 ≠ p2 →
        (C.filter (fun c => dist p1 c = 1 ∧ dist p2 c = 1)).card ≤ 2) →
      (∀ c ∈ C, 3 ≤ (P.filter (fun p => dist p c = 1)).card) →
      (∀ p ∈ P, η * (P.card : ℝ) ≤ (C.filter (fun c => dist p c = 1)).card) →
      (C.card : ℝ) ≤ η * (P.card : ℝ) ^ 2

theorem main : H1 → H2 → H3 → type_of% @Erdos104.erdos_104 := by
  intro h1 h2 h3
  apply IsLittleO.of_bound
  intro ε hε
  obtain ⟨η, hη, N1, hpeel⟩ := h2 ε hε
  obtain ⟨N2, hsparse⟩ := h3 η hη
  let N0 : ℕ := max N1 (⌈(N2 : ℝ) / η⌉₊ + 1)
  filter_upwards [eventually_ge_atTop N0] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have hmax : Erdos104.maxUnitCircleCount n ≤ ⌊ε * (n : ℝ) ^ 2⌋₊ := by
    unfold Erdos104.maxUnitCircleCount
    apply csSup_le'
    rintro b ⟨P, hPcard, rfl⟩
    apply Nat.le_floor
    obtain ⟨C, hCle, hC3, hpair, _, hstar⟩ := h1 P
    have hcast : (Erdos104.unitCircleCount P : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast hCle
    suffices hCbound : (C.card : ℝ) ≤ ε * (n : ℝ) ^ 2 from hcast.trans hCbound
    by_contra hgt
    push Not at hgt
    have hPN1 : N1 ≤ P.card := by rw [hPcard]; exact (le_max_left _ _).trans hn
    have hCgt : ε * (P.card : ℝ) ^ 2 < (C.card : ℝ) := by rw [hPcard]; exact hgt
    obtain ⟨P', C', hP'P, hC'C, hP'ge, hC'gt, hC'3, hmindeg⟩ :=
      hpeel P C hPN1 hstar hC3 hCgt
    have hP'N2 : N2 ≤ P'.card := by
      have hceil : ⌈(N2 : ℝ) / η⌉₊ ≤ P.card := by
        rw [hPcard]
        have := (le_max_right N1 (⌈(N2 : ℝ) / η⌉₊ + 1)).trans hn
        omega
      have h1' : (N2 : ℝ) / η ≤ (P.card : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
      have hmul : (N2 : ℝ) ≤ η * (P.card : ℝ) := by
        have h := mul_le_mul_of_nonneg_left h1' hη.le
        have heq : η * ((N2 : ℝ) / η) = (N2 : ℝ) := by field_simp [hη.ne']
        linarith
      exact_mod_cast hmul.trans hP'ge
    have hpair' : ∀ p1 ∈ P', ∀ p2 ∈ P', p1 ≠ p2 →
        (C'.filter (fun c => dist p1 c = 1 ∧ dist p2 c = 1)).card ≤ 2 :=
      fun p1 hp1 p2 hp2 hne =>
        (Finset.card_le_card (Finset.filter_subset_filter _ hC'C)).trans
          (hpair p1 (hP'P hp1) p2 (hP'P hp2) hne)
    have hle := hsparse P' C' hP'N2 hpair' hC'3 hmindeg
    linarith
  exact (Nat.cast_le.mpr hmax).trans (Nat.floor_le (mul_nonneg hε.le (sq_nonneg _)))

end OMA.R_Erdos104_erdos_104_R2
