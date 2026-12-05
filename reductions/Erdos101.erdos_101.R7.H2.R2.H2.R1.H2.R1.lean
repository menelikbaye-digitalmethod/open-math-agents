import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2_H2_R1

namespace OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R1_H2_R1

open EuclideanGeometry OMA.R_Erdos101_erdos_101_R7
open scoped Classical Finset

/-- Partition the ordered domain into consecutive blocks of nearly equal size.
A line meeting one block twice is charged to an internal pair. Each pair
determines just one line and each line contributes at most twelve ordered
pairs. Among the remaining lines pigeonhole four occupied blocks. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∃ M : ℕ,
    ∀ (U W : Finset ℝ²) (X : Finset ℝ) (f : ℝ → ℝ),
      M ≤ W.card → W ⊆ U → NonCollinearFor 5 (U : Set ℝ²) →
      (∀ x ∈ X, !₂[x, f x] ∈ W) →
      ε * (W.card : ℝ) ^ 2 ≤ (((X ×ˢ X).filter (fun ab => ab.1 ≠ ab.2 ∧
          4 ≤ (X.filter (fun t => (ab.2 - ab.1) * (f t - f ab.1) =
            (f ab.2 - f ab.1) * (t - ab.1))).card)).card : ℝ) →
      ∃ a b c : ℝ, a < b ∧ b < c ∧ η * (W.card : ℝ) ^ 2 ≤
        (((X ×ˢ X).filter (fun ab => ab.1 < a ∧ c ≤ ab.2 ∧
        ∃ y ∈ X, a ≤ y ∧ y < b ∧ ∃ z ∈ X, b ≤ z ∧ z < c ∧
          ∀ t ∈ ({y, z} : Finset ℝ), (ab.2 - ab.1) * (f t - f ab.1) =
            (f ab.2 - f ab.1) * (t - ab.1))).card : ℝ)

/-- Bound incidences between outer pairs and the two intervening strips
when the secant has a graph point in each strip. -/
def H2 : Prop :=
  ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∃ N : ℕ,
    ∀ U W : Finset ℝ², N ≤ U.card → W ⊆ U → NonCollinearFor 5 (U : Set ℝ²) →
      δ * (U.card : ℝ) ≤ W.card →
      ∀ lam : ℝ, lam ≠ 0 → lam ≠ -1 →
      (∀ j : Fin 4,
        let π : Fin 4 → ℝ² → ℝ := ![fun p => p 0, fun p => p 1,
          fun p => p 0 + p 1, fun p => p 1 - lam * p 0]
        ∃ C : Finset ℝ, δ * (U.card : ℝ) ≤ C.card ∧
          ∀ c ∈ C, 3 ≤ (U.filter (fun p => π j p = c)).card) →
      (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), δ * (W.card : ℝ) ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (W : Set ℝ²)) →
      ∀ (X : Finset ℝ) (f : ℝ → ℝ), (∀ x ∈ X, !₂[x, f x] ∈ W) →
        Set.InjOn f X → Set.InjOn (fun x => x + f x) X →
        Set.InjOn (fun x => f x - lam * x) X →
        ∀ a b c : ℝ, a < b → b < c →
        (((X ×ˢ X).filter (fun ab => ab.1 < a ∧ c ≤ ab.2 ∧
        ∃ y ∈ X, a ≤ y ∧ y < b ∧ ∃ z ∈ X, b ≤ z ∧ z < c ∧
          ∀ t ∈ ({y, z} : Finset ℝ), (ab.2 - ab.1) * (f t - f ab.1) =
            (f ab.2 - f ab.1) * (t - ab.1))).card : ℝ) < ε * (W.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R1.H2 := by
  intro hlocal hstrip δ ε hδ hε
  obtain ⟨η, hη, M, hM⟩ := hlocal ε hε
  obtain ⟨N, hN⟩ := hstrip δ η hδ hη
  obtain ⟨K, hK⟩ := exists_nat_gt ((M : ℝ) / δ)
  refine ⟨max K N, ?_⟩
  intro U W hU hWU hnc hsize lam hl0 hl1 hproj hdeg X f hg hi hs hd
  have hKU : K ≤ U.card := (le_max_left _ _).trans hU
  have hMW : M ≤ W.card := by
    have h := (div_lt_iff₀ hδ).mp hK
    have hk : (K : ℝ) ≤ U.card := by exact_mod_cast hKU
    exact_mod_cast (show (M : ℝ) ≤ W.card by nlinarith [mul_le_mul_of_nonneg_left hk hδ.le])
  by_contra! hbad
  obtain ⟨a, b, c, hab, hbc, hmany⟩ := hM U W X f hMW hWU hnc hg hbad
  exact (not_lt_of_ge hmany) (hN U W ((le_max_right _ _).trans hU) hWU hnc hsize
    lam hl0 hl1 hproj hdeg X f hg hi hs hd a b c hab hbc)

end OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R1_H2_R1
