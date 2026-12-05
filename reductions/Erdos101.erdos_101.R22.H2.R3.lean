import OMAReductions.R_Erdos101_erdos_101_R22

namespace OMA.R_Erdos101_erdos_101_R22_H2_R3

open EuclideanGeometry

-- Repeatedly remove a point incident to fewer than half the initial
-- average number of lines per point (counting each line once).
-- Each surviving four-point line still has all four of its original points.
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (ε : ℝ), 0 < ε → 0 < S.card →
    NonCollinearFor 5 (S : Set ℝ²) →
    ε * (S.card : ℝ) ^ 2 ≤ ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) →
    ∃ T : Finset ℝ², T ⊆ S ∧ ε * S.card ≤ (T.card : ℝ) ∧
      ∀ p ∈ T, ε / 2 * S.card ≤
        (({L ∈ linesWithPointsFor 4 (T : Set ℝ²) | p ∈ L}).ncard : ℝ)

-- A large five-free configuration has a point incident to few four-point lines.
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ T : Finset ℝ², K ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) →
    ∃ p ∈ T, (({L ∈ linesWithPointsFor 4 (T : Set ℝ²) | p ∈ L}).ncard : ℝ) <
      δ * T.card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R22.H2 := by
  intro extract sparse ε hε _
  obtain ⟨K, hK⟩ := sparse (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((K : ℝ) / ε)
  refine ⟨N + 1, ?_⟩
  intro S hS hfive _ _
  by_contra! hdense
  obtain ⟨T, hTS, hsize, hdeg⟩ := extract S ε hε (by omega) hfive hdense
  have hNS : (N : ℝ) ≤ S.card := by exact_mod_cast (by omega : N ≤ S.card)
  have hKT : (K : ℝ) ≤ T.card := calc
    (K : ℝ) ≤ N * ε := ((div_lt_iff₀ hε).mp hN).le
    _ ≤ S.card * ε := mul_le_mul_of_nonneg_right hNS hε.le
    _ ≤ T.card := by rwa [mul_comm]
  have hfT : NonCollinearFor 5 (T : Set ℝ²) := fun A hA =>
    hfive A (hA.trans (Finset.coe_subset.mpr hTS))
  obtain ⟨p, hp, hlow⟩ := hK T (by exact_mod_cast hKT) hfT
  have hcard : (T.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card hTS
  exact (not_lt_of_ge (hdeg p hp)) (hlow.trans_le (mul_le_mul_of_nonneg_left hcard (by positivity)))

end OMA.R_Erdos101_erdos_101_R22_H2_R3
