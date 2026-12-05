import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R4

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R4_H1_R3

open EuclideanGeometry MvPolynomial
open scoped Classical

-- A uniform independent coloring is injective on a fixed edge with
-- probability 24 / 256. Averaging works even for overlapping edges.
def H1 : Prop :=
  ∀ {α β : Type} (A : Finset α) (E : α → Finset β),
    (∀ a ∈ A, (E a).card = 4) →
    ∃ c : β → Fin 4, ∃ B ⊆ A, 3 * A.card ≤ 32 * B.card ∧
      ∀ a ∈ B, ∀ i : Fin 4, ∃ p ∈ E a, c p = i

-- In a four-partite configuration it suffices to capture incidences
-- in a single color class. The class may depend on the configuration.
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ d : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ (B : Finset (AffineSubspace ℝ ℝ²)) (c : ℝ² → Fin 4),
      δ * (S.card : ℝ)^2 ≤ B.card →
      (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (∀ L ∈ B, ∀ i : Fin 4, ∃ p ∈ S, p ∈ L ∧ c p = i) →
      ∃ (G : MvPolynomial (Fin 2) ℝ) (i : Fin 4), G ≠ 0 ∧ G.totalDegree ≤ d ∧
        η * (S.card : ℝ)^2 ≤ (B.filter (fun L =>
          ∃ p ∈ S, p ∈ L ∧ c p = i ∧ eval (fun j => p j) G = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R4.H1 := by
  classical
  intro hcolor hcurve δ hδ
  obtain ⟨d, η, hη, N, hN⟩ := hcurve (3 * δ / 32) (by positivity)
  refine ⟨d, η, hη, N, ?_⟩
  intro S hn hcap A hA hr
  obtain ⟨c, B, hBA, hsize, hcolors⟩ := hcolor A
    (fun L => S.filter (fun p => p ∈ L))
    (fun L hL => OMA.R_Erdos101_erdos_101_R1.four_points (hr L hL))
  have hcount : 3 * (A.card : ℝ) ≤ 32 * (B.card : ℝ) := by exact_mod_cast hsize
  obtain ⟨G, i, hG, hd, hh⟩ := hN S hn hcap B c (by nlinarith)
    (fun L hL => hr L (hBA hL)) (by
      intro L hL i
      obtain ⟨p, hp, hi⟩ := hcolors L hL i
      exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2, hi⟩)
  refine ⟨G, hG, hd, hh.trans ?_⟩
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro L hL
  obtain ⟨hLB, p, hp, hpL, _, hz⟩ := Finset.mem_filter.mp hL
  exact Finset.mem_filter.mpr ⟨hBA hLB, p, hp, hpL, hz⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R4_H1_R3
