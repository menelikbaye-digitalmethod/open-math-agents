import OMAReductions.R_Erdos101_erdos_101_R1_H1_R8_H2_R1

-- Reduction Erdos101.erdos_101.R1.H1.R8.H2.R1.H2.R2 of step Erdos101.erdos_101.R1.H1.R8.H2.R1.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R1_H2_R2

open EuclideanGeometry MvPolynomial
open scoped Classical Finset

def H1 : Prop :=
  ∀ (β : ℝ) (n : ℕ) (A : Fin 4 → Finset ℝ²), 0 < β → 0 < n →
      (Finset.univ.biUnion A).card ≤ n →
      NonCollinearFor 5 ((Finset.univ.biUnion A : Finset ℝ²) : Set ℝ²) →
      (∀ i j, i < j → ∀ p ∈ A i, ∀ q ∈ A j, p 0 < q 0) →
      β * (n : ℝ)^2 ≤ (((A 0 ×ˢ A 3).filter fun e =>
        (∃ p ∈ A 1, p ∈ line[ℝ, e.1, e.2]) ∧
        (∃ q ∈ A 2, q ∈ line[ℝ, e.1, e.2])).card : ℝ) →
      ∃ B : Fin 4 → Finset ℝ², (∀ i, B i ⊆ A i) ∧
        (B 0).Nonempty ∧ (∀ i, ∀ p ∈ B i, (β / 8) * n ≤
        ((((B 0 ×ˢ B 3).filter fun e =>
          (∃ u ∈ B 1, u ∈ line[ℝ, e.1, e.2]) ∧
          (∃ v ∈ B 2, v ∈ line[ℝ, e.1, e.2]) ∧
          p ∈ line[ℝ, e.1, e.2])).card : ℝ))

def H2 : Prop :=
  ∀ β : ℝ, 0 < β → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (n : ℕ) (A : Fin 4 → Finset ℝ²) (k : Fin 4), N ≤ n →
      (Finset.univ.biUnion A).card ≤ n →
      NonCollinearFor 5 ((Finset.univ.biUnion A : Finset ℝ²) : Set ℝ²) →
      (∀ i j, i < j → ∀ p ∈ A i, ∀ q ∈ A j, p 0 < q 0) →
      (A 0).Nonempty →
      (∀ i, ∀ p ∈ A i, β * n ≤
        ((((A 0 ×ˢ A 3).filter fun e =>
          (∃ u ∈ A 1, u ∈ line[ℝ, e.1, e.2]) ∧
          (∃ v ∈ A 2, v ∈ line[ℝ, e.1, e.2]) ∧
          p ∈ line[ℝ, e.1, e.2])).card : ℝ)) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * n ≤ ((A k).filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R1.H2 := by
  intro prune capture β hβ
  obtain ⟨d, c, hc, N, curve⟩ := capture (β / 8) (by positivity)
  refine ⟨d, c, hc, max 1 N, ?_⟩
  intro n A k hn hsize hfive horder hdense
  obtain ⟨B, hsub, hne, hdeg⟩ := prune β n A hβ
    ((le_max_left 1 N).trans hn) hsize hfive horder hdense
  have hu : Finset.univ.biUnion B ⊆ Finset.univ.biUnion A :=
    Finset.biUnion_mono fun i _ => hsub i
  obtain ⟨F, hF, hd, hcount⟩ := curve n B k ((le_max_right 1 N).trans hn)
    ((Finset.card_le_card hu).trans hsize)
    (NonCollinearFor.subset (Finset.coe_subset.mpr hu) hfive)
    (fun i j hij p hp q hq => horder i j hij p (hsub i hp) q (hsub j hq)) hne hdeg
  refine ⟨F, hF, hd, hcount.trans ?_⟩
  exact_mod_cast Finset.card_le_card
    (Finset.filter_subset_filter (fun p : ℝ² => eval (fun i => p i) F = 0) (hsub k))

end OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R1_H2_R2
