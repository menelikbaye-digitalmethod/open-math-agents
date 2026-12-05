import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H1_R3

/-!
# Scratch proofs for Erdos101.R1.H1.R1.H2.R1.H1.{R2, R3} H1 and H2
-/

namespace ScratchR1H1R1H2R1H1

open EuclideanGeometry MvPolynomial
open scoped Classical

theorem r3_h1 :
    ∀ τ : ℝ, 0 < τ →
      ∀ S T : Finset ℝ², T ⊆ S →
      ∀ F : MvPolynomial (Fin 2) ℝ,
        τ * S.card ≤ T.card →
        (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ * S.card ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            2 ≤ (S.filter (fun x => x ∈ L ∧ eval (fun i => x i) F = 0)).card) →
        ∃ I : Finset (ℝ² × AffineSubspace ℝ ℝ²),
          τ ^ 2 * (S.card : ℝ) ^ 2 ≤ I.card ∧
          ∀ e ∈ I, e.1 ∈ T ∧ e.1 ∈ e.2 ∧ e.2 ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            2 ≤ (S.filter (fun x => x ∈ e.2 ∧ eval (fun i => x i) F = 0)).card := by
  intro τ hτ S T _ F hT hrich
  let fib : ℝ² → Finset (ℝ² × AffineSubspace ℝ ℝ²) := fun p =>
    if hp : p ∈ T then (Classical.choose (hrich p hp)).image (fun L => (p, L)) else ∅
  let I := T.biUnion fib
  have hdisj : (T : Set ℝ²).PairwiseDisjoint fib := by
    intro p1 hp1 p2 hp2 hne
    change Disjoint (fib p1) (fib p2)
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [fib, dif_pos (Finset.mem_coe.mp hp1), dif_pos (Finset.mem_coe.mp hp2), Finset.mem_image] at he1 he2
    obtain ⟨_, _, rfl⟩ := he1
    obtain ⟨_, _, hEq⟩ := he2
    exact hne (Prod.mk.inj hEq).1.symm
  have hcard : I.card = ∑ p ∈ T, (fib p).card := Finset.card_biUnion hdisj
  have hsum : τ ^ 2 * (S.card : ℝ) ^ 2 ≤ (I.card : ℝ) := by
    have h1 : ∑ p ∈ T, τ * (S.card : ℝ) ≤ ∑ p ∈ T, ((fib p).card : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      simp only [fib, dif_pos hp]
      rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
      exact (Classical.choose_spec (hrich p hp)).1
    have h2 : ∑ p ∈ T, τ * (S.card : ℝ) = (T.card : ℝ) * (τ * (S.card : ℝ)) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have h3 : (I.card : ℝ) = ∑ p ∈ T, ((fib p).card : ℝ) := by exact_mod_cast hcard
    have hS0 : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
    have hmul : (τ * (S.card : ℝ)) * (τ * (S.card : ℝ)) ≤ (T.card : ℝ) * (τ * (S.card : ℝ)) :=
      mul_le_mul_of_nonneg_right hT (mul_nonneg hτ.le hS0)
    linarith [show (τ * (S.card : ℝ)) * (τ * (S.card : ℝ)) = τ ^ 2 * (S.card : ℝ) ^ 2 by ring]
  refine ⟨I, hsum, ?_⟩
  intro e he
  obtain ⟨p, hp, hefib⟩ := Finset.mem_biUnion.mp he
  simp only [fib, dif_pos hp, Finset.mem_image] at hefib
  obtain ⟨L, hLA, rfl⟩ := hefib
  have hspec := (Classical.choose_spec (hrich p hp)).2 L hLA
  exact ⟨hp, hspec.1, hspec.2.1, hspec.2.2⟩

end ScratchR1H1R1H2R1H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H1_R3.H1 := ScratchR1H1R1H2R1H1.r3_h1
