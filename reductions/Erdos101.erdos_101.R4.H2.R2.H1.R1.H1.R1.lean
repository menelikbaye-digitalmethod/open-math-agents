import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H1_R1

namespace OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R1_H1_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- A positive fraction of square interpolation samples from the first color
have singular evaluation on the monomials of degree at most d. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ a : ℝ, 0 < a ∧ ∃ N : ℕ,
    ∀ V V0 V1 V2 V3 W : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
      V0 ⊆ V → V1 ⊆ V → V2 ⊆ V → V3 ⊆ V → W ⊆ V1 →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V0 V3 →
      Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
      (0 : ℝ²) ∈ V0 → EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ V0 →
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ V0 →
      η * (V.card : ℝ) ≤ V0.card → η * (V.card : ℝ) ≤ V1.card →
      η * (V.card : ℝ) ≤ V2.card → η * (V.card : ℝ) ≤ V3.card →
      (η ^ 4 / 2) * (V.card : ℝ) ≤ W.card →
      ∀ A : Finset (AffineSubspace ℝ ℝ²), η * (V.card : ℝ) ^ 2 ≤ A.card →
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          (V0.filter (fun p => p ∈ L)).card = 1 ∧
          (V1.filter (fun p => p ∈ L)).card = 1 ∧
          (V2.filter (fun p => p ∈ L)).card = 1 ∧
          (V3.filter (fun p => p ∈ L)).card = 1) →
        (∀ p ∈ V0 ∪ V1 ∪ V2 ∪ V3, η * (V.card : ℝ) ≤ (A.filter (fun L => p ∈ L)).card) →
        (∀ p ∈ W, p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 1 ∧
          line[ℝ, (0 : ℝ²), p] ∈ A ∧
          line[ℝ, EuclideanSpace.single (0 : Fin 2) (1 : ℝ), p] ∈ A ∧
          line[ℝ, EuclideanSpace.single (1 : Fin 2) (1 : ℝ), p] ∈ A) →
        a * (V1.card : ℝ) ^ ((d + 1) * (d + 2) / 2) ≤ (Finset.univ.filter (fun t : Fin ((d + 1) * (d + 2) / 2) → ↥V1 =>
          ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
            ∀ j, eval (fun i => (t j).val i) F = 0)).card

/-- Expose the sampled points in order. At the first failure to increase
evaluation rank, the next point lies on a nonzero polynomial annihilating
the previous rows. Counting these failures gives concentration on a curve. -/
def H2 : Prop :=
  ∀ (d : ℕ) (a : ℝ), 0 < a → ∃ b : ℝ, 0 < b ∧ ∀ S : Finset ℝ²,
    a * (S.card : ℝ) ^ ((d + 1) * (d + 2) / 2) ≤ (Finset.univ.filter (fun t : Fin ((d + 1) * (d + 2) / 2) → ↥S =>
          ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
            ∀ j, eval (fun i => (t j).val i) F = 0)).card →
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      b * (S.card : ℝ) ≤ (S.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R1.H1 := by
  intro hs hc η hη
  obtain ⟨d, a, ha, N, h⟩ := hs η hη
  obtain ⟨b, hb, count⟩ := hc d a ha
  refine ⟨d, b * η, mul_pos hb hη, N, ?_⟩
  intro V V0 V1 V2 V3 W hn hnc h0 h1 h2 h3 hw h01 h02 h03 h12 h13 h23
    he0 he1 he2 hs0 hs1 hs2 hs3 hsw A hA hl hd hf
  obtain ⟨F, hF, hdeg, hm⟩ := count V1 (h V V0 V1 V2 V3 W hn hnc h0 h1 h2 h3 hw
    h01 h02 h03 h12 h13 h23 he0 he1 he2 hs0 hs1 hs2 hs3 hsw A hA hl hd hf)
  refine ⟨F, hF, hdeg, ?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hs1 hb.le).trans hm

end OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R1_H1_R1
