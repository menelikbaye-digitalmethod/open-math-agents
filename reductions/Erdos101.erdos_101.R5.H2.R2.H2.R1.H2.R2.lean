import OMAReductions.R_Erdos101_erdos_101_R5_H2_R2_H2_R1

namespace OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R1_H2_R2

open EuclideanGeometry MvPolynomial

/-- Triple-line rigidity gives a common irreducible cubic containing arbitrarily
many points of each marked component. -/
def H1 : Prop :=
  ∀ (d : ℕ) (δ : ℝ), 0 < δ → ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card →
    ∀ F G H : MvPolynomial (Fin 2) ℝ,
    (∀ P ∈ [F, G, H], Irreducible P ∧ 2 ≤ P.totalDegree ∧ P.totalDegree ≤ d) →
    ∀ B : Finset (AffineSubspace ℝ ℝ²), δ * (S.card : ℝ)^2 ≤ B.card →
    (∀ L ∈ B, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S,
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ line[ℝ, x, y] = L ∧ z ∈ L ∧
      eval (fun k => x k) F = 0 ∧ eval (fun k => y k) G = 0 ∧ eval (fun k => z k) H = 0) →
    ∃ C : MvPolynomial (Fin 2) ℝ, Irreducible C ∧ C.totalDegree ≤ 3 ∧
      ∀ P ∈ [F, G, H], Set.Infinite {x : ℝ² |
        eval (fun i => x i) P = 0 ∧ eval (fun i => x i) C = 0}

/-- Qualitative plane Bézout for one irreducible equation. -/
def H2 : Prop :=
  ∀ P Q : MvPolynomial (Fin 2) ℝ, Irreducible P →
    Set.Infinite {x : ℝ² | eval (fun i => x i) P = 0 ∧ eval (fun i => x i) Q = 0} →
    P ∣ Q

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R1.H2 := by
  intro rigidity bezout d δ hδ
  obtain ⟨N, hN⟩ := rigidity d δ hδ
  refine ⟨N, ?_⟩
  intro S hS F G H hP B hB hlines
  obtain ⟨C, hC, hdeg, hinter⟩ := hN S hS F G H hP B hB hlines
  have divides (P) (h : P ∈ [F, G, H]) : P ∣ C :=
    bezout P C (hP P h).1 (hinter P h)
  have hf := divides F (by simp)
  have hcf := ((hP F (by simp)).1.associated_of_dvd hC hf).symm.dvd
  exact ⟨(totalDegree_le_of_dvd_of_isDomain hf hC.ne_zero).trans hdeg,
    (divides G (by simp)).trans hcf, (divides H (by simp)).trans hcf⟩

end OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R1_H2_R2
