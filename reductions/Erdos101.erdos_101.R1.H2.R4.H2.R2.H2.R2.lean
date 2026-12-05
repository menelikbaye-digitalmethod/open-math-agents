import OMAReductions.R_Erdos101_erdos_101_R1_H2_R4_H2_R2

-- Reduction Erdos101.erdos_101.R1.H2.R4.H2.R2.H2.R2 of step Erdos101.erdos_101.R1.H2.R4.H2.R2.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R2_H2_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Dense triple lines force a common cubic multiple of the three components. -/
def H1 : Prop :=
  ∀ d : ℕ, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ T : Finset ℝ², N ≤ T.card →
    ∀ P Q R : MvPolynomial (Fin 2) ℝ,
      (∀ F ∈ ({P, Q, R} : Finset _), Irreducible F ∧ 2 ≤ F.totalDegree ∧ F.totalDegree ≤ d) →
      ∀ S : Finset (AffineSubspace ℝ ℝ²), δ * (T.card : ℝ)^2 ≤ S.card →
        (∀ L ∈ S, ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, x ≠ y ∧ z ≠ x ∧ z ≠ y ∧
          line[ℝ, x, y] = L ∧ z ∈ L ∧
          eval (fun j => x j) P = 0 ∧ eval (fun j => y j) Q = 0 ∧
          eval (fun j => z j) R = 0) →
        ∃ C : MvPolynomial (Fin 2) ℝ, C ≠ 0 ∧ C.totalDegree ≤ 3 ∧
          P ∣ C ∧ Q ∣ C ∧ R ∣ C

/-- Distinct irreducible factors use at least the sum of their degrees. -/
def H2 : Prop :=
  ∀ A B C : MvPolynomial (Fin 2) ℝ, Irreducible A → Irreducible B →
    C ≠ 0 → A ∣ C → B ∣ C → ¬ Associated A B →
      A.totalDegree + B.totalDegree ≤ C.totalDegree

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R2.H2 := by
  intro cubic degree d δ hδ
  obtain ⟨N, hN⟩ := cubic d δ hδ
  refine ⟨N, ?_⟩
  intro T hT P Q R hf S hS hw
  obtain ⟨C, hn, hc, hp, hq, hr⟩ := hN T hT P Q R hf S hS hw
  have hP := hf P (by simp)
  have assoc (A : MvPolynomial (Fin 2) ℝ) (ha : Irreducible A)
      (hd : 2 ≤ A.totalDegree) (hdiv : A ∣ C) : Associated A P := by
    by_contra h
    have := degree A P C ha hP.1 hn hdiv hp h
    have := hP.2.1
    omega
  have hQ := hf Q (by simp)
  have hR := hf R (by simp)
  exact ⟨(totalDegree_le_of_dvd_of_isDomain hp hn).trans hc,
    assoc Q hQ.1 hQ.2.1 hq, assoc R hR.1 hR.2.1 hr⟩

end OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R2_H2_R2
