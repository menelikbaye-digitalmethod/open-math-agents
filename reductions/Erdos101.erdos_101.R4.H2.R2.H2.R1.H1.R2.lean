import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H2_R1

namespace OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R1_H1_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Cubic concentration for dense triple lines on a bounded-degree curve.
The concentration threshold can be prescribed before taking n large. -/
def H1 : Prop :=
  ∀ d k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n →
    ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → F.totalDegree ≤ d →
    (∀ p ∈ S, eval (fun i => p i) F = 0) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ z ≠ x ∧ z ≠ y ∧
      line[ℝ,x,y] = L ∧ z ∈ L) → ε * (n : ℝ)^2 < A.card →
    ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ 3 ∧
      ∃ T ⊆ S, k < T.card ∧ ∀ p ∈ T, eval (fun i => p i) G = 0

/-- Affine Bezout bound when one equation is irreducible and the other
has smaller degree. -/
def H2 : Prop :=
  ∀ F G : MvPolynomial (Fin 2) ℝ, Irreducible F → G ≠ 0 →
    G.totalDegree < F.totalDegree → ∀ T : Finset ℝ²,
    (∀ p ∈ T, eval (fun i => p i) F = 0) →
    (∀ p ∈ T, eval (fun i => p i) G = 0) →
    T.card ≤ F.totalDegree * G.totalDegree

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R1.H1 := by
  intro hcurve hbez d ε hε
  obtain ⟨N, hN⟩ := hcurve d (d * 3) ε hε
  refine ⟨N, ?_⟩
  intro n hn S hS F hF hfour hd hzero A hA
  by_contra! hlarge
  obtain ⟨G, hG, hthree, T, hsub, hcard, hroot⟩ :=
    hN n hn S hS F hF hd hzero A hA hlarge
  have hb := hbez F G hF hG (by omega) T (fun p hp => hzero p (hsub hp)) hroot
  exact (Nat.not_lt_of_ge (hb.trans (Nat.mul_le_mul hd hthree))) hcard

end OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R1_H1_R2
