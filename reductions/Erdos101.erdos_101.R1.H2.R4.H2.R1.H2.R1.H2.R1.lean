import OMAReductions.R_Erdos101_erdos_101_R1_H2_R4_H2_R1_H2_R1

namespace OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R1_H2_R1_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- A finite set on an absolutely irreducible curve of degree at least four
has at most three times the degree many points on any nonzero cubic or
lower-degree polynomial, by the plane Bézout bound. -/
def H1 : Prop :=
  ∀ G Q : MvPolynomial (Fin 2) ℝ,
    Irreducible (G.map (algebraMap ℝ ℂ)) → 4 ≤ G.totalDegree →
    Q ≠ 0 → Q.totalDegree ≤ 3 →
    ∀ V : Finset ℝ², (∀ p ∈ V, eval (fun i => p i) G = 0) →
      (∀ p ∈ V, eval (fun i => p i) Q = 0) → V.card ≤ 3 * G.totalDegree

/-- Bounded-degree supports, including reducible supports, satisfy the
trisecant estimate when at most m sample points lie on any curve of
degree at most three. In the componentwise triple estimate this limits
the contribution of each exceptional line or cubic union. -/
def H2 : Prop :=
  ∀ d m : ℕ, ∃ K : ℝ, ∀ U : Finset ℝ²,
    (∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      ∀ p ∈ U, eval (fun i => p i) F = 0) →
    (∀ Q : MvPolynomial (Fin 2) ℝ, Q ≠ 0 → Q.totalDegree ≤ 3 →
      (U.filter (fun p => eval (fun i => p i) Q = 0)).card ≤ m) →
    (((U ×ˢ (U ×ˢ U)).filter (fun t =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
        t.2.2 ∈ line[ℝ, t.1, t.2.1])).card : ℝ) ^ 6 ≤ K * (U.card : ℝ) ^ 11

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R1_H2_R1.H2 := by
  classical
  intro hbez hinc d
  obtain ⟨K, hK⟩ := hinc d (3 * d)
  refine ⟨K, ?_⟩
  intro G hir hfour hd U hz
  have hG : G ≠ 0 := by
    rintro rfl
    simpa using hfour
  apply hK U ⟨G, hG, hd, hz⟩
  intro Q hQ hdeg
  apply le_trans (hbez G Q hir hfour hQ hdeg _ ?_ ?_) (Nat.mul_le_mul_left 3 hd)
  · intro p hp
    exact hz p (Finset.mem_filter.mp hp).1
  · intro p hp
    exact (Finset.mem_filter.mp hp).2

end OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R1_H2_R1_H2_R1
