import OMAReductions.R_Erdos101_erdos_101_R1_H2_R4_H2_R2

namespace OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R2_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Dense triple lines yield a common cubic with arbitrarily many distinct
real intersections on each marked component. -/
def H1 : Prop :=
  ∀ d m : ℕ, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ T : Finset ℝ², N ≤ T.card →
    ∀ P Q R : MvPolynomial (Fin 2) ℝ,
      (∀ F ∈ ({P, Q, R} : Finset _), Irreducible F ∧ 2 ≤ F.totalDegree ∧ F.totalDegree ≤ d) →
      ∀ S : Finset (AffineSubspace ℝ ℝ²), δ * (T.card : ℝ)^2 ≤ S.card →
        (∀ L ∈ S, ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, x ≠ y ∧ z ≠ x ∧ z ≠ y ∧
          line[ℝ, x, y] = L ∧ z ∈ L ∧
          eval (fun j => x j) P = 0 ∧ eval (fun j => y j) Q = 0 ∧
          eval (fun j => z j) R = 0) →
        ∃ C : MvPolynomial (Fin 2) ℝ, C ≠ 0 ∧ C.totalDegree ≤ 3 ∧
          ∀ F ∈ ({P, Q, R} : Finset _), ∃ U : Finset ℝ², m < U.card ∧
            ∀ p ∈ U, eval (fun j => p j) F = 0 ∧ eval (fun j => p j) C = 0

/-- The affine Bézout bound for an irreducible plane curve. -/
def H2 : Prop :=
  ∀ F C : MvPolynomial (Fin 2) ℝ, Irreducible F → C ≠ 0 →
    ∀ U : Finset ℝ², (∀ p ∈ U, eval (fun j => p j) F = 0 ∧ eval (fun j => p j) C = 0) →
      F.totalDegree * C.totalDegree < U.card → F ∣ C

/-- A polynomial of degree at most three has at most one nonlinear
irreducible factor up to associates. -/
def H3 : Prop :=
  ∀ F G C : MvPolynomial (Fin 2) ℝ, Irreducible F → Irreducible G →
    2 ≤ F.totalDegree → 2 ≤ G.totalDegree → C ≠ 0 → C.totalDegree ≤ 3 →
    F ∣ C → G ∣ C → Associated G F

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R2.H2 := by
  intro cubic bezout uniqueFactor d δ hδ
  obtain ⟨N, hN⟩ := cubic d (d * 3) δ hδ
  refine ⟨N, ?_⟩
  intro T hT P Q R hdeg S hS hlines
  obtain ⟨C, hn, hc, hits⟩ := hN T hT P Q R hdeg S hS hlines
  have factor (F) (hf : F ∈ ({P, Q, R} : Finset _)) : F ∣ C := by
    obtain ⟨U, hu, hz⟩ := hits F hf
    exact bezout F C (hdeg F hf).1 hn U hz
      (lt_of_le_of_lt (Nat.mul_le_mul (hdeg F hf).2.2 hc) hu)
  have hp : P ∈ ({P, Q, R} : Finset _) := by simp
  have assoc (G) (hg : G ∈ ({P, Q, R} : Finset _)) : Associated G P :=
    uniqueFactor P G C (hdeg P hp).1 (hdeg G hg).1 (hdeg P hp).2.1
      (hdeg G hg).2.1 hn hc (factor P hp) (factor G hg)
  exact ⟨(totalDegree_le_of_dvd_of_isDomain (factor P hp) hn).trans hc,
    assoc Q (by simp), assoc R (by simp)⟩

end OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R2_H2_R1
