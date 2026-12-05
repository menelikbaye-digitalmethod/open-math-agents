import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Subcritical Rank-Nullity Reduction for Nonvertical Matching Interpolation

We reduce `OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1.H2` by separating the subcritical
cardinality case `V.card < finrank (E →ₗ[ℝ] ℝ)` (which always admits a nonzero interpolating
polynomial of degree at most `e` by rank-nullity alone) from the critical boundary case
`V.card = finrank (E →ₗ[ℝ] ℝ)`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Any finite planar set `V` of cardinality strictly below the dimension of the dual of
`restrictTotalDegree (Fin 2) ℝ e` lies on a nonzero plane curve of degree at most `e`. -/
def H1 : Prop :=
  ∀ (e : ℕ) (V : Finset ℝ²),
    V.card < Module.finrank ℝ (↥(restrictTotalDegree (Fin 2) ℝ e) →ₗ[ℝ] ℝ) →
    ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ e ∧
      ∀ p ∈ V, eval (fun i => p i) G = 0

/-- Nonvertical matching interpolation restricted to critical-size samples
`V.card = Module.finrank ℝ (↥(restrictTotalDegree (Fin 2) ℝ e) →ₗ[ℝ] ℝ)`. -/
def H2 : Prop :=
  ∀ d : ℕ, ∃ m : ℕ, 0 < m ∧ ∃ e : ℕ,
    ∀ S V : Finset ℝ², V ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
    V.card = Module.finrank ℝ (↥(restrictTotalDegree (Fin 2) ℝ e) →ₗ[ℝ] ℝ) →
    ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
    ∀ W : Finset (ℝ² × ℝ²), W ⊆ S ×ˢ S → m ≤ W.card →
    (∀ v ∈ W, (v.1 0 : ℝ) ≠ v.2 0) →
    Set.InjOn Prod.fst (W : Set (ℝ² × ℝ²)) →
    Set.InjOn Prod.snd (W : Set (ℝ² × ℝ²)) →
    (∀ p ∈ V, eval (fun i => p i) F ≠ 0 ∧
      ∃ q ∈ S, eval (fun i => q i) F ≠ 0 ∧ p ≠ q ∧ ∀ v ∈ W,
        eval (fun i => v.1 i) F = 0 ∧ eval (fun i => v.2 i) F = 0 ∧
        ∃ w ∈ S, eval (fun i => w i) F = 0 ∧ w ≠ v.1 ∧ w ≠ v.2 ∧
          w ∉ line[ℝ, p, q] ∧ w ∈ line[ℝ, p, v.1] ∧ w ∈ line[ℝ, q, v.2] ∧
          line[ℝ, p, v.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q, v.2] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ e ∧
      ∀ p ∈ V, eval (fun i => p i) G = 0

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 d
  obtain ⟨m, hm, e, he⟩ := h2 d
  refine ⟨m, hm, e, ?_⟩
  intro S V hVS hcap hVcard F hF hFd W hWS hWm hnv hinj1 hinj2 hpat
  rcases lt_or_eq_of_le hVcard with hlt | heq
  · exact h1 e V hlt
  · exact he S V hVS hcap heq F hF hFd W hWS hWm hnv hinj1 hinj2 hpat

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H2_R1
