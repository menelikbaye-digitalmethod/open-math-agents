import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Size of a union of three disjoint classes (`R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1`)

`H1` is the counting identity for three pairwise disjoint finite point sets:
`(W1 ∪ W2 ∪ W3).card = W1.card + W2.card + W3.card`.

`H2` is the step `R1.H1.R1.H1.R1.H2.R1.H2.R1.H2` with the statement of `H1` as an additional leading premise; this is the
counting fact the step's line and point families need. `main` applies `H2` to the proof of `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Three pairwise disjoint point sets: the union has the sum of the sizes. -/
def H1 : Prop :=
  ∀ W1 W2 W3 : Finset ℝ², Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
    (W1 ∪ W2 ∪ W3).card = W1.card + W2.card + W3.card

/-- The step with the counting fact of `H1` as a leading premise. -/
def H2 : Prop :=
  (∀ W1 W2 W3 : Finset ℝ², Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      (W1 ∪ W2 ∪ W3).card = W1.card + W2.card + W3.card) →
  ∀ β : ℝ, 0 < β → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ U1 U2 U3 : Finset ℝ²,
      Disjoint U1 U2 → Disjoint U1 U3 → Disjoint U2 U3 →
      N ≤ (U1 ∪ U2 ∪ U3).card →
      NonCollinearFor 5 ((U1 ∪ U2 ∪ U3 : Finset ℝ²) : Set ℝ²) →
      ∀ E : Finset (ℝ² × ℝ² × ℝ²),
        β * ((U1 ∪ U2 ∪ U3).card : ℝ) ^ 2 ≤ E.card →
        (∀ e ∈ E, e.1 ∈ U1 ∧ e.2.1 ∈ U2 ∧ e.2.2 ∈ U3 ∧
          e.1 0 < e.2.1 0 ∧ e.2.1 0 < e.2.2 0 ∧
          (e.2.1 0 - e.1 0) * (e.2.2 1 - e.1 1) =
            (e.2.1 1 - e.1 1) * (e.2.2 0 - e.1 0)) →
        (E : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => (e.1, e.2.1)) →
        (E : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => (e.1, e.2.2)) →
        (E : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => (e.2.1, e.2.2)) →
        (∀ p ∈ U1, β * ((U1 ∪ U2 ∪ U3).card : ℝ) ≤
          ((E.filter (fun e => e.1 = p)).card : ℝ)) →
        (∀ q ∈ U2, β * ((U1 ∪ U2 ∪ U3).card : ℝ) ≤
          ((E.filter (fun e => e.2.1 = q)).card : ℝ)) →
        (∀ r ∈ U3, β * ((U1 ∪ U2 ∪ U3).card : ℝ) ≤
          ((E.filter (fun e => e.2.2 = r)).card : ℝ)) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * ((U1 ∪ U2 ∪ U3).card : ℝ) ≤
            ((U1 ∪ U2 ∪ U3).filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  unfold H2 at h2
  unfold OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2
  exact h2 h1

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
