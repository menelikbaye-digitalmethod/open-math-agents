import FormalConjectures.ErdosProblems.«644»

/-! Reduction of Erdős Problem 644(ii) by induction on the uniformity.  The linear asymptotic
for 3-uniform hypergraphs is the base input; the remaining input is a uniform
uniformity-lifting principle for the existence of a positive linear asymptotic constant.  This
is complementary to the convergence/linear-lower-bound split R1. -/

namespace OMA.R_Erdos644_erdos_644_parts_ii_R2

open Filter Asymptotics

/-- Base case `r = 3`: transversal bounds for 3-uniform families have a positive linear
asymptotic. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    (fun k ↦ ((Hypergraph.subfamilyTransversalBound k 3 2).toNat : ℝ)) ~[atTop]
      (fun k ↦ c * k)

/-- Uniformity lifting: a positive linear asymptotic at uniformity `r` can be lifted to
uniformity `r + 1`, with a possibly different positive constant. -/
def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r →
    (∃ c : ℝ, 0 < c ∧
      (fun k ↦ ((Hypergraph.subfamilyTransversalBound k r 2).toNat : ℝ)) ~[atTop]
        (fun k ↦ c * k)) →
    ∃ c : ℝ, 0 < c ∧
      (fun k ↦ ((Hypergraph.subfamilyTransversalBound k (r + 1) 2).toNat : ℝ)) ~[atTop]
        (fun k ↦ c * k)

theorem main : H1 → H2 → type_of% @Erdos644.erdos_644.parts.ii := by
  intro hbase hstep r hr
  have hall : ∀ j : ℕ, ∃ c : ℝ, 0 < c ∧
      (fun k ↦ ((Hypergraph.subfamilyTransversalBound k (3 + j) 2).toNat : ℝ)) ~[atTop]
        (fun k ↦ c * k) := by
    intro j
    induction j with
    | zero => simpa [H1] using hbase
    | succ j ih => exact hstep (3 + j) (by omega) ih
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, r = 3 + j := ⟨r - 3, by omega⟩
  exact hall j

end OMA.R_Erdos644_erdos_644_parts_ii_R2
