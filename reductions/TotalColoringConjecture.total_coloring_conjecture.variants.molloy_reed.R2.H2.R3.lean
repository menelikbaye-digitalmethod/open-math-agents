import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2

/-! A one-neighborhood condition for the final phase of Molloy and Reed's
bounded-reject coloring argument. Compare the distance-two completion of
@xdaybreakerx in PR 131029. A residual color can match at most one edge
at its own vertex. This allows the residual list length to depend just on
the number of uncolored neighbors at any one vertex. -/

namespace OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2_H2_R3

/-- First construct a proper partial coloring with bounded incoming rejects,
at most r uncolored neighbors per center, and 8r fresh colors on each list. -/
def H1 : Prop :=
  ∃ D B : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ), D≤d → G.IsRegularOfDegree d → ∀ e : G.edgeSet → Fin (d+1),
    (∀ a b : G.edgeSet, a≠b → (∃ v,v∈(a:Sym2 V) ∧ v∈(b:Sym2 V)) → e a≠e b) →
    let label := fun z v => if h : G.Adj z v then e ⟨s(z,v),G.mem_edgeSet.mpr h⟩ else 0
    ∃ (old : V→Option (Fin (d+1))) (r : ℕ) (lists : (u : {v : V // old v=none}) → Fin (8*r) ↪ Fin (d+1)), 0<r ∧
    (∀ v w a,G.Adj v w → old v=some a → old w≠some a) ∧ (∀ z, ((G.neighborFinset z).filter (fun w => old w=some (label z w))).card ≤ B) ∧ (∀ u i w,G.Adj u.1 w → old w ≠ some (lists u i)) ∧ (∀ z : V, ((Finset.univ : Finset {v : V // old v=none}).filter
      (fun u => G.Adj z u.1)).card ≤ r)

/-- Complete any such partial coloring. The total number of incident
rejections at each vertex increases by at most two above its incoming bound. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ), ∀ e : G.edgeSet → Fin (d+1),
    (∀ a b : G.edgeSet, a≠b → (∃ v,v∈(a:Sym2 V) ∧ v∈(b:Sym2 V)) → e a≠e b) →
    let label := fun z v => if h : G.Adj z v then e ⟨s(z,v),G.mem_edgeSet.mpr h⟩ else 0
    ∀ (old : V→Option (Fin (d+1))) (r B : ℕ) (lists : (u : {v : V // old v=none}) → Fin (8*r) ↪ Fin (d+1)), 0<r →
    (∀ v w a,G.Adj v w → old v=some a → old w≠some a) → (∀ z, ((G.neighborFinset z).filter (fun w => old w=some (label z w))).card ≤ B) → (∀ u i w,G.Adj u.1 w → old w ≠ some (lists u i)) → (∀ z : V, ((Finset.univ : Finset {v : V // old v=none}).filter
      (fun u => G.Adj z u.1)).card ≤ r) →
    ∃ full : V→Fin (d+1), (∀ v a,old v=some a → full v=a) ∧
      (∀ u v,G.Adj u v → full u≠full v) ∧ ∀ z, {a : Sym2 V | z∈a ∧ ∃ ha : a∈G.edgeSet,∃ v∈a, full v=e ⟨a,ha⟩}.ncard ≤ B+2

theorem main : H1 → H2 → OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2.H2 := by
  rintro ⟨D,B,partialColor⟩ completeColor
  refine ⟨D,B+2,?_⟩
  intro V _ _ G _ d high reg e proper
  obtain ⟨old,r,lists,positive,painted,bounded,fresh,sparse⟩ :=
    partialColor G d high reg e proper
  obtain ⟨full,_,valid,rejects⟩ :=
    completeColor G d e proper old r B lists positive painted bounded fresh sparse
  exact ⟨full,valid,rejects⟩

end OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2_H2_R3
