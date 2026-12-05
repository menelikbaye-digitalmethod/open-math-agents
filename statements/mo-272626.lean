import Mathlib

namespace OMA.S_mo_272626

/-- A cluster becomes one hyperedge and one vertex on the right of the
incidence graph. Its neighbor set recovers the cluster. -/
def incidence {V : Type} [DecidableEq V] (H : Finset (Finset V)) :
    SimpleGraph (V ⊕ ↥H) where
  Adj u v := match u, v with
    | .inl a, .inr e => a ∈ e.val
    | .inr e, .inl a => a ∈ e.val
    | _, _ => False
  symm := by constructor; intro u v; cases u <;> cases v <;> exact fun h => h
  loopless := by constructor; intro u; cases u <;> exact id

/-- Replacing every cluster by a clique gives the graph's two-section. -/
def twoSection {V : Type} [DecidableEq V] (H : Finset (Finset V)) : SimpleGraph V where
  Adj a b := a ≠ b ∧ ∃ e ∈ H, a ∈ e ∧ b ∈ e
  symm := by
    constructor
    rintro a b ⟨hab, e, he, ha, hb⟩
    exact ⟨hab.symm, e, he, hb, ha⟩
  loopless := ⟨fun a h => h.1 rfl⟩

/-- The incidence graph preserves the full hyperedge family, whereas
turning all clusters into cliques can erase the grouping information. -/
theorem main :
    (∀ (V : Type) [DecidableEq V] (H : Finset (Finset V)) (e : ↥H),
      {v : V | (incidence H).Adj (.inl v) (.inr e)} = (e.val : Set V)) ∧
    ∃ H K : Finset (Finset (Fin 3)), H ≠ K ∧ twoSection H = twoSection K := by
  sorry

end OMA.S_mo_272626
