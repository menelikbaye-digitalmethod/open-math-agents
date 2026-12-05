import Mathlib

/-! The 2-factor Hamiltonian conjecture of Funk, Jackson, Labbate and Sheehan,
as stated in Conjecture 1.1 of Abreu, Goedgebeur, Jooken, Romaniello and
Van den Eede, arXiv:2504.12095. -/

namespace OMA.S_arxiv_2504_12095

/-- The seven nonzero vectors over the binary field give the points of the
Fano plane. A second copy indexes its lines by their defining linear forms. -/
abbrev FanoVector := {v : Fin 3 → ZMod 2 // v ≠ 0}

/-- Incidence graph of the Fano plane. -/
def heawood : SimpleGraph (FanoVector ⊕ FanoVector) :=
  SimpleGraph.fromRel fun a b =>
    match a, b with
    | .inl x, .inr y => ∑ i, x.val i * y.val i = 0
    | _, _ => False

/-- Delete the two selected vertices and match their former neighbors across
the two remaining graphs according to the given bijection. -/
def starProduct {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    (x : V) (y : W) (e : G.neighborSet x ≃ H.neighborSet y) :
    SimpleGraph ({v : V // v ≠ x} ⊕ {w : W // w ≠ y}) :=
  SimpleGraph.fromRel fun a b =>
    match a, b with
    | .inl v, .inl w => G.Adj v.val w.val
    | .inr v, .inr w => H.Adj v.val w.val
    | .inl v, .inr w => ∃ h : G.Adj x v.val, (e ⟨v.val,h⟩).val = w.val
    | .inr _, .inl _ => False

/-- The graphs obtained, up to isomorphism, by finitely many star products. -/
inductive Built : {V : Type} → SimpleGraph V → Prop
  | complete : Built (completeBipartiteGraph (Fin 3) (Fin 3))
  | heawoodGraph : Built heawood
  | product {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
      (x : V) (y : W) (e : G.neighborSet x ≃ H.neighborSet y) :
      Built G → Built H → Built (starProduct G H x y e)
  | iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} :
      Built G → (G ≃g H) → Built H

/-- A two-factor is a spanning two-regular subgraph. For such a finite
subgraph, being connected is equivalent to being a Hamiltonian cycle. -/
def TwoFactorHamiltonian {n : ℕ} (G : SimpleGraph (Fin n)) : Prop := by
  classical
  exact (∃ F : SimpleGraph (Fin n), F ≤ G ∧ F.IsRegularOfDegree 2) ∧
    ∀ F : SimpleGraph (Fin n), F ≤ G → F.IsRegularOfDegree 2 → F.Connected

/-- A regular bipartite two-factor Hamiltonian graph is a cycle, or a cubic
graph obtained from the utility graph and the Heawood graph by star products. -/
theorem main :
    ∀ (n k : ℕ) (G : SimpleGraph (Fin n)), G.IsBipartite → (∀ v, (G.neighborSet v).ncard = k) → TwoFactorHamiltonian G →
    (k = 2 ∧ Nonempty (G ≃g SimpleGraph.cycleGraph n)) ∨ (k = 3 ∧ Built G) := by
  sorry

end OMA.S_arxiv_2504_12095
