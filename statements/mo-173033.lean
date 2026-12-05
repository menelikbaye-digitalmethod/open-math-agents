import Mathlib

/-!
# Algorithms for global and local graph resilience

Source: https://mathoverflow.net/questions/173033 (Pavan Sangha, CC BY-SA 4.0)

The property is supplied as a Boolean decision procedure. The output
`⊤` means that no set of edge deletions destroys the property. The
statement allows any such decision procedure, which includes every
decidable increasing graph property.
-/

namespace OMA.S_mo_173033

abbrev GraphProperty (n : ℕ) := (G : SimpleGraph (Fin n)) → [DecidableRel G.Adj] → Bool

def CanDestroy {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : GraphProperty n) (S : Finset (Sym2 (Fin n))) : Prop :=
  S ⊆ G.edgeFinset ∧ p (G.deleteEdges S) = false

theorem main :
    ∃ compute : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      GraphProperty n → WithTop ℕ × WithTop ℕ,
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (p : GraphProperty n) (r : ℕ),
      ((compute n G p).1 ≤ r ↔ ∃ S, CanDestroy G p S ∧ S.card ≤ r) ∧
      ((compute n G p).2 ≤ r ↔ ∃ S, CanDestroy G p S ∧
        ∀ v : Fin n, (S.filter fun e => v ∈ e).card ≤ r) := by
  sorry

end OMA.S_mo_173033
