import Mathlib

namespace OMA.S_arxiv_2104_04626

/-- The output at a vertex depends only on the bits at its out-neighbors. -/
def Respects {V : Type*} (E : V → V → Prop) (F : (V → Bool) → V → Bool) : Prop :=
  ∀ v x y, (∀ w, E v w → x w = y w) → F x v = F y v

/-- Theorem 3 of Brian Rabern and Landon Rabern, *Structural fixed-point theorems*
(https://arxiv.org/abs/2104.04626). A directed graph with finite out-neighborhoods
admits a fixed-point-free Boolean map respecting its edges exactly when it contains
a directed cycle. A nonempty closed directed walk witnesses the existence of a cycle. -/
theorem main :
    ∀ (V : Type*) (E : V → V → Prop), (∀ v, {w | E v w}.Finite) →
      ((∃ F : (V → Bool) → V → Bool, Respects E F ∧ ∀ x, F x ≠ x) ↔
      (∃ v : V, Relation.TransGen E v v)) := by
  sorry

end OMA.S_arxiv_2104_04626
