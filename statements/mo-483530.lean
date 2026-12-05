import Mathlib

/-!
# Is there a Cayley graph with end space infinite and discrete?

Source: https://mathoverflow.net/questions/483530
Credit: @Aryan-Poonacha

The quoted title is the mathematical question. The additional request for
references is omitted. The question had no accepted answer on 2026-11-29
UTC. The answer and proof here are this submission's own.

I use Mathlib's vertex ends. An end specifies the component containing
its ray tails after each finite vertex deletion. The sets specifying one
such component form a neighborhood basis, so the last condition says
exactly that every end is isolated. A connected graph on a group is
Cayley for the neighbors of the identity precisely when left translation
preserves adjacency. No finiteness is imposed on the generating set.
-/

namespace OMA.S_mo_483530

universe u

theorem main : ∃ (H : Type u) (_ : Group H) (X : SimpleGraph H), X.Connected ∧
    (∀ g x y : H, X.Adj x y ↔ X.Adj (g*x) (g*y)) ∧ Infinite X.end ∧
    ∀ e : X.end, ∃ K : Finset H, ∀ d : X.end,
      d.1 (Opposite.op K) = e.1 (Opposite.op K) → d = e := by
  sorry

end OMA.S_mo_483530
