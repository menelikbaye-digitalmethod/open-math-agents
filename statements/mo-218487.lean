import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# A matching recurrence for the edge chromatic polynomial

Source: Alireza Abdollahi, https://mathoverflow.net/questions/218487.

Split proper edge colorings according to the matching receiving one specified
color, then restrict to the remaining edges. The formula is a recurrence
using graphs obtained only by deleting edges.
-/

namespace OMA.S_mo_218487

open scoped BigOperators

abbrev Colorings {E : Type} (R : E → E → Prop) (C : Type) :=
  {f : E → C // ∀ ⦃a b : E⦄, R a b → f a ≠ f b}

abbrev Matchings {E : Type} (R : E → E → Prop) :=
  {S : Finset E // ∀ ⦃a b : E⦄, a ∈ S → b ∈ S → ¬R a b}

noncomputable instance {E : Type} [Fintype E] (R : E → E → Prop) :
    Fintype (Matchings R) := Fintype.ofFinite _

abbrev Remaining {E : Type} [DecidableEq E] {R : E → E → Prop} (M : Matchings R) (C : Type) :=
  Colorings (fun a b : {e : E // e ∉ M.val} => R a.val b.val) C

def conflict {V : Type} (G : SimpleGraph V) (a b : G.edgeSet) : Prop :=
  a ≠ b ∧ ∃ v : V, v ∈ a.val ∧ v ∈ b.val

theorem main :
    ∀ (V : Type) (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq G.edgeSet] (q : ℕ),
      Nat.card (Colorings (conflict G) (Fin (q + 1))) =
        ∑ M : Matchings (conflict G), Nat.card (Remaining M (Fin q)) := by
  sorry

end OMA.S_mo_218487
