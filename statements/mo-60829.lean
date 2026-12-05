import Mathlib

/-! Source: https://mathoverflow.net/questions/60829 -/

namespace OMA.S_mo_60829

open scoped BigOperators

inductive Trail {V : Type*} [DecidableEq V] (E : Finset (V × V)) :
    Finset (V × V) → V → Type _
  | stop {s v} : (∀ w, (v, w) ∉ E) → Trail E s v
  | step {s v} (w : V) : (v, w) ∈ s → Trail E (s.erase (v, w)) w → Trail E s v

abbrev Outgoing {V : Type*} (s : Finset (V × V)) (v : V) :=
  {w : V // (v, w) ∈ s}

/-- Edge-simple directed paths ending at sinks can be counted by dynamic programming on the current vertex and unused edges, with at most |V| times 2^|E| table entries. -/
theorem main : ∀ (V : Type*) [Fintype V] [DecidableEq V] (E : Finset (V × V)),
    (∀ (s : Finset (V × V)), s ⊆ E → ∀ v : V,
      Finite (Trail E s v) ∧
        (if ∀ w, (v, w) ∉ E then Nat.card (Trail E s v) = 1
         else Nat.card (Trail E s v) =
          ∑ w : Outgoing s v, Nat.card (Trail E (s.erase (v, w.val)) w.val))) ∧
    Fintype.card V * E.powerset.card = Fintype.card V * 2 ^ E.card := by sorry

end OMA.S_mo_60829
