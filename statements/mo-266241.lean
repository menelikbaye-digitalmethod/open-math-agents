import Mathlib

/-! Source: https://mathoverflow.net/questions/266241 -/

namespace OMA.S_mo_266241

/-- Reachable states for the remaining groups and the current covered set
and cost. One transition chooses one member of the current group, or
leaves the state unchanged when skipping is permitted. -/
def reachable {V : Type} [DecidableEq V] (skip : Bool) :
    List (Finset (Finset V)) → Finset V × ℕ → Finset (Finset V × ℕ)
  | [], s => {s}
  | A :: rest, s =>
    let take := A.biUnion fun B => reachable skip rest (s.1 ∪ B, s.2 + 1)
    if skip then take ∪ reachable skip rest s else take

def valid {V : Type} (skip : Bool) :
    List (Finset (Finset V)) → List (Option (Finset V)) → Prop
  | [], [] => True
  | A :: rest, B :: bs =>
    (match B with | none => skip = true | some s => s ∈ A) ∧ valid skip rest bs
  | _, _ => False

def applyChoices {V : Type} [DecidableEq V] (s : Finset V × ℕ)
    (chosen : List (Option (Finset V))) : Finset V × ℕ :=
  chosen.foldl (fun t b => match b with | none => t | some B => (t.1 ∪ B, t.2 + 1)) s

/-- Starting at the empty cover and cost zero, the two modes compute all
attainable states. The first result gives the minimum number of choices
that cover U, or none. The second gives the maximum covered cardinality
using exactly one choice per group, or none if that is impossible. -/
theorem main :
    ∀ {V : Type} [DecidableEq V] (U : Finset V) (groups : List (Finset (Finset V))),
      (∀ A ∈ groups, ∀ B ∈ A, B ⊆ U) →
      let coverCosts := ((reachable true groups (∅, 0)).filter fun p => p.1 = U).image Prod.snd
      let sizes := (reachable false groups (∅, 0)).image fun p => p.1.card
      (∀ n : ℕ, n ∈ coverCosts ↔
        ∃ cs, valid true groups cs ∧ applyChoices (∅, 0) cs = (U, n)) ∧
      (∀ n : ℕ, n ∈ sizes ↔
        ∃ cs, valid false groups cs ∧ (applyChoices (∅, 0) cs).1.card = n) := by sorry

end OMA.S_mo_266241
