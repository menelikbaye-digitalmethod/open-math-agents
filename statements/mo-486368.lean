import Mathlib

/-!
# What’s the minimum number of moves needed to win the Google snake game?

Source: https://mathoverflow.net/questions/486368
Credit: @marcusbuffett
-/

namespace OMA.S_mo_486368

open scoped BigOperators

abbrev Cell := Fin 15 × Fin 17
abbrev State := List Cell × Option Cell

def Adjacent (x y : Cell) : Prop :=
  |(x.1.val : ℤ) - y.1.val| + |(x.2.val : ℤ) - y.2.val| = 1

def AppleFor (body : List Cell) (apple : Option Cell) : Prop :=
  (body.length = 255 ∧ apple = none) ∨
    (∃ a : Cell, apple = some a ∧ a ∉ body)

/-- The body is listed from head to tail. The initial three cells form a path,
and the first apple is placed on an unoccupied cell. -/
def Starts (s : State) : Prop :=
  ∃ x y z : Cell, s.1 = [x, y, z] ∧
    Adjacent x y ∧ Adjacent y z ∧ x ≠ z ∧
    AppleFor s.1 s.2

inductive Move : State → State → Prop
  | eat {x a : Cell} {tail : List Cell} {next : Option Cell}
      (adj : Adjacent x a) (free : a ∉ x :: tail)
      (spawn : AppleFor (a :: x :: tail) next) :
      Move (x :: tail, some a) (a :: x :: tail, next)
  | advance {x y a : Cell} {tail : List Cell}
      (adj : Adjacent x y) (noApple : y ≠ a)
      (free : y ∉ (x :: tail).dropLast) :
      Move (x :: tail, some a) (y :: (x :: tail).dropLast, some a)

inductive Runs : ℕ → State → State → Prop
  | nil (s : State) : Runs 0 s s
  | cons {n : ℕ} {s t u : State} : Move s t → Runs n t u → Runs (n + 1) s u

/-- The minimum is taken over legal starting positions, apple placements and
moves, as in the question's best-case interpretation of random placements. -/
def WinsIn (n : ℕ) : Prop :=
  ∃ s t : State, Starts s ∧ Runs n s t ∧ t.1.Nodup ∧ t.1.length = 255

theorem main : IsLeast {n : ℕ | WinsIn n} 252 := by
  sorry

end OMA.S_mo_486368
