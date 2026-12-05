import Mathlib

namespace OMA.S_oeis_a228471

/-- Kimberling's trace. A tied nearest remainder records zero. The division with
zero remainder ends the trace and contributes no digit. -/
def trace (x y : ℕ) : List Bool :=
  if y = 0 ∨ x % y = 0 then [] else
    decide (y - x % y < x % y) :: trace y (min (x % y) (y - x % y))
termination_by y
decreasing_by
  apply lt_of_le_of_lt (min_le_left _ _)
  apply Nat.mod_lt
  omega

/-- The word at OEIS index n has n+1 letters. -/
def word (s : Bool) : ℕ → List Bool
  | 0 => [s]
  | n+1 => s :: word (!s) n

/-- The common fourth-order recurrence of A228469 through A228472. -/
def seq (a b c d : ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | n+4 => 6 * seq a b c d (n+2) + seq a b c d n

def den (s : Bool) : ℕ → ℕ :=
  if s then seq 3 5 19 31 else seq 2 8 13 49

def num (s : Bool) : ℕ → ℕ :=
  if s then seq 5 8 30 49 else seq 3 11 18 68

def denominators (w : List Bool) : Set ℕ :=
  {c | 0 < c ∧ ∃ b : ℕ, 0 < b ∧ trace b c = w}

def Statement : Prop :=
  (∀ s n, IsLeast (denominators (word s n)) (den s n) ∧
    IsLeast {b : ℕ | den s n < b ∧ trace b (den s n) = word s n} (num s n)) ∧
  IsLeast (denominators []) 1 ∧
  ¬ IsLeast (denominators [true]) (den true 1)

theorem main : Statement := by sorry

end OMA.S_oeis_a228471
