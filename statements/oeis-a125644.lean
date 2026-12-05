import Mathlib

/-!
# Dyck paths with specified ascent lengths and binary complementation

Source: https://oeis.org/A125644. Related entries: A066099, A035327, A347205.

For a positive index its leading binary one starts the first ascent. A zero
thereafter continues the current ascent, while a one starts the next one.
These are the first differences of the positions of the ones, read in the
standard composition order of A066099. Index zero denotes the empty path.

After each upstep let h be its endpoint height minus one. Continuing the
ascent raises h by one. Starting a new ascent requires at least one downstep
and permits exactly one choice for each new h from zero through the old h.
After the last upstep the final string of downsteps is uniquely determined.
The function walks sums terminal weights over these choices. Unit weights
give the number of Dyck paths of the specified composition.

A035327 complements every bit of the ordinary binary expansion, with
zero represented by a single zero. The leading one of a positive index
becomes a zero and contributes nothing to the value. A347205 is defined
independently by its even and odd recurrences. For positive m, leastOne m
is the value of its least significant set bit, namely 2^A007814(m).
-/

namespace OMA.S_oeis_a125644

def digits (n : ℕ) : List Bool :=
  if n < 2 then [] else decide (n % 2 = 1) :: digits (n/2)
termination_by n
decreasing_by omega

def walks : List Bool → (ℕ → ℕ) → ℕ
  | [], f => f 0
  | false::w, f => walks w (fun h => f (h+1))
  | true::w, f => walks w (fun h => ∑ j ∈ Finset.range (h+1), f j)

def a (n : ℕ) : ℕ := if n=0 then 1 else walks (digits n) (fun _ => 1)

def inverted : List Bool → ℕ
  | [] => 0
  | false::w => 2 * inverted w + 1
  | true::w => 2 * inverted w

def complementIndex (n : ℕ) : ℕ := if n=0 then 1 else inverted (digits n)

def leastOne (n : ℕ) : ℕ :=
  if n=0 then 0 else if n%2=1 then 1 else 2*leastOne (n/2)
termination_by n
decreasing_by omega

def b (n : ℕ) : ℕ :=
  if n=0 then 1 else if n%2=1 then b (n/2)
  else b (n/2) + b (n/2 - leastOne (n/2))
termination_by n
decreasing_by all_goals omega

theorem main : ∀ n : ℕ, a n = b (complementIndex n) := by
  sorry

end OMA.S_oeis_a125644
