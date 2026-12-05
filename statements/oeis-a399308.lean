import Mathlib

/-!
# A399308: The periodic cycle of 70 in the Lucas-Collatz function

Source: https://oeis.org/A399308
Credit: @chalu72

Conjecture (comment in A399308): the orbit of every positive multiple of 5 reaches either this
cycle of 70 or the cycle 5, 10, 5.

Definitions, from the entries cited by the source:

* A130310, minimal Lucas representation: every positive integer is, in exactly one way, a sum of
  distinct Lucas numbers `L(0) = 2, L(1) = 1, L(2) = 3, L(3) = 4, ...` with no two consecutive
  indices and with `L(0)` and `L(2)` not both present. Written in binary, the last digit is the
  one of `L(0)`. Here the representation is the finite set `S` of the indices used.
* A399305, Lucas-even: the representation ends in a 0 (`0 ∉ S`) and removing this 0, which lowers
  every index by one, leaves a valid minimal Lucas representation; the only way this can fail is
  that the result contains both `L(0)` and `L(2)`, that is `1 ∈ S` and `3 ∈ S`. A399306, Lucas-odd:
  all other positive integers.
* A399721, the Lucas-Collatz function: a Lucas-odd `n` goes to `2 * n`; a Lucas-even `n` goes to
  the integer whose representation results from removing the final 0.

A399308 is the orbit of 70 under this function, a cycle of 122 integers. `Step n m` says that the
function sends `n` to `m`. An orbit reaches the cycle of 70 when it meets the orbit of 70, and it
reaches the cycle 5, 10, 5 when it meets 5 or 10.
-/

namespace OMA.S_oeis_a399308

/-- The Lucas numbers A000032: 2, 1, 3, 4, 7, 11, 18, ... -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | (n + 2) => lucas (n + 1) + lucas n

/-- `S` is the set of indices of the minimal Lucas representation (A130310) of `n`. -/
def IsMinimalLucasRep (S : Finset ℕ) (n : ℕ) : Prop :=
  (∀ i ∈ S, i + 1 ∉ S) ∧ ¬ (0 ∈ S ∧ 2 ∈ S) ∧ ∑ i ∈ S, lucas i = n

/-- The representation ends in a 0 which can be removed (the Lucas-even numbers, A399305). -/
def EndsInRemovableZero (S : Finset ℕ) : Prop :=
  0 ∉ S ∧ ¬ (1 ∈ S ∧ 3 ∈ S)

/-- The Lucas-Collatz function A399721 sends `n` to `m`. -/
def Step (n m : ℕ) : Prop :=
  ∃ S : Finset ℕ, IsMinimalLucasRep S n ∧
    ((EndsInRemovableZero S ∧ m = ∑ i ∈ S, lucas (i - 1)) ∨
      (¬ EndsInRemovableZero S ∧ m = 2 * n))

theorem main :
    ∀ n : ℕ, 0 < n → 5 ∣ n →
      ∃ m : ℕ, Relation.ReflTransGen Step n m ∧
        (Relation.ReflTransGen Step 70 m ∨ m = 5 ∨ m = 10) := by
  sorry

end OMA.S_oeis_a399308
