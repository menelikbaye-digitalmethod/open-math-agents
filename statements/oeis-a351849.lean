import Mathlib

/-!
# A351849: Irregular triangle read by rows, in which row n lists the computation of the tag system T_C(3,2) with alphabet {1, 2, 3}, deletion number 2, and production rules 1 -> 23, 2 -> 1, 3 -> 111, when started from the word encoding n.

Source: https://oeis.org/A351849
Credit: @sobrien032

Conjecture (A351849 revision #31):
"For each row n >= 1, if the tag system is started from the configuration encoding n (a word composed by n ones), and provided the Collatz conjecture is true, the iterations of the system will always reach the word 1 (after A351850(n) steps)."

The alphabet is represented by three constructors for the symbols 1, 2, and 3. A word
is a list of symbols, and the word encoding n consists of n copies of symbol 1.
Each step appends the production for the first symbol and then deletes the first two
symbols, in the order given in the example and Python program. The singleton word
1 is terminal and is fixed to make iteration total. The empty word is also fixed
for totality. A word of length at least two can only produce a singleton by using
the production 2 -> 1 on a word of length two.

The offset 1,2 starts the flattened triangle at index 1, with its first term of
magnitude greater than 1 at position 2. The row numbers also start at n = 1.
Within a row the initial word is at step 0, and the row ends at the first visit
to the singleton word 1. A351850 (https://oeis.org/A351850, revision #22, offset
1,2) is the number of steps to that first visit, or -1 if the run is infinite.
In particular, row 1 has one word and A351850(1) = 0.

The Collatz conjecture uses the shortened map T of the entry, with T(n) = n/2
for even n and T(n) = (3n+1)/2 for odd n. For every positive starting integer an
iterate must be 1, with the starting value counted as the zeroth iterate. The odd
branch combines the usual odd step with the ensuing division by 2. The quoted
conditional is the entry's only conjecture.
-/

namespace OMA.S_oeis_a351849

/-- The three symbols of the tag alphabet. -/
inductive Symbol where
  | one
  | two
  | three

/-- The unary word encoding the row number. -/
def encode (n : ℕ) : List Symbol := List.replicate n .one

/-- The productions 1 -> 23, 2 -> 1, and 3 -> 111. -/
def production : Symbol → List Symbol
  | .one => [.two, .three]
  | .two => [.one]
  | .three => [.one, .one, .one]

/-- One tag iteration, with the terminal word fixed. -/
def tagStep (w : List Symbol) : List Symbol :=
  match w with
  | [] | [.one] => w
  | a :: _ => (w ++ production a).drop 2

/-- The shortened Collatz map used by A351849. -/
def collatzStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The Collatz conjecture on positive starting values. -/
def Collatz : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, collatzStep^[k] n = 1

open Classical in
/-- A351850: the first hitting time of the word 1, or -1 for an infinite run. -/
noncomputable def a351850 (n : ℕ) : ℤ :=
  if h : ∃ k : ℕ, tagStep^[k] (encode n) = [.one] then
    (Nat.find h : ℤ)
  else -1

/-- Under Collatz, every positive row first reaches the word 1 at its A351850 count. -/
theorem main : Collatz → ∀ n : ℕ, 1 ≤ n →
    ∃ k : ℕ, tagStep^[k] (encode n) = [.one] ∧
      (∀ j < k, tagStep^[j] (encode n) ≠ [.one]) ∧ (k : ℤ) = a351850 n := by
  sorry

end OMA.S_oeis_a351849
