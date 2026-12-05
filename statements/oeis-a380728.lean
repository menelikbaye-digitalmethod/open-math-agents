import Mathlib

/-!
# A380728: For n a power of 2, a(n) = n. Otherwise a(n) is the smallest number not yet in the sequence which is coprime to n and has the same binary weight as n.

Source: https://oeis.org/A380728
Credit: @sobrien032

Definition (David James Sycamore, 2025, revision 14, offset 1): the indices and values
are positive integers. For a power of two, including 1, a(n) = n. At every other
positive index n, a(n) is the least positive integer m coprime to n with the same
number of 1 digits in base two as n and distinct from a(i) for each 1 ≤ i < n.
Mathlib's binary digits are stored least significant first, which does not affect
their count. The sentinel value 0 handles the out-of-range index and an empty
candidate set in Lean. The positive-range permutation claim requires positive
outputs at every positive index, so it excludes an empty candidate set there.

"Conjectured to be a permutation of the natural numbers (primes not in order)."

The permutation is a bijection on the positive integers, and the prime values,
read in order of their indices, have a strict inversion. The entry separately
asserts the self-inverse identity a(a(n)) = n, which is outside this conjecture.
-/

namespace OMA.S_oeis_a380728

/-- The number of 1 digits in the binary expansion of n. -/
def weight (n : ℕ) : ℕ := n.bits.count true

/-- A power of two, including 2 to the zeroth power. -/
def PowerOfTwo (n : ℕ) : Prop := ∃ k : ℕ, n = 2 ^ k

/-- The arithmetical conditions on a candidate in the greedy branch. -/
def Eligible (n m : ℕ) : Prop := 0 < m ∧ Nat.Coprime n m ∧ weight m = weight n

/-- An eligible candidate that does not occur at an earlier positive index. -/
def Available (n : ℕ) (earlier : Fin n → ℕ) (m : ℕ) : Prop :=
  Eligible n m ∧ ∀ i : Fin n, 0 < i.val → earlier i ≠ m

open Classical in
/-- The sequence at its original indices, with 0 as a sentinel. -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if PowerOfTwo n then n
  else
    let earlier : Fin n → ℕ := fun i => a i.val
    if h : ∃ m, Available n earlier m then Nat.find h else 0
termination_by n
decreasing_by all_goals exact i.isLt

/-- The sequence permutes the positive integers and its prime values have an inversion. -/
theorem main :
    Set.BijOn a (Set.Ioi 0) (Set.Ioi 0) ∧
      ∃ i j : ℕ, 0 < i ∧ i < j ∧ (a i).Prime ∧ (a j).Prime ∧ a j < a i := by
  sorry

end OMA.S_oeis_a380728
