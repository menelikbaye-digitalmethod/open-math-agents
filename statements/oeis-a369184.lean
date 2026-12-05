import Mathlib

/-!
# A369184: first positive number with exactly n anagrams having 3 prime factors

Source: https://oeis.org/A369184
-- Credit: @julianibarz

Statement:
a(n) is the first positive number that has exactly n anagrams which have 3 prime
divisors, counted by multiplicity, or 0 if there is no such number.
An anagram of a number k is a permutation of the base-10 digits of k with no leading 0's.
Conjecture: all a(n) > 0.

Conventions:
- Offset 0: a(0) = 1, a(1) = 8, a(2) = 103, a(3) = 117, a(4) = 156, a(5) = 268.
- The anagrams of k are the distinct numbers m whose base-10 digit list is a
  permutation of that of k (Nat.digits has no trailing zero, so m has no leading 0).
  k itself counts as one of its anagrams (as in the OEIS example for a(5) = 268).
  Every anagram of k has the same number of digits as k, so all lie below
  10 ^ (number of digits of k).
- 3 prime divisors counted by multiplicity: the length of Nat.primeFactorsList is 3.
- a(n) is the least k > 0 with exactly n such anagrams, or 0 if none exists;
  the conjecture is that a(n) > 0 for every n, i.e. every n is attained.
-/

namespace OMA.S_oeis_a369184

/-- m is an anagram of k: same multiset of base-10 digits, no leading zero. -/
def IsAnagram (m k : ℕ) : Prop := (Nat.digits 10 m).Perm (Nat.digits 10 k)

instance (m k : ℕ) : Decidable (IsAnagram m k) := by unfold IsAnagram; infer_instance

/-- Number of distinct anagrams of k with exactly 3 prime factors counted with multiplicity
(this is A175854(k)). -/
def anagramCount (k : ℕ) : ℕ :=
  ((Finset.range (10 ^ (Nat.digits 10 k).length)).filter
    (fun m => IsAnagram m k ∧ m.primeFactorsList.length = 3)).card

/-- A369184: the first positive k with anagramCount k = n, or 0 if there is none. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ k, 0 < k ∧ anagramCount k = n then Nat.find h else 0

theorem main : ∀ n : ℕ, 0 < a n := by
  sorry

end OMA.S_oeis_a369184
