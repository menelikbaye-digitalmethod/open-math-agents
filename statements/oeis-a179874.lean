import Mathlib

/-!
# A179874: Possible values of A179873(m) in increasing order, where A179873(m) = corresponding values of antiharmonic means to numbers from A179871 (numbers h such that antiharmonic mean of the numbers k < h such that gcd(k, h) = 1 is an integer).

Source: https://oeis.org/A179874
Credit: @xor2k

Jaroslav Krizek (Jul 30 2010), in the comment section of A179874:
  Conjecture: a(n) = sequence of odd numbers.

Formalized claim: every term a(n), n ≥ 1, is odd. (The sentence does not say that the terms are
all the odd numbers; that reading is false, the DATA 1, 3, 7, 11, ... omits 5, 9, 13, ...; the
sibling entry A179873 words the same conjecture as: nondecreasing sequence of odd numbers.)

Conventions:
* The antiharmonic mean of the numbers coprime to h is B(h) = S2(h) / S1(h) with
  S1(h) = sum of k and S2(h) = sum of k^2 over 1 ≤ k ≤ h with gcd(k, h) = 1
  (A023896 and A053818; the Mathematica program of A179871 and A179873 uses Range[h], i.e. k ≤ h).
  For h ≥ 2 this is the same as k < h; for h = 1 the range k ≤ h gives B(1) = 1/1 = 1, as the
  entries intend (1 is a term of A179871), while k < 1 would give the empty quotient 0/0.
* B(h) is an integer with value v iff v * S1(h) = S2(h) (S1(h) > 0 for h ≥ 1). `V` is the set of
  these values v over all h ≥ 1 (the possible values of A179873).
* The terms are the elements of V in increasing order, offset 1: a(n) is `Nat.nth (· ∈ V) (n - 1)`,
  the (n-1)-th element of V counted from 0. (V is infinite; with this definition the statement
  would be false for large n if V were finite, so nothing is assumed silently.)

Numerical check: a Python copy of the definition (h < 1500) gives 1, 3, 7, 11, 15, 19, 23, 27, 31,
35, 37, 39, 47, 55, 57, 59, 61, 63, 67, 71, 73, 75, 77, 79, 87, 89, 91, 95, 97, 99, 111, 113, 115,
119, 121, 125, 127, 131, 135, 137 for the first 40 elements of V; compared with DATA: identical
for the first 40 terms.
-/

namespace OMA.S_oeis_a179874

/-- A023896 (with value 1 at h = 1): sum of the k with 1 ≤ k ≤ h and gcd(k, h) = 1. -/
def S1 (h : ℕ) : ℕ := ∑ k ∈ (Finset.Icc 1 h).filter (fun k => Nat.gcd k h = 1), k

/-- A053818: sum of the k^2 with 1 ≤ k ≤ h and gcd(k, h) = 1. -/
def S2 (h : ℕ) : ℕ := ∑ k ∈ (Finset.Icc 1 h).filter (fun k => Nat.gcd k h = 1), k ^ 2

/-- The integer values of the antiharmonic mean B(h) = S2(h) / S1(h), h ≥ 1. -/
def V : Set ℕ := {v | ∃ h : ℕ, 1 ≤ h ∧ v * S1 h = S2 h}

/-- A179874 (offset 1): the n-th element of V in increasing order. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (· ∈ V) (n - 1)

/-- Krizek's conjecture: every term is odd. -/
theorem main : ∀ n : ℕ, 1 ≤ n → Odd (a n) := by
  sorry

end OMA.S_oeis_a179874
