import Mathlib

/-!
# OEIS A202272: conjecture on the shape of the terms

Source: https://oeis.org/A202272
Credit: @max-otc

Terms are the numbers n with k digits such that every sum of j of its digits (j = 1..k, any j distinct positions) is a substring of n (decimal string). Conjecture: every term is of one of three forms: k*10^j with k a single digit; 10X with X a k-digit string (k ≥ 1) holding one 9 and k-1 zeros; 9Y10Z with Y, Z strings of zeros (possibly empty).
Conventions: 0 is a term (data starts with 0). Sums are taken over nonempty sets of digit positions. In the first form k is read as a single digit 0..9, since an arbitrary k would make the form trivial.
Not stated here: the remark that the sequence is a subsequence of A052018.
-/

namespace OMA.S_oeis_a202272

/-- n is a term: for every nonempty set of digit positions, the sum of those digits,
written in decimal, is a substring of the decimal string of n. -/
def P (n : ℕ) : Prop :=
  ∀ S : Finset (Fin (Nat.digits 10 n).length), S.Nonempty →
    Nat.toDigits 10 (∑ i ∈ S, (Nat.digits 10 n)[i]) <:+: Nat.toDigits 10 n

/-- The three conjectured forms. -/
def Form (n : ℕ) : Prop :=
  (∃ k j : ℕ, k < 10 ∧ n = k * 10 ^ j) ∨
  (∃ k j : ℕ, 1 ≤ k ∧ j < k ∧ n = 10 ^ (k + 1) + 9 * 10 ^ j) ∨
  (∃ y z : ℕ, n = (9 * 10 ^ (y + 2) + 10) * 10 ^ z)

theorem main : ∀ n : ℕ, P n → Form n := by
  sorry

end OMA.S_oeis_a202272
