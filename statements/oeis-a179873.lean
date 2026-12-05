import Mathlib

/-!
# A179873: antiharmonic means of the totatives of the terms of A179871

Source: https://oeis.org/A179873
Credit: @marcusbuffett

Jaroslav Krizek (Jul 30 2010), in the comment section of A179873:
  Conjecture: nondecreasing sequence of odd numbers.

The definitions follow the companion entry https://oeis.org/A179874, whose formalization states the
oddness half of the same conjecture for the set of values.

Conventions:
* The antiharmonic mean of the numbers coprime to h is B(h) = S2(h) / S1(h) with
  S1(h) = sum of k and S2(h) = sum of k^2 over 1 ≤ k ≤ h with gcd(k, h) = 1
  (A023896 and A053818; the Mathematica program of A179871 and A179873 uses Range[h], i.e. k ≤ h).
  For h = 1 this gives B(1) = 1, as the entries intend (1 is a term of A179871).
* `H` is A179871, the h ≥ 1 for which B(h) is an integer, that is S1(h) divides S2(h).
  `h n` is its n-th term in increasing order, offset 1: `Nat.nth (· ∈ H) (n - 1)`.
* `a n` is A179873(n) = B(h n) = S2(h n) / S1(h n), offset 1.

Data check: a Python copy of the definition (h < 200) gives 1, 1, 3, 7, 7, 11, 15, 15, 19, 23, 27,
31, 31, 35, 37, 39, 39, 47, 55, 55, the first 20 terms of the DATA.

Formalized claim: for every n ≥ 1, a(n) ≤ a(n + 1) and a(n) is odd.
-/

namespace OMA.S_oeis_a179873

/-- A023896 (with value 1 at h = 1): sum of the k with 1 ≤ k ≤ h and gcd(k, h) = 1. -/
def S1 (h : ℕ) : ℕ := ∑ k ∈ (Finset.Icc 1 h).filter (fun k => Nat.gcd k h = 1), k

/-- A053818: sum of the k^2 with 1 ≤ k ≤ h and gcd(k, h) = 1. -/
def S2 (h : ℕ) : ℕ := ∑ k ∈ (Finset.Icc 1 h).filter (fun k => Nat.gcd k h = 1), k ^ 2

/-- A179871: the h ≥ 1 whose totatives have an integer antiharmonic mean. -/
def H : Set ℕ := {h | 1 ≤ h ∧ S1 h ∣ S2 h}

/-- A179871 (offset 1). -/
noncomputable def h (n : ℕ) : ℕ := Nat.nth (· ∈ H) (n - 1)

/-- A179873 (offset 1). -/
noncomputable def a (n : ℕ) : ℕ := S2 (h n) / S1 (h n)

/-- Krizek's conjecture: the sequence is nondecreasing and every term is odd. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a n ≤ a (n + 1) ∧ Odd (a n) := by
  sorry

end OMA.S_oeis_a179873
