import Mathlib

/-!
# A215641: Smallest prime whose decimal expansion consists of the concatenation of a 1-digit prime, a 2-digit prime, a 3-digit prime, ..., and an n-digit prime.

Source: https://oeis.org/A215641
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A215641 (Jonathan Vos Post, Aug 18 2012): It is a
plausible conjecture that a(n) always exists.

Conventions:
* The sequence has offset 1 (data 2, 211, 211151, 2111011129, 211101100910009,
  211101100910007100049, 2111011009100071000031000453, 211101100910007100003100000310000721,
  211101100910007100003100000310000019100000543,
  2111011009100071000031000003100000191000000071000000531, ...).
* For p : Fin n -> ℕ with p i having exactly i + 1 decimal digits (`(Nat.digits 10 (p i)).length =
  i + 1`; for a positive number this is the number of digits), the decimal concatenation p 0, p 1,
  ..., p (n-1) is `concat p`, built by acc -> acc * 10^(i+1) + p i. a(n) exists says that for some
  choice with every p i prime the concatenation is prime; the range is n >= 1 (the offset).
-/

namespace OMA.S_oeis_a215641

/-- The concatenation of the decimal expansions of p 0, p 1, ..., p (n-1), where p i has i + 1
digits. -/
def concat {n : ℕ} (p : Fin n → ℕ) : ℕ :=
  (List.finRange n).foldl (fun acc i => acc * 10 ^ (i.val + 1) + p i) 0

/-- The conjecture recorded in A215641. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ p : Fin n → ℕ, (∀ i, (p i).Prime ∧
    (Nat.digits 10 (p i)).length = i.val + 1) ∧
    (concat p).Prime := by
  sorry

end OMA.S_oeis_a215641
