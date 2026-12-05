import Mathlib

/-!
# A215647: Smallest semiprime whose decimal expansion consists of the concatenation of a 1-digit semiprime, a 2-digit semiprime, a 3-digit semiprime, ..., and an n-digit semiprime.

Source: https://oeis.org/A215647
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A215647 (Jonathan Vos Post, Aug 19 2012), second
sentence of the comment: It is a plausible conjecture that a(n) always exists.

Conventions:
* The sequence has offset 1 (data 4, 415, 410111, 4101061003, 410106100310003,
  410106100310001100001, 4101061003100011000011000057, 410106100310001100001100000110000051,
  410106100310001100001100000110000001100000001, ...).
* For p : Fin n -> ℕ with p i having exactly i + 1 decimal digits (`(Nat.digits 10 (p i)).length =
  i + 1`; for a positive number this is the number of digits), the decimal concatenation p 0, p 1,
  ..., p (n-1) is `concat p`, built by acc -> acc * 10^(i+1) + p i. A semiprime is a number with
  exactly two prime factors counted with multiplicity (`ArithmeticFunction.cardFactors m = 2`).
  a(n) exists says that for some choice with every p i semiprime the concatenation is a semiprime;
  the range is n >= 1 (the offset).
-/

namespace OMA.S_oeis_a215647

/-- The concatenation of the decimal expansions of p 0, p 1, ..., p (n-1), where p i has i + 1
digits. -/
def concat {n : ℕ} (p : Fin n → ℕ) : ℕ :=
  (List.finRange n).foldl (fun acc i => acc * 10 ^ (i.val + 1) + p i) 0

/-- The conjecture recorded in A215647. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ p : Fin n → ℕ,
    (∀ i, ArithmeticFunction.cardFactors (p i) = 2 ∧ (Nat.digits 10 (p i)).length = i.val + 1) ∧
    ArithmeticFunction.cardFactors (concat p) = 2 := by
  sorry

end OMA.S_oeis_a215647
