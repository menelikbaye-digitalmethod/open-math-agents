import Mathlib

/-!
# A198291: existence of a(n) under Dickson's conjecture

Source: https://oeis.org/A198291

Credit: @max-otc

Claim: assuming Dickson's conjecture, for every n ≥ 1 there is a k such that 2^x - k is plus or minus a prime for x = 1..n, and 2^(n+1) - k is composite in absolute value. Hence a(n), the least such k, exists.
Conventions: offset 1, k ∈ ℕ, values taken in ℤ. 'Composite' means absolute value ≥ 2 and not prime.
Dickson's conjecture is stated as a hypothesis: for a finite set of linear forms a*m+b (a ≥ 1) such that no prime divides the product of all forms for every m, some m makes all forms prime.
Not stated here: the unconditional existence of a(n), and the concrete data values.
-/

namespace OMA.S_oeis_a198291

/-- Dickson's conjecture for finite families of linear forms `a*m+b` over ℕ with `a ≥ 1`. -/
def Dickson : Prop :=
  ∀ L : Finset (ℕ × ℕ), (∀ p ∈ L, 1 ≤ p.1) →
    (∀ q : ℕ, q.Prime → ∃ m : ℕ, ∀ p ∈ L, ¬ q ∣ p.1 * m + p.2) →
    ∃ m : ℕ, ∀ p ∈ L, (p.1 * m + p.2).Prime

/-- `k` has the A198291 property for `n`: `2^x - k` is plus or minus a prime for `x = 1..n`,
and `2^(n+1) - k` is composite in absolute value. -/
def Good (n k : ℕ) : Prop :=
  (∀ x ∈ Finset.Icc 1 n, (((2 : ℤ) ^ x - k).natAbs).Prime) ∧
  (2 ≤ (((2 : ℤ) ^ (n + 1) - k).natAbs) ∧ ¬ (((2 : ℤ) ^ (n + 1) - k).natAbs).Prime)

theorem main : Dickson → ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, Good n k := by
  sorry

end OMA.S_oeis_a198291
