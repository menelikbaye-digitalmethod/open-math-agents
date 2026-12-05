import Mathlib

/-!
# A192229: terms starting with 11 are prime

Source: https://oeis.org/A192229

Credit: @max-otc

Claim: A192229 lists the indices of records in A087669. The conjecture is that the terms starting with 11 are all prime.
Conventions: A087669 has offset 1, and a n is the least m such that b n m is an integer, where b n 0 = (2n+1)/n and b n (k+1) = b n k * floor (b n k). A record index n ≥ 1 is one where a n > a j for all 1 ≤ j < n. Since 11 is the 6th term, 'the terms starting with 11' means every record index n ≥ 11.
-/

namespace OMA.S_oeis_a192229

/-- The iteration b n k, with b n 0 = (2n+1)/n and b n (k+1) = b n k * floor (b n k). -/
def b (n : ℕ) : ℕ → ℚ
  | 0 => (2 * n + 1) / n
  | k + 1 => b n k * (⌊b n k⌋ : ℤ)

/-- A087669: the smallest index m such that b n m is an integer. -/
noncomputable def a (n : ℕ) : ℕ := sInf {m : ℕ | ∃ z : ℤ, b n m = z}

/-- n is a record index of A087669 (offset 1): a n exceeds all earlier terms. -/
def IsRecord (n : ℕ) : Prop := 1 ≤ n ∧ ∀ j, 1 ≤ j → j < n → a j < a n

theorem main : ∀ n : ℕ, 11 ≤ n → IsRecord n → n.Prime := by
  sorry

end OMA.S_oeis_a192229
