import Mathlib

/-!
# How big is the sum of smallest multinomial coefficients?

Source: https://mathoverflow.net/questions/37582
Credit: @zarnab222-dev

For d-tuples (c_1, ..., c_d) of nonnegative integers with sum n the source sets v = n!/(c_1! ... c_d!),
s(B) = sum of the values v with v < B, and states that, with B = n!/(c_1! ... c_d!) for some tuple and
C = max of all values, for even n and d = 2 it is known that s(B) < (B/C) 2^n.
This states that inequality for d = 2 and every even n <= 60 only, for every tuple (c_1, c_2) with
c_1 + c_2 = n. Conventions: a tuple is given by c_1 in [0, n] with c_2 = n - c_1; v is the natural
number n!/(c_1! (n - c_1)!) (the division is exact); C is the largest value over all tuples; the
inequality is between rational numbers.
-/

namespace OMA.S_mo_37582

/-- The multinomial coefficient n!/(c_1! c_2!) of the pair (c_1, c_2) = (j, n - j). -/
def v (n j : ℕ) : ℕ := n.factorial / (j.factorial * (n - j).factorial)

/-- s(B): the sum of the values v over all pairs whose value is smaller than B. -/
def s (n B : ℕ) : ℕ := ∑ j ∈ (Finset.range (n + 1)).filter (fun j => v n j < B), v n j

/-- C: the largest value over all pairs. -/
def Cmax (n : ℕ) : ℕ := (Finset.range (n + 1)).sup (v n)

theorem main : ∀ n ∈ Finset.range 61, Even n → ∀ j ∈ Finset.range (n + 1),
    (s n (v n j) : ℚ) < (v n j : ℚ) / (Cmax n) * 2 ^ n := by
  sorry

end OMA.S_mo_37582
