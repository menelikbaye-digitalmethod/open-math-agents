import Mathlib

/-!
# OEIS A254311: A254312 is a permutation of A254311

Source: https://oeis.org/A254311

Credit: @max-otc

Claim: the entries A(n,k) (n,k ≥ 1) of the array A254312 are pairwise distinct and form exactly the set
A254311 = {m ≥ 1 : m < S(m)}, with S as in A257480. This is equivalent to the antidiagonal reading
of A254312 being a permutation of A254311.
Conventions: n, k ≥ 1. v is the 2-adic valuation (padicValNat 2). In S, (3/2)^v * t is computed as 3^v * (t / 2^v).
a(n) = floor(n*log 3 / log(3/2)) is computed with real logarithms.
Array entries are computed in ℤ.
-/

namespace OMA.S_oeis_a254311

/-- F(x) = (3x+1) / 2^v(3x+1). -/
def F (x : ℕ) : ℕ := (3 * x + 1) / 2 ^ padicValNat 2 (3 * x + 1)

/-- S(n) = (3 + (3/2)^v(1+F(4n-3)) * (1+F(4n-3))) / 6 (A257480). -/
def S (n : ℕ) : ℕ :=
  (3 + 3 ^ padicValNat 2 (1 + F (4 * n - 3)) *
    ((1 + F (4 * n - 3)) / 2 ^ padicValNat 2 (1 + F (4 * n - 3)))) / 6

/-- Membership in A254311: m ≥ 1 and m < S(m). -/
abbrev P (m : ℕ) : Prop := 1 ≤ m ∧ m < S m

/-- The Beatty sequence A117630: floor(n * log 3 / log (3/2)). -/
noncomputable def a (n : ℕ) : ℕ := ⌊(n : ℝ) * Real.log 3 / Real.log (3 / 2)⌋₊

/-- The array A254312: A(n,k). -/
noncomputable def A (n k : ℕ) : ℤ :=
  (2 ^ a n * (6 * (k : ℤ) - (3 - (-1) ^ a n) * (1 - (-1) ^ n) / 2) - 2 ^ n + 4) / 6

theorem main :
    (∀ p q : ℕ × ℕ, 1 ≤ p.1 → 1 ≤ p.2 → 1 ≤ q.1 → 1 ≤ q.2 →
      A p.1 p.2 = A q.1 q.2 → p = q) ∧
    {x : ℤ | ∃ n k : ℕ, 1 ≤ n ∧ 1 ≤ k ∧ A n k = x} =
      {x : ℤ | ∃ m : ℕ, P m ∧ x = (m : ℤ)} := by
  sorry

end OMA.S_oeis_a254311
