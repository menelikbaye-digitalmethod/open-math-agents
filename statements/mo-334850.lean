import Mathlib

/-!
# Complementary Bell numbers B(24n+14)

Source: https://mathoverflow.net/questions/334850
Credit: @zarnab222-dev

The source defines the complementary Bell numbers B(n) = sum_{k=0}^n (-1)^k S(n,k) (S the Stirling numbers of
the second kind) and states: for a positive integer m, the maximum of nu_2(B(24i+14)) over 1 <= i <= 2^m - 1
is attained at exactly one element y_m, and B(24 2^m + 24 y_m + 14) = B(24 y_m + 14) + 2^(m+5) (mod 2^(m+6)).
This states both assertions (unique maximiser and congruence) for m = 1, 2, 3.
Conventions: nu_2 is `padicValInt 2`; Stirling numbers are Mathlib's `Nat.stirlingSecond`.
-/

namespace OMA.S_mo_334850

/-- The complementary Bell number: the alternating sum of the Stirling numbers of the second kind. -/
def Bpm (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (Nat.stirlingSecond n k : ℤ)

theorem main : ∀ m ∈ ({1, 2, 3} : Finset ℕ), ∃ y ∈ Finset.Icc 1 (2 ^ m - 1),
    (∀ i ∈ Finset.Icc 1 (2 ^ m - 1), i ≠ y →
      padicValInt 2 (Bpm (24 * i + 14)) < padicValInt 2 (Bpm (24 * y + 14))) ∧
    Bpm (24 * 2 ^ m + 24 * y + 14) ≡ Bpm (24 * y + 14) + 2 ^ (m + 5) [ZMOD 2 ^ (m + 6)] := by
  sorry

end OMA.S_mo_334850
