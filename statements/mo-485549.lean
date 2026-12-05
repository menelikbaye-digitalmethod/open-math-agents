import Mathlib

/-!
# The number 0.7 07 077 0777 ... is not normal in base 10^n

Source: https://mathoverflow.net/questions/485549
Credit: @zarnab222-dev

The question considers the number 0.7 07 077 0777 ... and states: This number is clearly not
normal in bases 10^n for all integers n >= 1. This file states exactly that. The decimal digits
are a 0 = 7 and then blocks 0 7...7 with k - 1 sevens for k = 2, 3, ...; so the digit at
position j (counted from 0 after the decimal point) is 0 when j = k (k - 1) / 2 for some k >= 2
and 7 otherwise. The number is the sum of digit j / 10^(j+1). The base b digit at position i
is floor(x b^(i+1)) mod b, and normality in base b (Borel) means that for every length k and
every word w of k base b digits, the proportion of positions i < N at which w occurs (overlaps
allowed) tends to b^(-k).
-/

namespace OMA.S_mo_485549

/-- Decimal digit number `j` (from `0`) of `0.7 07 077 0777 ...`. -/
def dig (j : ℕ) : ℕ :=
  if ∃ k : Fin (j + 2), 2 ≤ (k : ℕ) ∧ j = (k : ℕ) * ((k : ℕ) - 1) / 2 then 0 else 7

/-- The number `0.7 07 077 0777 ...`. -/
noncomputable def x : ℝ := ∑' j : ℕ, (dig j : ℝ) / 10 ^ (j + 1)

/-- Base `b` digit number `i` (from `0`, after the point) of a nonnegative real `y`. -/
noncomputable def digit (b : ℕ) (y : ℝ) (i : ℕ) : ℕ := (⌊y * (b : ℝ) ^ (i + 1)⌋).toNat % b

/-- Normality in base `b`: every word of `k` digits occurs with frequency `b ^ (-k)`. -/
def IsNormalIn (b : ℕ) (y : ℝ) : Prop :=
  ∀ (k : ℕ) (w : Fin k → ℕ), (∀ t, w t < b) →
    Filter.Tendsto
      (fun N : ℕ => (((Finset.range N).filter fun i => ∀ t : Fin k, digit b y (i + t) = w t).card
        : ℝ) / N)
      Filter.atTop (nhds (1 / (b : ℝ) ^ k))

theorem main : ∀ n : ℕ, 1 ≤ n → ¬ IsNormalIn (10 ^ n) x := by
  sorry

end OMA.S_mo_485549
