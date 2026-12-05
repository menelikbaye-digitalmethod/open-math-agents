import Mathlib

/-!
# OEIS A092878: the smallest number in each class of the iterated phi function is odd

Source: https://oeis.org/A092878
Credit: Sudharsan Rajendiran

A092878 counts the initial odd numbers in class `n` of the iterated phi function. Class `n`, for
`n > 0`, contains all numbers `k` such that `n` iterations of the Euler phi function applied to `k`
yield 2 (class 0 contains only 1 and 2). The entry records the conjecture that the smallest number
in class `n` is always odd; we state it for every `n ≥ 1`.

Conventions: `Nat.totient^[n] k = 2` means `n` iterations of phi applied to `k` give `2`; since
`phi 2 = 1` and `phi 1 = 1`, this happens for exactly one `n` per `k ≥ 3`, so the classes are
well defined. The smallest element is `sInf` of the class (each class with `n ≥ 1` is nonempty,
e.g. it contains `3^n`).
-/

namespace OMA.S_oeis_a092878

/-- Class `n` of the iterated phi function (for `n ≥ 1`). -/
def phiClass (n : ℕ) : Set ℕ := {k | Nat.totient^[n] k = 2}

theorem main : ∀ n : ℕ, 1 ≤ n → Odd (sInf (phiClass n)) := by
  sorry

end OMA.S_oeis_a092878
