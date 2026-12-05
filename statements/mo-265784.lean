import Mathlib

/-!
# Additive basis of subexponential growth

Source: https://mathoverflow.net/questions/265784
Credit: @xor2k

The question (MathOverflow 265784) reads, in part:
  My question is about sets with intermediate/sub-exponential growth. Namely, is
  $C = \{ \lfloor n^{\log n} \rfloor | n \in \mathbb{N} \}$ an additive basis?

What is stated: the answer yes, in the weakest usual sense of additive basis: there is an `h`
such that every sufficiently large natural number is a sum of at most `h` elements of `C`
(repetitions allowed). This is implied by every stronger usual meaning (every natural number,
or every positive integer, a sum of exactly `h` or of at most `h` elements), so a negative
answer here is a negative answer for all of them. The remarks of the post on Waring's problem
and on the powers `k^n` are background and are not stated.

Conventions:
* `log` is the natural logarithm `Real.log`, and `C` is the set of the values
  `⌊n ^ log n⌋` (real power, natural floor) for natural numbers `n ≥ 1` (for `n = 0` the
  logarithm is undefined; Lean would give the value `1`, which is already `⌊1 ^ log 1⌋`).
* A sum of at most `h` elements of `C` is the sum of a list of length at most `h` whose
  entries all lie in `C`.
-/

namespace OMA.S_mo_265784

/-- The set `C = {⌊n ^ log n⌋ : n ≥ 1}`. -/
def C : Set ℕ := {m | ∃ n : ℕ, 1 ≤ n ∧ m = ⌊(n : ℝ) ^ Real.log n⌋₊}

/-- `C` is an additive basis: for some `h`, every sufficiently large natural number is a sum of
at most `h` elements of `C`. -/
theorem main :
    ∃ h N₀ : ℕ, ∀ m : ℕ, N₀ ≤ m →
      ∃ l : List ℕ, l.length ≤ h ∧ (∀ x ∈ l, x ∈ C) ∧ l.sum = m := by
  sorry

end OMA.S_mo_265784
