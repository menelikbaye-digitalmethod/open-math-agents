import Mathlib

/-!
# OEIS A261690: Shevelev's "(n-1)/3-conjecture"

Source: https://oeis.org/A261690
Credit: @lightsmite

A261690: a(1) = 1; for n > 1, a(n) is the smallest number not already present which is entailed by
the rules (i) k present ⇒ 3k+1 present; (ii) 2k present ⇒ k present.
In a comment of the entry, Vladimir Shevelev (Aug 2015) states the following conjecture, which he
calls the (n-1)/3-conjecture: "Let n be any number not divisible by 3. If n ≡ 1 (mod 3) and
(n-1)/3 is not divisible by 3, then set n_1 = (n-1)/3. Otherwise set n_1 = 2n. Conjecture. There
exists an iteration n_m = 1." Example from the entry:
19 → 38 → 76 → 25 → 8 → 16 → 5 → 10 → 20 → 40 → 13 → 4 → 1.

Formalization notes: `step n` is the map n ↦ n_1 above (`/` is ℕ division, exact when
n ≡ 1 (mod 3)). The map sends numbers not divisible by 3 to numbers not divisible by 3. The
conjecture says that for every natural number n with `¬ 3 ∣ n` (this excludes 0) some iterate
`step^[m] n` equals 1 (m = 0 is allowed, covering n = 1). The definition reproduces the example
trajectory of 19 (checked numerically; all n ≤ 200000 not divisible by 3 reach 1).
-/

namespace OMA.S_oeis_a261690

/-- One step of the (n-1)/3-iteration: `(n-1)/3` if `n ≡ 1 (mod 3)` and `(n-1)/3` is not divisible
by 3, otherwise `2n`. -/
def step (n : ℕ) : ℕ :=
  if n % 3 = 1 ∧ ¬ 3 ∣ (n - 1) / 3 then (n - 1) / 3 else 2 * n

theorem main : ∀ n : ℕ, ¬ 3 ∣ n → ∃ m : ℕ, step^[m] n = 1 := by
  sorry

end OMA.S_oeis_a261690
