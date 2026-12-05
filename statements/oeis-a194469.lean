import Mathlib

/-!
# A194469: Values of m for which sqrt(m) is curbed by 1/2; see Comments for "curbed by".

Source: https://oeis.org/A194469
Credit: @MBMMurad

From the entry: for real `r` and `0 < c < 1` let `s(n) = ∑_{k=1}^{n} (⟨c + k r⟩ - ⟨k r⟩)`, where `⟨ ⟩`
is the fractional part. "If s(n) >= 0 for every n >= 1, we say that r is curbed by c. For
r = sqrt(m), clearly r is curbed by 1/2 if m is a square. Conjecture: there are infinitely many
nonsquare m for which sqrt(m) is curbed by 1/2, and there are infinitely many m for which sqrt(m)
is not curbed by 1/2 (see A194470)."

Formalization notes:
* `s r c n` is the sum above with `Int.fract`, and `CurbedBy r c` is `∀ n ≥ 1, 0 ≤ s r c n`.
* `main` is the conjunction of the two halves of the conjecture.
* Reading check: since `⟨1/2 + x⟩ - ⟨x⟩` is `1/2` or `-1/2` according as `⟨x⟩ < 1/2` or not,
  `s(n)` can be computed exactly (from the parity of `⌊2 k √m⌋`). With `n ≤ 10^5` this gives exactly
  the 36 data terms 1, 2, 4, 5, 6, 9, 10, 12, 16, 17, 18, 20, ... of A194469 (the entry says its
  terms are themselves conjectured from finite checks).
-/

namespace OMA.S_oeis_a194469

/-- `s(n) = ∑_{k=1}^{n} (⟨c + k r⟩ - ⟨k r⟩)`. -/
noncomputable def s (r c : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (Int.fract (c + k * r) - Int.fract (k * r))

/-- `r` is curbed by `c`: `s(n) ≥ 0` for every `n ≥ 1`. -/
def CurbedBy (r c : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → 0 ≤ s r c n

/-- Infinitely many nonsquare `m` have `√m` curbed by `1/2`, and infinitely many `m` do not. -/
theorem main :
    {m : ℕ | ¬ IsSquare m ∧ CurbedBy (Real.sqrt m) (1 / 2)}.Infinite ∧
      {m : ℕ | ¬ CurbedBy (Real.sqrt m) (1 / 2)}.Infinite := by
  sorry

end OMA.S_oeis_a194469
