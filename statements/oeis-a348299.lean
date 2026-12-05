import Mathlib

/-!
# A348299: Indices of 0 in A348295: numbers m such that Sum_{k=1..m} (-1)^(floor(k*(sqrt(2)-1))) = Sum_{k=1..m} (-1)^A097508(k) = 0.

Source: https://oeis.org/A348299
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A348299 (Jianing Song, Oct 10 2021): Conjecture:
sequence is infinite. Conjecture: all terms are divisible by 4.

Conventions:
* The sequence has offset 1 (data 0, 4, 24, 28, 140, 144, 164, 168, 816, 820, 840, 844, ...).
* The partial sum is the helper `P m`, an integer; floor(k*(sqrt(2)-1)) is the natural-number
  floor `Nat.floor` of a nonnegative real number. The terms are the m >= 0 with P(m) = 0. Both
  conjectures are stated, as a conjunction.
-/

namespace OMA.S_oeis_a348299

/-- P(m) = Sum_{k=1..m} (-1)^floor(k*(sqrt(2)-1)). -/
noncomputable def P (m : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 m, (-1) ^ (Nat.floor ((k : ℝ) * (Real.sqrt 2 - 1)))

/-- The conjecture recorded in A348299. -/
theorem main : Set.Infinite {m : ℕ | P m = 0} ∧ ∀ m : ℕ, P m = 0 → 4 ∣ m := by
  sorry

end OMA.S_oeis_a348299
