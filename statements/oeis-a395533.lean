import Mathlib

/-!
# OEIS A395533: first run of exactly n consecutive SRS with an odd number of parts

Source: https://oeis.org/A395533
Credit: Sudharsan Rajendiran

A395533(n) (offset 1) is the first k such that the symmetric representations of sigma SRS(i),
i = k .. k + n - 1, each have an odd number of parts (so they have center parts), while SRS(k-1)
and SRS(k+n) each have an even number of parts; equivalently (Sean A. Irvine) the index of the first
occurrence of exactly n consecutive odd numbers in A237271 (number of parts of SRS(n)).
Data: 4, 1, 48, 322, 1517, 3476, 45998, ... Hartmut F. W. Hoft conjectured: a(n) is increasing for
n > 1. We state a(n) < a(n+1) for all n >= 2.

Conventions. The widths of SRS(n) are taken from A249223 (alternating partial sums of row n of
A237048, of length rowLen n = floor((sqrt(8n+1) - 1)/2)), as in our A342594 statement. The number of
parts A237271(n) is 2 r - c, where r is the number of maximal runs of nonzero widths in the left half
and c = 1 if the width at the diagonal (k = rowLen n) is nonzero (the central run is joined to its
mirror image), else c = 0; this reproduces all listed terms of A237271 and the data above.
For k = 1 there is no SRS(0), so only the right neighbor condition applies (this gives a(2) = 1, as
in the entry). a(n) is the infimum of the admissible k (0 if there is none), so the statement also
asserts that these terms exist.
-/

namespace OMA.S_oeis_a395533

/-- The length of row `n` of A237048 and A249223. -/
def rowLen (n : ℕ) : ℕ := (Nat.sqrt (8 * n + 1) - 1) / 2

/-- A237048(n, j). -/
def A237048 (n j : ℕ) : ℤ :=
  if j % 2 = 1 then (if j ∣ n then 1 else 0) else (if j ∣ n - j / 2 then 1 else 0)

/-- A249223(n, k): the width of SRS(n) at position k (alternating partial sum of A237048). -/
def T (n k : ℕ) : ℤ := ∑ j ∈ Finset.Icc 1 k, (-1) ^ (j + 1) * A237048 n j

/-- The number of maximal runs of nonzero widths in the left half of SRS(n). -/
def runs (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (rowLen n)).filter (fun k => T n k ≠ 0 ∧ (k = 1 ∨ T n (k - 1) = 0))).card

/-- A237271(n): the number of parts of SRS(n). -/
def parts (n : ℕ) : ℕ := 2 * runs n - (if T n (rowLen n) ≠ 0 then 1 else 0)

/-- k starts a run of exactly n consecutive SRS with an odd number of parts. -/
def IsStart (n k : ℕ) : Prop :=
  1 ≤ k ∧ (∀ i < n, Odd (parts (k + i))) ∧ (k = 1 ∨ Even (parts (k - 1))) ∧ Even (parts (k + n))

/-- A395533(n): the least such k. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | IsStart n k}

theorem main : ∀ n : ℕ, 2 ≤ n → a n < a (n + 1) := by
  sorry

end OMA.S_oeis_a395533
