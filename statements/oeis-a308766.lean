import Mathlib

/-!
# OEIS A308766: Sparse rulers whose minimal number of marks exceeds round(sqrt(9 + 12k)/2)

Source: https://oeis.org/A308766
Credit: Sudharsan Rajendiran

A308766 lists the numbers `k` such that the minimal number of marks of a length-`k` sparse ruler
is `round(sqrt(9 + 12k)/2) + 1`; for the other lengths in the range `1..213` the minimal number of
marks is `round(sqrt(9 + 12k)/2)`. The entry conjectures that the minimal number of marks of a
length-`k` sparse ruler minus `round(sqrt(9 + 12k)/2)` is always `0` or `1`. We state this for
every length `k ≥ 1`.

Conventions: the minimal number of marks of a length-`k` sparse ruler is A046693(k), the least size
of a set `S ⊆ {0, ..., k}` such that every `d ∈ {0, ..., k}` is a difference `i - j` of elements of
`S`. Rounding follows the Mathematica convention used for the entry (`Round`, ties to the even
integer): ties occur when `9 + 12k` is an odd square, for example at `k = 6, 18, 36, 90, 168`,
and the entry's data (`6`, `36`, `90`, `168` are not terms) agree with ties-to-even, not with
rounding ties upward. `rnd` implements this rounding on `ℝ`.
-/

namespace OMA.S_oeis_a308766

/-- The minimal number of marks of a sparse ruler of length `k` (A046693). -/
noncomputable def marks (k : ℕ) : ℕ :=
  sInf {c : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.range (k + 1) ∧ S.card = c ∧
    ∀ d, d ≤ k → ∃ i ∈ S, ∃ j ∈ S, i = j + d}

/-- Rounding to the nearest integer, ties to the even integer (Mathematica `Round`). -/
noncomputable def rnd (x : ℝ) : ℤ :=
  if Int.fract x = 1 / 2 then (if Even ⌊x⌋ then ⌊x⌋ else ⌊x⌋ + 1) else round x

theorem main : ∀ k : ℕ, 1 ≤ k →
    ((marks k : ℤ) = rnd (Real.sqrt (9 + 12 * (k : ℝ)) / 2) ∨
      (marks k : ℤ) = rnd (Real.sqrt (9 + 12 * (k : ℝ)) / 2) + 1) := by
  sorry

end OMA.S_oeis_a308766
