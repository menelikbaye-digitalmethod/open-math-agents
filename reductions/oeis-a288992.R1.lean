import OMAStatements.S_oeis_a288992

/-!
# A288992 split into the band (proved) and the existence of the limit (open)

A288991 is built by the pair map 00 -> 0010, 01 -> 001, 10 -> 000. Every block has letters 0/1,
starts with 0, and has no two adjacent 1s, so among any two consecutive positions there is a 0:
`n ≤ 2 a(n)` and `a(n) ≤ 2 n`. Hence `1/2 ≤ a(n)/n ≤ 2`, which gives `-1 < m - a(n)/n < 1` for
every `m` in `[1.28, 1.29)` (H1, proved in the accompanying step). H2, the open remainder, is
Kimberling's conjecture that `a(n)/n` converges to a limit in `[1.28, 1.29)`. The pair map reads its
own output in non-aligned pairs (blocks of odd length), so, as for Kolakoski-type sequences, no
finite substitution coding is known.
-/
namespace OMA.R_oeis_a288992_R1
open OMA.S_oeis_a288992

/-- Proved part: the band holds for every `m` in the stated range. -/
def H1 : Prop := ∀ m : ℝ, 1.28 ≤ m → m < 1.29 → ∀ n : ℕ, 1 ≤ n →
  -1 < m - (a n : ℝ) / n ∧ m - (a n : ℝ) / n < 1

/-- Open part: `a(n)/n` converges to some `m` with `1.28 ≤ m < 1.29`. -/
def H2 : Prop := ∃ m : ℝ, 1.28 ≤ m ∧ m < 1.29 ∧
  Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop (nhds m)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a288992.main := by
  rintro h1 ⟨m, hm1, hm2, ht⟩
  exact ⟨m, hm1, hm2, ht, h1 m hm1 hm2⟩

end OMA.R_oeis_a288992_R1

