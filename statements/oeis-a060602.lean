import Mathlib

/-!
# OEIS A060602: tilings of the zonotope Z(d+3, d), counted as signotopes

Source: https://oeis.org/A060602
`a(d)` is the number of tilings of the `d`-dimensional zonotope constructed from `d + 3` vectors,
`d ≥ 0`, terms 8, 24, 62, 148, 338, 752, 1646, ... The entry also describes `a(n)` as the number of
signotopes on `r + 2` elements of rank `r` (Manfred Scheucher, Feb 09 2022), here `r = n + 1`: a
signotope on `N` elements of rank `r` is a map `X` from the `r`-subsets of `{1, ..., N}` to
`{+, -}` such that for any `r + 1` indices `I = {i_0 < i_1 < ... < i_r}` the sequence
`X(I - i_0), X(I - i_1), ..., X(I - i_r)` changes its sign at most once (Felsner and Weil).
Conjectures (Colin Barker, Feb 20 2013): `a(n) = 2*(-3 + 7*2^n + (-1 + 2^n)*n)`, and the g.f. is
`-2*(4*x^3 - 11*x^2 + 12*x - 4) / ((x - 1)^2*(2*x - 1)^2)`. The entry adds that these conjectures
are correct by Proposition 7.1 of G. M. Ziegler, Higher Bruhat orders and cyclic hyperplane
arrangements, Topology 32 (1993) (Manfred Scheucher, Feb 09 2022); so this is a solved problem.

Conventions. Zonotopal tilings are not in Mathlib, so `a n` is defined by the entry's signotope
description with `N = n + 3` elements and rank `r = n + 1`: the ground set is `Fin (n + 3)` with
its usual order, `+` is `true` and `-` is `false`, and the sign changes of a sequence are the
adjacent pairs with different signs. This count gives 8, 24, 62, 148, 338, 752 for `n = 0..5`,
the listed terms (so it also fixes the entry's convention `a(0) = 8`). The closed form is stated
in `ℤ`. The g.f. is stated as an identity of formal power series over `ℚ`: the series
`∑ a(n) X^n` times `(X - 1)^2 (2X - 1)^2` is `-2(4X^3 - 11X^2 + 12X - 4)`. Both conjectures are
stated, as a conjunction.

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a060602

open PowerSeries

/-- The sign that `X`, defined on the `r`-subsets, gives to a finite set `s` (`false` when `s` is
not an `r`-subset; only `r`-subsets are ever evaluated below). -/
def signOf {N r : ℕ} (X : {s : Finset (Fin N) // s.card = r} → Bool) (s : Finset (Fin N)) :
    Bool :=
  if h : s.card = r then X ⟨s, h⟩ else false

/-- The number of sign changes of a sequence of signs: adjacent entries that differ. -/
def signChanges (l : List Bool) : ℕ :=
  ((l.zip l.tail).filter (fun p => p.1 ≠ p.2)).length

/-- `X` is a signotope of rank `r` on `N` elements: for every `(r+1)`-subset
`I = {i_0 < ... < i_r}`, the sequence `X(I - i_0), ..., X(I - i_r)` changes sign at most once. -/
def IsSignotope {N r : ℕ} (X : {s : Finset (Fin N) // s.card = r} → Bool) : Prop :=
  ∀ I : Finset (Fin N), I.card = r + 1 →
    signChanges (((List.finRange N).filter (fun i => i ∈ I)).map
      (fun i => signOf X (I.erase i))) ≤ 1

/-- A060602: the number of signotopes on `n + 3` elements of rank `n + 1`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {X : {s : Finset (Fin (n + 3)) // s.card = n + 1} → Bool // IsSignotope X}

theorem main :
    (∀ n : ℕ, (a n : ℤ) = 2 * (-3 + 7 * 2 ^ n + (-1 + 2 ^ n) * n)) ∧
      PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (2 * X - 1) ^ 2) =
        -2 * (4 * X ^ 3 - 11 * X ^ 2 + 12 * X - 4) := by
  sorry

end OMA.S_oeis_a060602
