import Mathlib

/-!
# A hook-content identity

For a hook partition `λ` of size `d` with arm `a` and leg `l` (`a + l + 1 = d`, height `ht = l + 1`),
the contents of the boxes are `0, 1, ..., a` (corner and arm) and `-1, ..., -l` (leg), and
`dim λ = d! / (d · a! · l!)` by the hook length formula. The question asks whether
`∑_λ (1/|λ|!) (-1)^(ht(λ)-1) dim λ ∏_{□ ∈ λ} 1/(1 - c(□) h)`, summed over the `d` hooks of size `d`,
equals `(2d-2)!/(d-1)! · h^(d-1) · ∏_{i=1}^{d-1} 1/((1+ih)(1-ih))`.

Reading note: checked with exact rational arithmetic for `d = 2, ..., 6`, the left-hand side as
written equals the displayed right-hand side divided by `d!` (e.g. `d = 2`: left side `h/(1-h^2)`,
right side `2h/(1-h^2)`), i.e. the right side with the Catalan number `(2d-2)!/((d-1)! d!)`.
This file formalizes that corrected identity (`hookSum d h * d! = ` the displayed right-hand side)
only for the special cases `d = 2, 3, 4, 5`, for rational `h` with `d * |h| < 1` (so that no
denominator vanishes). The general `d` is NOT formalized; `dim λ` is taken from the hook length formula.

Source: https://mathoverflow.net/questions/278005

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_278005

open Nat in
/-- Sum over the hooks of size `d` (leg length `l = 0, ..., d-1`, arm length `d-1-l`). -/
noncomputable def hookSum (d : ℕ) (h : ℚ) : ℚ :=
  ∑ l ∈ Finset.range d,
    (1 / (d ! : ℚ)) * (-1) ^ l * ((d ! : ℚ) / (d * ((d - 1 - l) ! * l !))) *
      (∏ i ∈ Finset.range (d - l), 1 / (1 - (i : ℚ) * h)) *
      (∏ i ∈ Finset.Icc 1 l, 1 / (1 + (i : ℚ) * h))

open Nat in
/-- The displayed right-hand side of the question. -/
noncomputable def rhs (d : ℕ) (h : ℚ) : ℚ :=
  ((2 * d - 2) ! : ℚ) / ((d - 1) ! : ℚ) * h ^ (d - 1) *
    ∏ i ∈ Finset.Icc 1 (d - 1), 1 / ((1 + (i : ℚ) * h) * (1 - (i : ℚ) * h))

open Nat in
theorem main : ∀ d ∈ ({2, 3, 4, 5} : Finset ℕ), ∀ h : ℚ, (d : ℚ) * |h| < 1 →
    hookSum d h * (d ! : ℚ) = rhs d h := by sorry

end OMA.S_mo_278005
