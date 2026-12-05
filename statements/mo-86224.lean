import Mathlib

/-!
# Integer points in dilations of a disk of volume one

For a positive integer `n` let `i(D,n)` be the number of integer points `(x, y)` in the disk
`x^2 + y^2 <= n^2 / pi` (area one, dilated by `n`), equivalently `pi * (x^2 + y^2) <= n^2`.
The question remarks that `i(D,n) = n^2` happens, for `n <= 500`, exactly for
`n = 1, 3, 9, 11, 35, 45, 57, 61, 109, 155, 159, 227, 275, 365, 379, 383, 471, 481`.

This formalizes the stated list for the initial range `1 <= n <= 40` only (the members of
the list up to `40` are `1, 3, 9, 11, 35`); the range up to `500` and the
remaining parts of the question (polynomiality, rationality of the generating function,
infinitely many `n`) are not formalized. The integer points are enumerated as
`(a - n, b - n)` with `0 <= a, b <= 2 n`, which contains every point of the disk because
`x^2 <= n^2 / pi < n^2` forces `|x| <= n`.

Source: https://mathoverflow.net/questions/86224

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_86224

open Classical in
/-- Number of integer points `(a - n, b - n)`, `0 <= a, b <= 2n`, with `pi * (x^2 + y^2) <= n^2`. -/
noncomputable def pts (n : ℕ) : ℕ :=
  ((Finset.range (2 * n + 1) ×ˢ Finset.range (2 * n + 1)).filter
    (fun p : ℕ × ℕ => Real.pi * (((p.1 : ℤ) - n) ^ 2 + ((p.2 : ℤ) - n) ^ 2 : ℤ) ≤ (n : ℝ) ^ 2)).card

theorem main : ∀ n : ℕ, 1 ≤ n → n ≤ 40 →
    (pts n = n ^ 2 ↔ n ∈ [1, 3, 9, 11, 35]) := by sorry

end OMA.S_mo_86224
