import Mathlib

/-!
# OEIS A235063: continued fraction of Sum 1/2^(2^i+1)

Source: https://oeis.org/A235063
Credit: Sudharsan Rajendiran

A235063 lists the partial quotients of the continued fraction of the constant
`x = 1/2^2 + 1/2^3 + 1/2^5 + 1/2^9 + ... = Sum_{i >= 0} 1/2^(2^i+1) = 0.40821075451...`,
which is half of the constant in A007400. Ralf Stephan conjectured (Jan 2014) the recurrence
`a(8n) = 1`, `a(8n+4) = a(16n+14) = a(32n+26) = 2`, `a(16n+6) = a(32n+10) = 3`, `a(8n+3) = 4`,
`a(8n+7) = a(16n+5) = a(32n+9) = 8`, `a(16n+13) = a(32n+25) = 12`, `a(8n+1) = a(4n+1)`,
`a(8n+2) = a(4n+2)`, starting `2, 2, 4`.

Formalization conventions.
* The name writes the sum from `i = 1`, but the decimal value `0.40821...`, the example and the
  PARI program all use the sum from `i = 0`; we use the sum from `i = 0`.
* The continued fraction `x = [c 0; c 1, c 2, ...]` is computed by the usual algorithm: `r 0 = x`,
  `r (i+1) = 1 / fract (r i)`, `c i = floor (r i)`, so `c 0 = 0` and `c 1, c 2, c 3, ... =
  2, 2, 4, 2, 8, 3, ...` are the listed data terms, i.e. A235063(m) = `c (m+1)`.
* The recurrence holds with the indexing of the PARI program of the entry, `contfrac(x)[n+1]`,
  whose term at `n` is `c n` (with `c 0 = 0` the integer part); with the data offset `0` it fails
  already at `a(3)`. We therefore state it for `c`: `c 1, c 2, c 3 = 2, 2, 4` and the recurrence for
  all `n >= 0`, except that `c (8n) = 1` is stated for `n >= 1` (as `c 0 = 0` is the integer part).
  We checked this against the first 389 partial quotients with exact rational arithmetic.
-/

namespace OMA.S_oeis_a235063

/-- The constant `Sum_{i >= 0} 1/2^(2^i+1)`. -/
noncomputable def x : ℝ := ∑' i : ℕ, (1 / 2 : ℝ) ^ (2 ^ i + 1)

/-- The complete quotients of the continued fraction of `x`. -/
noncomputable def r : ℕ → ℝ
  | 0 => x
  | i + 1 => (Int.fract (r i))⁻¹

/-- The partial quotients `c i = floor (r i)`; `c (m+1)` is A235063(m). -/
noncomputable def c (i : ℕ) : ℤ := ⌊r i⌋

theorem main :
    c 1 = 2 ∧ c 2 = 2 ∧ c 3 = 4 ∧
    ∀ n : ℕ,
      c (8 * (n + 1)) = 1 ∧
      c (8 * n + 4) = 2 ∧ c (16 * n + 14) = 2 ∧ c (32 * n + 26) = 2 ∧
      c (16 * n + 6) = 3 ∧ c (32 * n + 10) = 3 ∧
      c (8 * n + 3) = 4 ∧
      c (8 * n + 7) = 8 ∧ c (16 * n + 5) = 8 ∧ c (32 * n + 9) = 8 ∧
      c (16 * n + 13) = 12 ∧ c (32 * n + 25) = 12 ∧
      c (8 * n + 1) = c (4 * n + 1) ∧
      c (8 * n + 2) = c (4 * n + 2) := by
  sorry

end OMA.S_oeis_a235063
