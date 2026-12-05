import Mathlib

/-!
# A110037: Signed version of A090678 and congruent to A088567 mod 2.

Source: https://oeis.org/A110037
Credit: @Mapika (AI-assisted: Claude Code, model claude-opus-5-5).

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

## The conjecture

OEIS A110037, offset 0, FORMULA line (Alan Michael Gómez Calderón, Aug 19 2025):

> Conjecture: a(n) = A073089(n) - A073089(n+1) for n >= 2.

## Modelling choices

* A110037 is defined by its COMMENTS line `a(n) = (-1)^[n/2]*A090678(n) = A088567(n) mod 2`,
  where A090678(n) = A088567(n) mod 2 (NAME of A090678); that is,
  `a(n) = (-1)^floor(n/2) * (A088567(n) mod 2)`, with `A088567(n) mod 2 ∈ {0, 1}`.
* A088567 (number of non-squashing partitions of n into distinct parts) is given by the
  recurrence of its FORMULA line (Sloane and Sellers):
  `a(0)=1, a(1)=1; and for m >= 1, a(2m) = a(2m-1) + a(m) - 1, a(2m+1) = a(2m) + 1`.
  (All terms are positive, so the natural-number subtraction is exact.)
* A073089 (offset 1) is given by the recurrence of its FORMULA line:
  `a(1) = a(4n+2) = a(8n+7) = a(16n+13) = 0, a(4n) = a(8n+3) = a(16n+5) = 1,
  a(8n+1) = a(4n+1)` (for n >= 1 in the last rule; the residues listed cover every index
  >= 2). The value at the unused index 0 is set to 0.
* These definitions reproduce the DATA lines of A110037 (`1, 1, -1, 0, 0, 1, 0, -1, 0, 1, ...`)
  and of A073089 (`0, 0, 1, 1, 1, 0, 0, 1, 1, 0, ...`).
* The identity is stated in `ℤ` for every `n ≥ 2`, as in the source.
-/

namespace OMA.S_oeis_a110037

/-- A088567 via its recurrence: `c 0 = c 1 = 1`, `c (2m) = c (2m-1) + c m - 1`,
`c (2m+1) = c (2m) + 1` for `m ≥ 1`. -/
def c : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => if (n + 2) % 2 = 0 then c (n + 1) + c ((n + 2) / 2) - 1 else c (n + 1) + 1
termination_by n => n
decreasing_by all_goals omega

/-- A110037: `a(n) = (-1)^floor(n/2) * (A088567(n) mod 2)`. -/
def a (n : ℕ) : ℤ := (-1) ^ (n / 2) * ((c n % 2 : ℕ) : ℤ)

/-- A073089 (offset 1) via its recurrence; the index 0 is unused and given the value 0. -/
def t (n : ℕ) : ℕ :=
  if h1 : n ≤ 1 then 0
  else if h2 : n % 4 = 2 then 0
  else if n % 4 = 0 then 1
  else if n % 8 = 7 then 0
  else if n % 8 = 3 then 1
  else if n % 16 = 13 then 0
  else if n % 16 = 5 then 1
  else t (n / 2 + 1)
termination_by n
decreasing_by omega

/-- Gómez Calderón's conjecture (Aug 19 2025): `a(n) = A073089(n) - A073089(n+1)` for
`n ≥ 2`. -/
theorem main : ∀ n : ℕ, 2 ≤ n → a n = (t n : ℤ) - (t (n + 1) : ℤ) := by
  sorry

end OMA.S_oeis_a110037
