import Mathlib

/-!
# The maximum of `x^n + x^(-n)` in `F_p`

For a prime `p` and `x` in `F_p = {0, 1, ..., p - 1}` the question defines `f_p(x)` to be the maximum
element (as an integer in `{0, ..., p - 1}`) of the set `{x^n + x^(-n) : n in Z}` and gives the example
`p = 17`, `x = 2`: the set is `{2, 11, 0, 6, 15}` and `f_17(2) = 15`.

Formalized here: only this explicitly computed example (the set of values and the value `f_17(2)`),
not the question about efficient computation of `f_p(x)` for large `p` or bounds for special `x`.
Since `2` has multiplicative order `8` in `F_17`, the exponents `n < 17` realize every
integer exponent `n`; negative exponents are covered by writing `x^(-n)` as `(x⁻¹)^n`.

Source: https://mathoverflow.net/questions/221702

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_221702

/-- The set of values `x^n + x^(-n)` in `F_p`, as integers in `{0, ..., p-1}`, over all exponents `n`
(it suffices to take `n < p - 1`, a multiple of the order of `x`; we use `n < p`). -/
def valueSet (p : ℕ) [NeZero p] (x : ZMod p) : Finset ℕ :=
  (Finset.range p).image (fun n => (x ^ n + (x⁻¹) ^ n).val)

/-- `f_p(x)`: the maximum element of the value set. -/
def fp (p : ℕ) [NeZero p] (x : ZMod p) : ℕ := (valueSet p x).sup id

theorem main : valueSet 17 (2 : ZMod 17) = {2, 11, 0, 6, 15} ∧ fp 17 (2 : ZMod 17) = 15 := by
  sorry

end OMA.S_mo_221702
