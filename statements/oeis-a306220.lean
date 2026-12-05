import Mathlib

/-!
# A306220: smallest prime `p` such that `Kronecker(-n,p) = -1`

Source: https://oeis.org/A306220
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A306220(n) (offset 1) is the smallest prime `p` such that `Kronecker(-n,p) = -1`:
3, 5, 2, 3, 2, 13, 3, 5, 7, 3, 2, 5, 2, 11, 7, 3, ...

Conjecture (OEIS comment): `lim sup log(a(n))/log(n) = 0`. (For example, it seems that
`log(a(n))/log(n) < 0.5` for all `n > 1364`.)

Formalization notes:
* For an odd prime `p` the Kronecker symbol `(a/p)` is the Legendre symbol (`jacobiSym`). For
  `p = 2` it is 0 if `a` is even, 1 if `a == 1, 7 (mod 8)` and -1 if `a == 3, 5 (mod 8)`; this
  agrees with the formula of the entry, `a(n) = 2` if and only if `n == 3, 5 (mod 8)`.
* Since `a(n) >= 2`, the quotient `log(a(n))/log(n)` is positive for `n >= 2`, so its upper
  limit is 0 exactly when the quotient tends to 0; the statement is written as this limit.
-/

namespace OMA.S_oeis_a306220

/-- The Kronecker symbol `(a/p)` for a prime `p`. -/
def kron (a : ℤ) (p : ℕ) : ℤ :=
  if p = 2 then
    (if a % 2 = 0 then 0 else if a % 8 = 1 ∨ a % 8 = 7 then 1 else -1)
  else jacobiSym a p

/-- A306220(n): the smallest prime `p` with `(-n/p) = -1`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ kron (-(n : ℤ)) p = -1}

/-- `log(a(n))/log(n)` tends to 0. -/
theorem main :
    Filter.Tendsto (fun n : ℕ => Real.log (a n : ℝ) / Real.log (n : ℝ)) Filter.atTop
      (nhds 0) := by
  sorry

end OMA.S_oeis_a306220
