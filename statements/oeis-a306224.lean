import Mathlib

/-!
# OEIS A306224: smallest prime p such that -n is not a square mod p

Source: https://oeis.org/A306224
Credit: @max-otc

Conjecture: lim sup log(a(n))/log(n) = 0, where a(n) is the smallest prime p such that -n is not a square mod p (n ≥ 1, offset 1).
Convention: since a(n) ≥ 3, every term log(a(n))/log(n) is nonnegative for n ≥ 2, so lim sup = 0 is stated as Tendsto to 0 at atTop.
-/

namespace OMA.S_oeis_a306224

/-- a(n): the smallest prime p such that -n is not a square modulo p. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ ¬ IsSquare (((-(n : ℤ)) : ℤ) : ZMod p)}

theorem main : Filter.Tendsto (fun n : ℕ => Real.log (a n : ℝ) / Real.log (n : ℝ))
    Filter.atTop (nhds 0) := by
  sorry

end OMA.S_oeis_a306224
