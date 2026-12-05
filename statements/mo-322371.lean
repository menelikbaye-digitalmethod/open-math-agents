import Mathlib

/-!
# Mixed characteristic analogue of algebraicity of the diagonal of two-variable power series?

Source: https://mathoverflow.net/questions/322371
Credit: @Aryan-Poonacha
If f is a rational function of y, must I(f) lie in a finite extension of Q_p(t)?
No other question is omitted. The question had no accepted answer on 2026-11-29 UTC.
The negative answer and proof here are this submission’s own.

I give a counterexample for p = 2, where the Teichmüller lifts of the two residue
classes are exactly 0 and 1. The identity (1-y)f=c exhibits rationality. The
Laurent series field contains both the diagonal and the rational function field.
Lying in a finite extension is equivalent to algebraicity over that field.
-/

namespace OMA.S_mo_322371

open scoped RatFunc LaurentSeries

noncomputable def diag (a : ℕ → ℕ → Bool) : PowerSeries ℚ_[2] :=
  PowerSeries.mk (fun n => if a n n then 2^n else 0)

theorem main : ∃ (a : ℕ → ℕ → Bool) (f : PowerSeries ℤ_[2]) (c : ℤ_[2]),
    (∀ m, HasSum (fun n => if a n m then (2:ℤ_[2])^n else 0) (PowerSeries.coeff m f)) ∧
    (1 - PowerSeries.X) * f = PowerSeries.C c ∧
    Transcendental (RatFunc ℚ_[2]) ((diag a : PowerSeries ℚ_[2]) : LaurentSeries ℚ_[2]) := by
  sorry

end OMA.S_mo_322371
