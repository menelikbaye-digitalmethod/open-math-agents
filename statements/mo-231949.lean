import Mathlib

/-!
# Flat Quotients of Power Series Rings

Let R be a commutative ring and f(x) a power series in R[[x]]. Suppose that R[[x]]/(f) is a
finitely generated R-module that is flat over R. Then there is some monic polynomial alpha(x)
such that f(x) and alpha(x) generate the same ideal in R[[x]].

Source: https://mathoverflow.net/questions/231949
Credit: @Andyi955
-/

namespace OMA.S_mo_231949

theorem main :
    ∀ (R : Type*) [CommRing R] (f : PowerSeries R),
      Module.Finite R (PowerSeries R ⧸ Ideal.span {f}) →
      Module.Flat R (PowerSeries R ⧸ Ideal.span {f}) →
      ∃ α : Polynomial R, α.Monic ∧ Ideal.span {f} = Ideal.span {(α : PowerSeries R)} := by
  sorry

end OMA.S_mo_231949
