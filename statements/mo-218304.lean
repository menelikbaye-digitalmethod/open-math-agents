import Mathlib

/-!
# Hensel's lemma over the p-adic integers

The question asks for a relative version of Hensel's lemma, for families over `𝒪_k[[t]]`. Formalized
here: the classical lemma it generalizes, for a polynomial `F` over `ℤ_p`: if `|F(a)| < |F'(a)|²`,
then `F` has a root `z` with `|z - a| < |F'(a)|`.

Source: https://mathoverflow.net/questions/218304
-/

namespace OMA.S_mo_218304

theorem main : ∀ (p : ℕ) [Fact p.Prime] (F : Polynomial (PadicInt p)) (a : PadicInt p),
    ‖Polynomial.aeval a F‖ < ‖Polynomial.aeval a (Polynomial.derivative F)‖ ^ 2 →
    ∃ z : PadicInt p, Polynomial.aeval z F = 0 ∧ ‖z - a‖ < ‖Polynomial.aeval a (Polynomial.derivative F)‖ := by
  sorry

end OMA.S_mo_218304
