import Mathlib

/-!
# A lower bound for the multiplicative constant in the divisor-moment estimate

Source: https://mathoverflow.net/questions/354503
Credit: @harryxo

The question asks for analytical lower bounds on the constant
$C(a)=\Gamma(2^a)^{-1}\prod_p (1-1/p)^{2^a}\sum_{k\ge 0}(k+1)^a/p^k$
for $0<a<1$. This formalization gives the strict lower bound $C(a)>1/\Gamma(2^a)$.

Formalization notes
* The factor at a prime is its local series multiplied by the indicated power.
  The sum starts at zero, and the product is indexed by the subtype of natural primes.
* The conclusion also asserts convergence of the product used to define the constant.
* The hypothesis uses the full open interval from the lower-bound question.
-/

namespace OMA.S_mo_354503

noncomputable def eulerFactor (a : ℝ) (p : Nat.Primes) : ℝ :=
  (1 - ((p : ℕ) : ℝ)⁻¹) ^ ((2 : ℝ) ^ a) *
    ∑' k : ℕ, ((k : ℝ) + 1) ^ a / ((p : ℕ) : ℝ) ^ k

noncomputable def divisorMomentConstant (a : ℝ) : ℝ :=
  (Real.Gamma ((2 : ℝ) ^ a))⁻¹ * ∏' p : Nat.Primes, eulerFactor a p

theorem main : ∀ (a : ℝ), 0 < a → a < 1 →
    Multipliable (eulerFactor a) ∧ (Real.Gamma ((2 : ℝ) ^ a))⁻¹ < divisorMomentConstant a := by
  sorry

end OMA.S_mo_354503
