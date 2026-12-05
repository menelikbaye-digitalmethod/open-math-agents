import Mathlib

/-!
# Equivalent generating series for the coefficients L

Maxim Kazarian and Paul Norbury, *Polynomial relations among kappa classes
on the moduli space of curves*, Definition/Lemma 1, equations (19) and (20).
https://arxiv.org/abs/2112.11672

Let L be the formal series with zero constant coefficient whose positive
coefficients are the ℓⱼ. The differential equation for exp(L) is
equivalent to the explicit product formula for the coefficients of exp(-L).
-/

namespace OMA.S_arxiv_2112_11672

open PowerSeries

noncomputable def exponential (L : PowerSeries ℂ) : PowerSeries ℂ :=
  (PowerSeries.exp ℂ).subst L

theorem main : ∀ (a b : ℂ) (L : PowerSeries ℂ), constantCoeff L = 0 →
    (exponential L = 1 + C a * X - C b * X ^ 2 * derivative ℂ L ↔
      ∀ n : ℕ, coeff n (exponential (-L)) =
        (-1 : ℂ) ^ n * ∏ m ∈ Finset.range n, (a + b * (m : ℂ))) := by
  sorry

end OMA.S_arxiv_2112_11672
