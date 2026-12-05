import Mathlib

/-!
# Reflection identities for the formal gamma series

Alessandro Giacchetto, Rahul Pandharipande and Yannik Schuler,
*Membranes and Maps*, Lemma 2.6. https://arxiv.org/abs/2609.02409

The gamma series of Definition/Proposition 2.5 and the even series S
of equation (2.15) have constant coefficient one. The reflection
formula and its shifted finite-product version are identities of formal
power series with polynomial coefficients in the parameter.
-/

namespace OMA.S_arxiv_2609_02409

abbrev Coeff := Polynomial ℚ

noncomputable def gammaLog (x : Coeff) : PowerSeries Coeff :=
  PowerSeries.mk fun n ↦ if 0 < n ∧ n % 2 = 0 then
    (bernoulli n / ((n : ℚ) * (n + 1).factorial)) •
      Polynomial.aeval x (Polynomial.bernoulli (n + 1))
    else 0

noncomputable def sLog (x : Coeff) : PowerSeries Coeff :=
  PowerSeries.mk fun n ↦ if 0 < n ∧ n % 2 = 0 then
    (bernoulli n / ((n : ℚ) * n.factorial)) • x ^ n
    else 0

noncomputable def gamma (x : Coeff) : PowerSeries Coeff :=
  (PowerSeries.exp Coeff).subst (gammaLog x)

noncomputable def seriesS (x : Coeff) : PowerSeries Coeff :=
  (PowerSeries.exp Coeff).subst (sLog x)

theorem main : ∀ (x : Coeff) (d : ℕ), 0 < d →
    gamma (-x) = (gamma (x + 1)).invOfUnit 1 ∧
    gamma x * gamma (-x - d) =
      ∏ k ∈ Finset.range (d + 1), (seriesS (x + k)).invOfUnit 1 := by
  sorry

end OMA.S_arxiv_2609_02409
