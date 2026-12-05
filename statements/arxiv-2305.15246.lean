import Mathlib

/-!
# Recovering a lower semicontinuous function from interval infima

Bálint Vető and Bálint Virág, *The geometry of coalescing random walks,
the Brownian web distance and KPZ universality*, Lemma 7.6, equation (7.32).
https://arxiv.org/abs/2305.15246

A real-valued lower semicontinuous function is recovered at each point as the supremum
of its infima over intervals containing that point. Infima are taken in the extended
reals to allow intervals on which the function is unbounded below.
-/

namespace OMA.S_arxiv_2305_15246

theorem main : ∀ (f : ℝ → ℝ), LowerSemicontinuous f → ∀ y : ℝ,
    (f y : EReal) =
      ⨆ I : {I : Set ℝ // I.OrdConnected ∧ y ∈ I}, ⨅ x : I.1, (f x : EReal) := by
  sorry

end OMA.S_arxiv_2305_15246
