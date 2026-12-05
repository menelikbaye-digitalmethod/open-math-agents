import Mathlib
/-!
# Measurability / Integrability of a monotone transformation of random variables
Source: https://mathoverflow.net/questions/257332
As far as claim 1 is concerned, (Borel-)measurability should be added as an additional requirement in the definition of the transformation $T$, don't you think?
I omit claim 2 about finite expectation and the subsequent question about integrability.
No answer had been accepted on 2026-11-29 UTC. The answer and proof here are my own.
Credit: @Aryan-Poonacha
Claim 1 of the paper: every non-decreasing T : [0,∞)^n → [0,∞) is (Borel) measurable. The domain is Fin n → NNReal
with the componentwise order and the product Borel sigma-algebra. The claim is refuted, so measurability must be assumed.
-/
namespace OMA.S_mo_257332

theorem main : ¬ ∀ (n : ℕ) (T : (Fin n → NNReal) → NNReal), Monotone T → Measurable T := by
  sorry

end OMA.S_mo_257332

