import Mathlib

/-!
# Logarithmic derivatives of rank-one difference equations

David Blázquez-Sanz and Mario Alejandro Vergara Tapiero,
*Generalized linear cellular automata in groups and difference Galois theory II*,
Lemma 4.4 (fundamental identity).
https://arxiv.org/abs/2610.12280

The logarithmic derivative of a multiplicative coboundary is an additive
coboundary. In an extension with a compatible derivation and shift, an
invertible solution of the rank-one equation has logarithmic derivative
whose shift difference is the logarithmic derivative of the coefficient.
-/

namespace OMA.S_arxiv_2610_12280

def logDerivative {R : Type*} [CommRing R] (δ : Derivation ℤ R R) (x : Rˣ) : R :=
  δ (x : R) * (↑(x⁻¹) : R)

theorem main :
    ∀ {K L : Type*} [Field K] [CommRing L]
    (ι : K →+* L) (σ : K ≃+* K) (τ : L ≃+* L)
    (δ : Derivation ℤ K K) (δL : Derivation ℤ L L)
    (shiftComm : ∀ a, δ (σ a) = σ (δ a))
    (extShiftComm : ∀ a, δL (τ a) = τ (δL a))
    (shiftExtends : ∀ a, τ (ι a) = ι (σ a))
    (derivExtends : ∀ a, δL (ι a) = ι (δ a)),
    (∀ α : Kˣ, (∃ h : Kˣ, α = Units.map σ.toMonoidHom h / h) →
      ∃ g : K, logDerivative δ α = σ g - g) ∧
    (∀ (α : Kˣ) (x : Lˣ),
      Units.map τ.toMonoidHom x = Units.map ι.toMonoidHom α * x →
      τ (logDerivative δL x) - logDerivative δL x = ι (logDerivative δ α)) := by
  sorry

end OMA.S_arxiv_2610_12280
