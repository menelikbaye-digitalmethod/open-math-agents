import Mathlib
/-! # Isogeny of Drinfeld module
https://mathoverflow.net/questions/302643

Ordinary polynomials encode the additive action polynomials, whose multiplication is composition. Here R can be O_K, and F the constant field. The linear coefficients are the structural map A → O_K. Finite generation of A over F is the only finiteness needed. A nonzero scalar intertwining all actions with polynomials over R is an isomorphism, hence an isogeny. No restriction on rank or on the degrees of the action polynomials is imposed. -/
namespace OMA.S_mo_302643
open Polynomial
theorem main : ∀ {F A R K : Type*} [Field F] [CommRing A] [Algebra F A] [Algebra.FiniteType F A]
    [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (φ : A → K[X]) (hadd : ∀ a b, φ (a+b) = φ a + φ b)
    (hmul : ∀ a b, φ (a*b) = (φ a).comp (φ b))
    (hF : ∀ c : F, ∃ r : R, φ (algebraMap F A c) = C (algebraMap R K r) * X)
    (h0 : ∀ a, (φ a).coeff 0 = 0)
    (h1 : ∀ a, ∃ r : R, algebraMap R K r = (φ a).coeff 1),
    ∃ d : K, d ≠ 0 ∧ ∀ a, ∃ P : R[X], (φ a).comp (C d * X) = C d * P.map (algebraMap R K) := by sorry
end OMA.S_mo_302643
