import Mathlib
/-! # Invariant Ideals in Split Hopf Algebroids
https://mathoverflow.net/questions/101248

We test the asserted equivalence on the split translation Hopf algebroids of the additive group acting on the affine line. S=K[x], B=K[t], and S⊗B=S[t]. The two units send x to x and x+t respectively. A K-point of B is evaluation at a scalar a, so specializing the right unit gives translation by a on S.
-/
noncomputable section
namespace OMA.S_mo_101248
open Polynomial
abbrev translation {K : Type} [CommRing K] (a : K) : K[X] →+* K[X] := eval₂RingHom C (X + C a)
abbrev rightUnit (K : Type) [CommRing K] : K[X] →+* (K[X])[X] := eval₂RingHom (C.comp C) (C X + X)
theorem main : ∀ (K : Type) [Field K] (J : Ideal K[X]),
  (∀ a : K, J ≤ Ideal.comap (translation a) J) ↔
    J ≤ Ideal.comap (rightUnit K) (Ideal.map C J) := by sorry
end OMA.S_mo_101248
