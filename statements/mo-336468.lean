import Mathlib

/-!
The question asks what arithmetic information the j-invariant of an elliptic curve determines. This
file states the basic fact that makes j an invariant of the curve: the j-invariant of an elliptic
Weierstrass curve does not change under an admissible change of variables, so isomorphic curves have
the same j-invariant.

Source: https://mathoverflow.net/questions/336468
-/

namespace OMA.S_mo_336468

/-- The j-invariant is unchanged by a change of variables. -/
theorem main : ∀ (K : Type) [Field K] (W : WeierstrassCurve K) [W.IsElliptic]
    (C : WeierstrassCurve.VariableChange K), (C • W).j = W.j := by
  sorry

end OMA.S_mo_336468
