import Mathlib

/-!
# Powers of quotient maps

Source: https://mathoverflow.net/questions/23369
Credit: @yhay81

For a quotient map `q : X → Y` the product `q^2 : X^2 → Y^2` need not be a quotient map. The
question asks whether `q^2` being a quotient map forces every power `q^n` to be one, and also
asks for conditions on `q` that are sufficient for all powers `q^n` to be quotient maps.

Stated here is the sufficient condition given in the answer: if `q` is continuous, surjective and
open, then every power `q^I : X^I → Y^I`, `x ↦ q ∘ x`, is a quotient map, for every index type
`I` (finite powers `X^n` are the case `I = Fin n`). The first question (whether `q^2` quotient
implies `q^n` quotient) is not stated.
-/

namespace OMA.S_mo_23369

theorem main :
    ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (q : X → Y),
      Continuous q → Function.Surjective q → IsOpenMap q →
      ∀ I : Type, Topology.IsQuotientMap (fun x : I → X => q ∘ x) := by
  sorry

end OMA.S_mo_23369
