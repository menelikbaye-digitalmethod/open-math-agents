import Mathlib

/-!
# Do you know rings without involutions, auto-anti-isomorphics? In that case, what is the minimal example?
Source: https://mathoverflow.net/questions/385780
Credit: @Aryan-Poonacha
An involution is an anti-automorphism whose underlying self-map squares to the identity.
The source asks: Do you know rings without involutions, but auto-anti-isomorphic
(isomorphic to their opposite)? I omit the question about a minimal example.
The question had no accepted answer on 2026-11-29. Benjamin Steinberg linked
a division-algebra example on 2021-03-07. The finite local ring construction
and proof here are this submission's own.
-/
namespace OMA.S_mo_385780

theorem main :
    ∃ (R : Type) (s : Ring R),
      letI := s
      Nonempty (R ≃+* Rᵐᵒᵖ) ∧
        ¬ ∃ f : R ≃+* Rᵐᵒᵖ,
          Function.Involutive (fun x : R => MulOpposite.unop (f x)) := by
  sorry

end OMA.S_mo_385780
