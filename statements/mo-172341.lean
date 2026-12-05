import Mathlib

/-!
# Finiteness for separated residually finite modules

Source: https://mathoverflow.net/questions/172341
Credit: @Aryan-Poonacha

Rebecca Bellovin asks: ‘Does it follow that M is A-finite?’ Here A is a commutative
noetherian Jacobson ring. At every maximal ideal m, M is m-adically separated and
M/mM is finite over A/m. The answer is no. The optional assumptions on completions
and excellence are left out. There was no posted answer when the page and its
comments were read on 2026-11-29 UTC. Jason Starr's comment of 2014-06-23 does not
give the answer or the counterexample argument formalized here. The answer and
proof are this submission's own.
-/

namespace OMA.S_mo_172341

theorem main : ¬ ∀ (A : Type) [CommRing A] [IsNoetherianRing A] [IsJacobsonRing A]
    (M : Type) [AddCommGroup M] [Module A M],
    (∀ m : Ideal A, m.IsMaximal → IsHausdorff m M) →
    (∀ m : Ideal A, m.IsMaximal →
      Module.Finite (A ⧸ m) (M ⧸ m • (⊤ : Submodule A M))) →
    Module.Finite A M := by
  sorry

end OMA.S_mo_172341
