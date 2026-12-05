import Mathlib

/-!
# Representation of a finite group over a finite field from rational representations
Source: https://mathoverflow.net/questions/333916

Counterexample to the asserted isomorphism of the constituents in the cyclic case:
Phi_3 splits over F_7 into two distinct linear factors and the corresponding
one-dimensional generator actions are not linearly conjugate.
-/
namespace OMA.S_mo_333916

theorem main :
    Polynomial.cyclotomic 3 (ZMod 7) =
        (Polynomial.X - Polynomial.C (2 : ZMod 7)) *
        (Polynomial.X - Polynomial.C (4 : ZMod 7)) ∧
      ¬ ∃ e : (ZMod 7 ≃ₗ[ZMod 7] ZMod 7),
        ∀ v : ZMod 7, e ((2 : ZMod 7) * v) = (4 : ZMod 7) * e v := by
  sorry
end OMA.S_mo_333916
