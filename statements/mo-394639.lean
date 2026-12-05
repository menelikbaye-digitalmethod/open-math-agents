import Mathlib
open Polynomial

/-!
A polynomial Wilson theorem over finite fields
Source: https://mathoverflow.net/questions/394639
Credit: @jaredwilder

READING CHOICES:
- The question asks for an analogue in the polynomial ring over the finite prime field.
- Following the source comment, take the quotient modulo a polynomial ideal.
- To make the quotient a field, take any irreducible polynomial f, with no monic
  restriction and arbitrary positive degree.
- The finite quotient field is constructed as AdjoinRoot f.
- Its nonzero residue classes are precisely its units. Their product is minus one.
- p is any prime and the coefficient field is ZMod p.
-/

namespace OMA.S_mo_394639

noncomputable def polyWilsonProduct (p : ℕ) (hp : p.Prime)
    (f : Polynomial (ZMod p)) (hf : Irreducible f) : (AdjoinRoot f)ˣ := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact (Irreducible f) := ⟨hf⟩
  letI : Module.Finite (ZMod p) (AdjoinRoot f) := (AdjoinRoot.powerBasis hf.ne_zero).finite
  letI : Finite (AdjoinRoot f) := Module.finite_of_finite (ZMod p)
  letI : Fintype (AdjoinRoot f) := Fintype.ofFinite _
  classical
  exact ∏ u : (AdjoinRoot f)ˣ, u

theorem main :
    ∀ (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)) (hf : Irreducible f),
      polyWilsonProduct p hp f hf = -1 := by
  sorry

end OMA.S_mo_394639
