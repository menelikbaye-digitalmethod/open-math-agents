import Mathlib

/-!
# Prime and maximal ideals of the integer polynomial ring in two variables

Source: https://mathoverflow.net/questions/127212
Credit: @marcusbuffett
-/

namespace OMA.S_mo_127212

open MvPolynomial

abbrev ZXY := MvPolynomial (Fin 2) ℤ

noncomputable def toGeneric : ZXY →+* MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.map (algebraMap ℤ ℚ)

noncomputable def toFiber (p : ℕ) : ZXY →+* MvPolynomial (Fin 2) (ZMod p) :=
  MvPolynomial.map (Int.castRingHom (ZMod p))

/-- Primes come from the generic fiber or the fiber over a rational prime.
For a quotient finite over ℤ, its maximal ideals all come from maximal
ideals of the finite-characteristic polynomial rings containing the image
of the quotient ideal. -/
theorem main :
    (∀ P : Ideal ZXY, P.IsPrime ↔
      (∃ J : Ideal (MvPolynomial (Fin 2) ℚ), J.IsPrime ∧ J.comap toGeneric = P) ∨
      (∃ p : ℕ, p.Prime ∧ ∃ J : Ideal (MvPolynomial (Fin 2) (ZMod p)),
        J.IsPrime ∧ J.comap (toFiber p) = P)) ∧
    (∀ (I : Ideal ZXY) [Module.Finite ℤ (ZXY ⧸ I)] (P : Ideal ZXY),
      (I ≤ P ∧ P.IsMaximal) ↔
      (∃ p : ℕ, p.Prime ∧ ∃ J : Ideal (MvPolynomial (Fin 2) (ZMod p)),
        J.IsMaximal ∧ I.map (toFiber p) ≤ J ∧ J.comap (toFiber p) = P)) := by
  sorry

end OMA.S_mo_127212
