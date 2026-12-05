import Mathlib

/-!
# Polynomials vanishing on images of roots over prime-power residue rings

Source: https://mathoverflow.net/questions/499446
Credit: @marcusbuffett

The question asks whether a polynomial vanishing at all g(α) for roots α of f can be
other than a multiple of the resultant. Both possibilities occur as f and g vary, even
when both input polynomials are monic and nonconstant. In the case where an alternative
exists, the statement also asks for a monic alternative.
-/

namespace OMA.S_mo_499446

open Polynomial
open scoped Polynomial

/-- The resultant in the root variable of f(X) and Y - g(X). -/
noncomputable def imageResultant {R : Type*} [CommRing R] (f g : R[X]) : R[X] :=
  (f.map C).resultant (C (X : R[X]) - g.map C)

def vanishesOnImage {R : Type*} [CommRing R] (f g T : R[X]) : Prop :=
  ∀ x : R, f.IsRoot x → T.IsRoot (g.eval x)

def nonconstantMonic {R : Type*} [CommRing R] (f : R[X]) : Prop :=
  f.Monic ∧ 0 < f.natDegree

theorem main : ∀ p k : ℕ, p.Prime → Odd p → 2 ≤ k →
    (∃ f g T : (ZMod (p ^ k))[X], nonconstantMonic f ∧ nonconstantMonic g ∧
      T.Monic ∧ vanishesOnImage f g T ∧ ¬ imageResultant f g ∣ T) ∧
    (∃ f g : (ZMod (p ^ k))[X], nonconstantMonic f ∧ nonconstantMonic g ∧
      ∀ T, vanishesOnImage f g T → imageResultant f g ∣ T) := by
  sorry

end OMA.S_mo_499446
