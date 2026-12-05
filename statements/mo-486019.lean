import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Real.Basic

/-!
# Lower-degree equations for a real plane variety

Source: https://mathoverflow.net/questions/486019/finding-lower-degree-h-with-mathrmvarf-mathrmvarg-cap-mathrmvar

The variables indexed by Fin 2 are the two real coordinates, and zeroSet is
the ordinary real zero locus. The degree comparison is total polynomial
degree. This is the source's main universal existence question. Its concrete
counterexample uses nonzero f and g of degrees 6 and 5, so the treatment of the
zero polynomial does not affect the disproof.
-/

namespace OMA.S_mo_486019

def zeroSet (p : MvPolynomial (Fin 2) ℝ) : Set (Fin 2 → ℝ) :=
  {v | MvPolynomial.eval v p = 0}

theorem main : ∀ f g : MvPolynomial (Fin 2) ℝ,
    g.totalDegree < f.totalDegree → zeroSet f ⊆ zeroSet g →
      ∃ h : MvPolynomial (Fin 2) ℝ, h.totalDegree < f.totalDegree ∧
        zeroSet f = zeroSet g ∩ zeroSet h := by
  sorry

end OMA.S_mo_486019
