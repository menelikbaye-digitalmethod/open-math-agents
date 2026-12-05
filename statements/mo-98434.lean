import Mathlib

namespace OMA.S_mo_98434

open scoped BigOperators ZMod

/-- The eigenvalues, with multiplicity, are the roots of the displayed determinant,
which uses the Fourier-ordered eigenvalues of the circulant and the indexed diagonal. -/
theorem main :
    ∀ (n : ℕ) [NeZero n] (a d : ZMod n → ℝ),
      let C : Matrix (ZMod n) (ZMod n) ℝ := fun i j => a (j - i)
      let lambda : ZMod n → ℂ := 𝓕 (fun j => (a j : ℂ))
      C.PosDef → (∀ j, 0 < d j) →
      ∀ z : ℂ,
        ((C + Matrix.diagonal d).map (fun t => (t : ℂ))).charpoly.eval z =
          (Matrix.of fun i j : ZMod n =>
            (if i = j then z - (d i : ℂ) else 0) -
              (n : ℂ)⁻¹ * ∑ k : ZMod n, ZMod.stdAddChar (k * (j - i)) * lambda k).det := by
  sorry

end OMA.S_mo_98434
