import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Exterior volume of a configuration of two-planes

Source: https://mathoverflow.net/questions/86981

Victor Dods proposes the absolute top wedge of the paired vectors as the measure.
The vectors are columns indexed by the two positions and the n pairs. The wedge
vanishes exactly when those columns are dependent. Its change under independent
basis changes of the pairs is the product of their absolute determinants, so
area-normalized bases give an invariant of the planes. Integral unimodular
changes of the ambient lattice basis also preserve the measure.
-/

namespace OMA.S_mo_86981

open Matrix

abbrev Coordinates (n : ℕ) := Fin 2 × Fin n

theorem main : ∀ (n : ℕ) (V : Matrix (Coordinates n) (Coordinates n) ℝ),
    (|V.det| = 0 ↔ ¬LinearIndependent ℝ V.col) ∧
    (∀ C : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
      |(V * blockDiagonal C).det| = |V.det| * ∏ i, |(C i).det|) ∧
    (∀ U : Matrix (Coordinates n) (Coordinates n) ℤ, IsUnit U.det →
      |(U.map (Int.castRingHom ℝ) * V).det| = |V.det|) := by
  sorry

end OMA.S_mo_86981
