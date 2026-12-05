import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Algebra.Squarefree.Basic

/-!
# A062694: congruent number curves of rank three with nonzero Sha[2]

Source: https://oeis.org/A062694
Credit: @speech115

The rational substitution (X,Y) = (n*x,n^2*y) identifies the source curve
with Y² = X³ - n² X. We use the full 2-descent description of Sha[2]:
a nonzero class is represented by an everywhere locally soluble 2-covering
without a rational point. For this split cubic its coverings are intersections
of two diagonal quadrics (Dujella, Janfada and Salami, JIS 12 (2009), §2).
We homogenize so that solubility includes points at infinity. The assertion
covers the published prefix, including gaps between its entries.
-/

namespace OMA.S_oeis_a062694

def curve (n : ℕ) : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -(n : ℚ)^2, 0⟩

def hasCoverPoint (K : Type*) [Field K] [Algebra ℚ K] (n : ℕ) (a b : ℚ) : Prop :=
  ∃ x y z w : K, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ w ≠ 0) ∧
    algebraMap ℚ K a * x^2 - algebraMap ℚ K b * y^2 = (n : K) * w^2 ∧
    algebraMap ℚ K a * x^2 - algebraMap ℚ K (a*b) * z^2 = -(n : K) * w^2

def nonzeroShaTwo (n : ℕ) : Prop :=
  ∃ a b : ℚ, a ≠ 0 ∧ b ≠ 0 ∧ hasCoverPoint ℝ n a b ∧
    (∀ (p : ℕ) [Fact p.Prime], hasCoverPoint ℚ_[p] n a b) ∧ ¬ hasCoverPoint ℚ n a b

def entries : List ℕ :=
  [42486, 68839, 80189, 82205, 83845, 88502, 92045, 112326, 116645, 125749,
   142222, 182005, 199805, 202742, 270805, 275286, 282613, 287246, 295222,
   342205, 372742, 392502, 440453, 450079, 473263, 477581, 487302, 488047]

theorem main : ∀ n : ℕ, 0 < n → n ≤ 488047 →
    (n ∈ entries ↔ Squarefree n ∧ Module.finrank ℤ (curve n).Point = 3 ∧ nonzeroShaTwo n) := by
  sorry

end OMA.S_oeis_a062694
