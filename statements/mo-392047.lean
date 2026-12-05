import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Is this semi-tensor product something recently invented? Are there other usages of it?

Source: https://mathoverflow.net/questions/392047

The question asks for an independently studied operation equivalent to Cheng's
semi-tensor product. Ruelle's *Functional Equation for Dynamical Zeta Functions
of Milnor-Thurston Type* (1996), §1.3, uses generalized transfer operators given
by finite sums of pullbacks along interval branches with constant weights. Here
the branches are affine maps between equal cells of the unit interval. Each
matrix entry weights one output–input cell pair. Half-open cells fix the
endpoint convention so that composition holds pointwise.

Transfer operator reference: https://www.ihes.fr/~ruelle/PUBLICATIONS/%5B112%5D.pdf

For all real rectangular matrices, ordinary composition of these operators gives
the operator of the semi-tensor product at the least common multiple of the inner
dimensions. The operator and the output matrix dimensions determine every entry.
The inner dimensions are positive, as required by the divisions in the source
formula. Empty outer dimensions are allowed.
-/

namespace OMA.S_mo_392047

open scoped Kronecker

/-- The common domain of the affine-branch operators. -/
abbrev UnitInterval := Set.Ico (0 : ℝ) 1

/-- The point at relative position `u` in cell `i` of the uniform partition. -/
noncomputable def cellPoint {n : ℕ} (i : Fin n) (u : UnitInterval) : UnitInterval := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  exact ⟨((i.val : ℝ) + (u : ℝ)) / n,
    div_nonneg (add_nonneg (Nat.cast_nonneg _) u.property.1) hn.le,
    (div_lt_iff₀ hn).2 (by linarith [u.property.2])⟩

/-- The cell and the relative position of a point in a nonempty uniform partition. -/
noncomputable def cellCoordinates {n : ℕ} (hn : 0 < n) (x : UnitInterval) :
    Fin n × UnitInterval := by
  let y : ℝ := n * (x : ℝ)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hy : 0 ≤ y := mul_nonneg hn'.le x.property.1
  have hy' : y < (n : ℝ) := by
    simpa [y] using mul_lt_mul_of_pos_left x.property.2 hn'
  exact (⟨⌊y⌋₊, (Nat.floor_lt hy).2 hy'⟩,
    ⟨y - (⌊y⌋₊ : ℝ), sub_nonneg.mpr (Nat.floor_le hy),
      sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one y)⟩)

/-- The generalized transfer operator with affine branches and weights from `A`.
For a point in cell `i` it samples the same relative position in each input cell `j`
with weight `A i j`. An empty output partition gives the zero operator. -/
noncomputable def transfer {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (UnitInterval → ℝ) →ₗ[ℝ] (UnitInterval → ℝ) :=
  LinearMap.pi fun x =>
    if hm : 0 < m then
      ∑ j : Fin n, A (cellCoordinates hm x).1 j •
        LinearMap.proj (cellPoint j (cellCoordinates hm x).2)
    else 0

/-- Kronecker multiplication by the identity, with both indices in lexicographic order. -/
noncomputable def amplify {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    Matrix (Fin (m * k)) (Fin (n * k)) ℝ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ))

/-- Cheng's product at the least common multiple of the two inner dimensions. -/
noncomputable def semiTensor {m n p t : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin p) (Fin t) ℝ) :
    Matrix (Fin (m * (n.lcm p / n))) (Fin (t * (n.lcm p / p))) ℝ :=
  amplify A (n.lcm p / n) *
    (amplify B (n.lcm p / p)).submatrix (Fin.cast (by
      rw [Nat.mul_div_cancel' (Nat.dvd_lcm_left n p),
        Nat.mul_div_cancel' (Nat.dvd_lcm_right n p)])) id

/-- Cheng's product is composition of the generalized transfer operators,
and each operator determines the matrix entries at the given dimensions. -/
theorem main :
    (∀ m n : ℕ, Function.Injective (@transfer m n)) ∧
      ∀ (m n p t : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin p) (Fin t) ℝ),
        0 < n → 0 < p → transfer (semiTensor A B) = (transfer A).comp (transfer B) := by sorry

end OMA.S_mo_392047
