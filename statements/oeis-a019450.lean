import Mathlib

/-!
# OEIS A019450: irreducible multiple zeta values of depth five

Source: https://oeis.org/A019450
Credit: @JensFred

Broadhurst, arXiv:hep-th/9612012, equations (8), (14) and (20), identifies
this sequence with the conjectured numbers D_(15+2r,5) of irreducible
multiple zeta values. Here the Euler sums are the nonalternating sums
used in the paper's question Q3. The OEIS offset is one, so its index n
corresponds to r = n - 1 and weight 2n + 13.

At fixed weight, irreducible depth-five values are measured modulo
lower-depth values and products of positive-weight multiple zeta values
of the same total weight. The denominator is restricted to the
depth-at-most-five subspace by pulling it back along the inclusion.
-/

namespace OMA.S_oeis_a019450

open scoped BigOperators

/-- Nested partial sum with upper bound N on the largest summation index. -/
noncomputable def partialZeta : List ℕ → ℕ → ℝ
  | [], _ => 1
  | s :: tail, N =>
      ∑ j ∈ Finset.range N, partialZeta tail j / ((j : ℝ) + 1) ^ s

/-- A nonalternating multiple zeta value, with outer index j + 1. -/
noncomputable def multipleZeta : List ℕ → ℝ
  | [] => 1
  | s :: tail => ∑' j : ℕ, partialZeta tail j / ((j : ℝ) + 1) ^ s

def admissible (indices : List ℕ) : Prop :=
  ∃ (s : ℕ) (tail : List ℕ),
    indices = s :: tail ∧ 2 ≤ s ∧ ∀ j ∈ tail, 0 < j

/-- The rational span of admissible values at the listed weight and bounded depth. -/
noncomputable def depthSpan (weight depth : ℕ) : Submodule ℚ ℝ :=
  Submodule.span ℚ {x : ℝ | ∃ indices : List ℕ,
    admissible indices ∧ indices.sum = weight ∧ indices.length ≤ depth ∧
      x = multipleZeta indices}

/-- The rational span of products of two positive-weight values of total weight w. -/
noncomputable def productSpan (w : ℕ) : Submodule ℚ ℝ :=
  Submodule.span ℚ {x : ℝ | ∃ a b : List ℕ,
    admissible a ∧ admissible b ∧ a.sum + b.sum = w ∧
      x = multipleZeta a * multipleZeta b}

/-- The degree-five piece of the depth filtration after passing to indecomposables. -/
abbrev DepthFive (weight : ℕ) :=
  (depthSpan weight 5) ⧸
    ((depthSpan weight 4 ⊔ productSpan weight).comap (depthSpan weight 5).subtype)

def numeratorWeight (j : ℕ) : ℕ :=
  match j with
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 3
  | 4 => 2
  | _ => 0

/-- Coefficient of x^n in the offset-one OEIS generating function. -/
def coefficient (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range 5,
    ∑ a ∈ Finset.range (n + 1),
      ∑ b ∈ Finset.range (n + 1),
        ∑ c ∈ Finset.range (n + 1),
          if j + 1 + 2 * a + 3 * b + 5 * c = n then
            numeratorWeight j * (a + 1) * (b + 1)
          else 0

theorem main : ∀ n : ℕ, 1 ≤ n →
    Module.rank ℚ (DepthFive (2 * n + 13)) = (coefficient n : Cardinal) := by
  sorry

end OMA.S_oeis_a019450
