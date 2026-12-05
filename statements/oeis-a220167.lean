import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# A220167: The asymptotic number of simple squared rectangles

Source: https://oeis.org/A220167 (Stuart E. Anderson)
Related asymptotic: W. T. Tutte, https://doi.org/10.4153/CJM-1963-029-x, p. 267
Credit: @Alienchisel

The conjecture in A220167 is about all simple dissections, including those
with repeated side lengths. Tutte's original formulation concerned perfect
dissections. The integer-coordinate model and symmetry conventions here
are adapted from OMA.S_oeis_a002839 by @Dugongue.

A tile is given by its position and its side length. Pairwise disjoint
interiors and equality of total area to the enclosing rectangle's area
express that the tiles form a dissection. The gcd of the side lengths
fixes the scale. A proper collection of at least two tiles may not itself
fill a rectangle. The count identifies reflections and interchange of axes.
-/

namespace OMA.S_oeis_a220167

open scoped BigOperators

structure SquaredRect (n : ℕ) where
  width : ℕ
  height : ℕ
  squares : Finset (ℕ × ℕ × ℕ)
  width_pos : 0 < width
  height_pos : 0 < height
  order_ge_two : 2 ≤ n
  card_squares : squares.card = n
  square_pos : ∀ q ∈ squares, 0 < q.2.2
  square_bound : ∀ q ∈ squares, q.1 + q.2.2 ≤ width ∧ q.2.1 + q.2.2 ≤ height
  disjoint_interiors : ∀ p ∈ squares, ∀ q ∈ squares, p ≠ q →
    p.1 + p.2.2 ≤ q.1 ∨ q.1 + q.2.2 ≤ p.1 ∨
      p.2.1 + p.2.2 ≤ q.2.1 ∨ q.2.1 + q.2.2 ≤ p.2.1
  area_eq : ∑ q ∈ squares, q.2.2 ^ 2 = width * height
  primitive : squares.gcd (fun q => q.2.2) = 1
  simple : ∀ tiles : Finset (ℕ × ℕ × ℕ), tiles ⊆ squares →
    2 ≤ tiles.card → tiles.card < n → ∀ x₀ x₁ y₀ y₁ : ℕ,
    (∀ q ∈ tiles, x₀ ≤ q.1 ∧ q.1 + q.2.2 ≤ x₁ ∧ y₀ ≤ q.2.1 ∧ q.2.1 + q.2.2 ≤ y₁) →
    ∑ q ∈ tiles, q.2.2 ^ 2 < (x₁ - x₀) * (y₁ - y₀)

def applySymmetry (width height : ℕ) (flipX flipY swapAxes : Bool)
    (q : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let x := if flipX then width - q.1 - q.2.2 else q.1
  let y := if flipY then height - q.2.1 - q.2.2 else q.2.1
  if swapAxes then (y, x, q.2.2) else (x, y, q.2.2)

def SameDissection {n : ℕ} (r s : SquaredRect n) : Prop :=
  ∃ flipX flipY swapAxes : Bool,
    (if swapAxes then (r.height, r.width) else (r.width, r.height)) = (s.width, s.height) ∧
    s.squares = r.squares.image (applySymmetry r.width r.height flipX flipY swapAxes)

noncomputable def dissectionCount (n : ℕ) : ℕ :=
  Nat.card (Quot (@SameDissection n))

theorem main :
    Filter.Tendsto
      (fun n : ℕ => (dissectionCount n : ℝ) /
        ((n : ℝ) ^ (-(5 : ℝ) / 2) * (4 : ℝ) ^ n / (243 * Real.sqrt Real.pi)))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a220167
