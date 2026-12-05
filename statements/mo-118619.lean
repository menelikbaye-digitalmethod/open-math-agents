import Mathlib

/-! # Robin-Laplacian in unbounded domains
Source: https://mathoverflow.net/questions/118619

Test the proposed global solvability on the half-line at `p = 2`, `k = 1`.
We use the one-dimensional integral characterization of Sobolev derivatives:
successive representatives are related by the fundamental theorem on compact
intervals. The continuous lower-order representatives include their traces at
zero. The boundary is a point, so its datum is simply a real number. -/
namespace OMA.S_mo_118619
open MeasureTheory Set

abbrev L2half (u : ℝ → ℝ) := MemLp u 2 (volume.restrict (Ioi (0 : ℝ)))

def Primitive (u d : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → u b - u a = ∫ x in a..b, d x

/-- Existence part of maximal regularity on the half-line. The functions
`d,e,h` represent the first three weak derivatives of `v`. -/
theorem main : ∀ τ : ℝ, 0 < τ → ∀ f df : ℝ → ℝ,
    L2half f → L2half df → Primitive f df → ∀ g : ℝ,
    ∃ v d e h : ℝ → ℝ, L2half v ∧ L2half d ∧ L2half e ∧ L2half h ∧
      Primitive v d ∧ Primitive d e ∧ Primitive e h ∧
      (∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), -e x = f x) ∧ -d 0 + τ * v 0 = g := by sorry
end OMA.S_mo_118619
