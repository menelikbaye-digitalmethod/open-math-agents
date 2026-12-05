import Mathlib
/-! # Extension Sobolev functions across of lower dimensional subset
https://mathoverflow.net/questions/360395

We test the proposed removability already for n=2, k=1. We use the standard slicing characterization of W^{1,2}: on almost every coordinate line the section has a locally absolutely continuous representative with the specified partial derivative. -/
namespace OMA.S_mo_360395
open Set MeasureTheory
def disk : Set (ℝ × ℝ) := {p | p.1^2 + p.2^2 < 1}
def slit : Set (ℝ × ℝ) := {p | p ∈ disk ∧ p.2 ≠ 0}
def sectionOK (s : Set ℝ) (f g : ℝ → ℝ) : Prop :=
  ∃ v : ℝ → ℝ, (∀ᵐ t ∂volume.restrict s, f t = v t) ∧ ContinuousOn v s ∧
    ∀ a b, a ≤ b → Icc a b ⊆ s → IntervalIntegrable g volume a b ∧
      v b - v a = ∫ t in a..b, g t
def H1 (D : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) : Prop :=
  MemLp u 2 (volume.restrict D) ∧ ∃ gx gy : ℝ × ℝ → ℝ,
  MemLp gx 2 (volume.restrict D) ∧ MemLp gy 2 (volume.restrict D) ∧
  (∀ᵐ y : ℝ, sectionOK {x | (x,y) ∈ D} (fun x => u (x,y)) (fun x => gx (x,y))) ∧
  (∀ᵐ x : ℝ, sectionOK {y | (x,y) ∈ D} (fun y => u (x,y)) (fun y => gy (x,y)))
theorem main : ∀ u, H1 slit u → ∃ v, H1 disk v ∧ EqOn v u slit := by sorry
end OMA.S_mo_360395
