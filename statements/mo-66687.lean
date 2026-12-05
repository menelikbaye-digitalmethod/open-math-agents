import Mathlib
/-! # Characterization of unusual topologies of ℝ
https://mathoverflow.net/questions/66687

A generating-family parametrization: choose an arbitrary interval bijection and arbitrary seeds (including the ordinary opens), and use all finite backward iterates as subbasic opens. Outside the closed interval each backward image includes the whole exterior. -/
namespace OMA.S_mo_66687
abbrev usual : TopologicalSpace ℝ := inferInstance
abbrev D := Set.Icc (0:ℝ) 1
abbrev E := Set.Ioo (0:ℝ) 1
def back (b : D ≃ E) (s : Set ℝ) : Set ℝ := {x | ∀ h : x ∈ D, (b ⟨x,h⟩ : ℝ) ∈ s}
def family (b : D ≃ E) (A : Set (Set ℝ)) : Set (Set ℝ) := {u | ∃ s ∈ A, ∃ n : ℕ, (back b)^[n] s = u}
theorem main : ∀ t : TopologicalSpace ℝ,
 (t ≤ usual ∧ ∃ b : D ≃ E, @Continuous D E (t.induced Subtype.val) (t.induced Subtype.val) b) ↔
 ∃ (b : D ≃ E) (A : Set (Set ℝ)), (∀ s, usual.IsOpen s → s ∈ A) ∧ t = TopologicalSpace.generateFrom (family b A) := by sorry
end OMA.S_mo_66687
