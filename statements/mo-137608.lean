import Mathlib
/-! # Extending a vector bundle
https://mathoverflow.net/questions/137608

A concrete counterexample: the Möbius real line bundle on the punctured plane cannot extend across the origin. The displayed cocycle formulation is the usual extension-by-local-frames assertion. -/
namespace OMA.S_mo_137608
abbrev P := ℝ × ℝ
def U : Set P := {p | p.1 < 0 ∨ p.2 ≠ 0}
def V : Set P := {p | 0 < p.1 ∨ p.2 ≠ 0}
noncomputable def g (p : P) : ℝ := if 0 < p.2 then 1 else -1
def Frame (s : Set P) (f : P → ℝ) := ContinuousOn f s ∧ ∀ p ∈ s, f p ≠ 0

theorem main : ¬ ∃ (ι : Type) (W : ι → Set P) (a : ι → ι → P → ℝ) (u v : ι → P → ℝ),
  (∀ i, IsOpen (W i)) ∧ (∀ p, ∃ i, p ∈ W i) ∧
  (∀ i j, Frame (W i ∩ W j) (a i j)) ∧
  (∀ i j k p, p ∈ W i → p ∈ W j → p ∈ W k → a i k p = a i j p * a j k p) ∧
  (∀ i, Frame (W i ∩ U) (u i)) ∧ (∀ i, Frame (W i ∩ V) (v i)) ∧
  (∀ i j p, p ∈ W i → p ∈ W j → p ∈ U → u i p = a i j p * u j p) ∧
  (∀ i j p, p ∈ W i → p ∈ W j → p ∈ V → v i p = a i j p * v j p) ∧
  (∀ i p, p ∈ W i → p ∈ U → p ∈ V → u i p = g p * v i p) := by sorry
end OMA.S_mo_137608
