import Mathlib
/-! # Preimages of accessible full subcategories
https://mathoverflow.net/questions/160949

We test the assertions on full inclusions of small thin categories in a powerset, with filtered colimits computed by union. Directed compactness is exactly finite presentability here. Both functors are automatically faithful and conservative and all hom sets are subsingletons.
-/
namespace OMA.S_mo_160949
abbrev U := ℚ × Bool
abbrev Obj := Set U
abbrev Family := Set Obj
def DC (A : Family) := ∀ T : Family, T ⊆ A → T.Nonempty → DirectedOn (· ⊆ ·) T → ⋃₀ T ∈ A
def FP (A : Family) : Family := {x | x ∈ A ∧ ∀ T : Family, T ⊆ A → T.Nonempty → DirectedOn (· ⊆ ·) T → x ⊆ ⋃₀ T → ∃ y ∈ T, x ⊆ y}
def FA (A : Family) := DC A ∧ ∀ x ∈ A, ∃ T : Family, T ⊆ FP A ∧ T.Nonempty ∧ DirectedOn (· ⊆ ·) T ∧ ⋃₀ T = x
theorem main : ∀ C D E : Family, C ⊆ E → D ⊆ E → FA C → FA D → FA E → FP C ⊆ FP E → FP D ⊆ FP E → (FP C).Countable → (FP D).Countable → (FP E).Countable → FA (C ∩ D) ∧ FP (C ∩ D) ⊆ FP C := by sorry
end OMA.S_mo_160949
