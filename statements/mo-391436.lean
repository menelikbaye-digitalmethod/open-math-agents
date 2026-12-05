import Mathlib
/-! # The inclusion of Siegel sets of the general linear groups
https://mathoverflow.net/questions/391436 -/
namespace OMA.S_mo_391436
open Matrix
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
def UnitUpper {n} (u : M n) := (∀ i j, j < i → u i j = 0) ∧ ∀ i, u i i = 1
/-- Standard real Siegel set: omega times a positive diagonal chamber times O(n).
The theorem allows arbitrary nonempty omega in the upper unitriangular group,
so in particular applies to the usual compact neighborhoods. -/
def siegel {n} (omega : Set (M n)) (t : ℝ) : Set (M n) := {g | ∃ u ∈ omega, ∃ h : Fin n → ℝ, (∀ i j, j.val = i.val + 1 → t < h i - h j) ∧ ∃ k : M n, k * k.transpose = 1 ∧ g = (u * diagonal (fun i => Real.exp (h i))) * k}
/-- The standard upper-left block embedding, with final diagonal entry 1. -/
def embed {n} (g : M n) : M (n+1) := fun i j => if hi : i.val < n then if hj : j.val < n then g ⟨i.val,hi⟩ ⟨j.val,hj⟩ else 0 else if j.val < n then 0 else 1
theorem main : ∀ (n : ℕ) (hn : 0 < n) (w : Set (M n)) (v : Set (M (n+1))), w.Nonempty → (∀ u ∈ w, UnitUpper u) → (∀ u ∈ v, UnitUpper u) → ∀ s t : ℝ, ¬ Set.image embed (siegel w s) ⊆ siegel v t := by sorry
end OMA.S_mo_391436
