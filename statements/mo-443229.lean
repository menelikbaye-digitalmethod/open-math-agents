import Mathlib
/-! # Between real analysis and mathematical logic
https://mathoverflow.net/questions/443229
-/
namespace OMA.S_mo_443229
open scoped Classical
abbrev I := Set.Icc (0 : ℝ) 1
noncomputable def value (P : ℕ → Prop) : ℝ := by
  classical
  exact if h : ∃ n, P n then (1 / 2 : ℝ) ^ Nat.find h else 0
def UniqueRows (p : ℕ → I → I → Prop) := ∀ n x z, (∀ y, p n x y) → (∀ y, p n z y) → x = z
noncomputable def g (p : ℕ → I → I → Prop) (z : I × I) := value (fun n => p n z.1 z.2)
noncomputable def modified (p : ℕ → I → I → Prop) (z : I × I) := value (fun n => ∀ y, p n z.1 y)
theorem main : (∀ A : Set I, ∃ p : ℕ → I → I → Prop, UniqueRows p ∧ ∀ x, g p (x, ⟨0, by constructor <;> norm_num⟩) = (if x ∈ A then (1 : ℝ) else 0)) ∧ (∀ p, UniqueRows p → UpperSemicontinuous (modified p)) := by sorry
end OMA.S_mo_443229
