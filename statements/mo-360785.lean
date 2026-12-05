import Mathlib
/-! # Sizes of connected components from a random choice in a grid
https://mathoverflow.net/questions/360785
-/
namespace OMA.S_mo_360785
open Finset
abbrev Patch := Fin 3 × Fin 3 → Bool
def single (p : Patch) : Bool := !p (0,0) && p (1,0) && p (0,1) && !p (1,1)
def rising (p : Patch) : Bool := !p (0,0) && p (1,0) && p (0,1) && p (1,1) && p (2,1) && p (1,2) && !p (2,2)
def falling (p : Patch) : Bool := rising (fun q => !p (Fin.rev q.1,q.2))
def window {n : ℕ} (g : Fin (n+2) × Fin (n+2) → Bool) (a : Fin n × Fin n) : Patch := fun q => g (⟨a.1.val+q.1.val, by omega⟩,⟨a.2.val+q.2.val, by omega⟩)
theorem main : ∀ (n : ℕ), 0 < n → ∀ (Ω : Type) [Fintype Ω] (w : Ω → ℚ) (g : Ω → Fin (n+2) × Fin (n+2) → Bool), (∀ s, 0 ≤ w s) → (∑ s, w s) = 1 → (∀ (a : Fin n × Fin n) (p : Patch), (∑ s, if window (g s) a = p then w s else 0) = 1/512) →
 (∑ s, w s * (∑ a, (if single (window (g s) a) then 1 else 0))) / (n:ℚ)^2 = 1/16 ∧
 (∑ s, w s * (∑ a, ((if rising (window (g s) a) then 1 else 0) + (if falling (window (g s) a) then 1 else 0)))) / (n:ℚ)^2 = 1/64 := by sorry
end OMA.S_mo_360785
