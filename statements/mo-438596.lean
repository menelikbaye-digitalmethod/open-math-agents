import Mathlib
/-! Dunford-Pettis like properties for Banach spaces of operators
https://mathoverflow.net/questions/438596 -/
namespace OMA.S_mo_438596
open Filter Topology
variable {K E : Type*} [RCLike K] [NormedAddCommGroup E] [NormedSpace K E]
def W (x : ℕ → E) := ∀ g : E →L[K] K, Tendsto (fun n => g (x n)) atTop (𝓝 0)
def RCC (A : Submodule K (E →L[K] E)) := ∀ (T : ℕ → E →L[K] E), (∀ n, T n ∈ A) → (∃ C : ℝ, ∀ n, ‖T n‖ ≤ C) → ∀ x : ℕ → E, W (K := K) x → W (K := K) (fun n => T n (x n))
def DP (K E : Type*) [RCLike K] [NormedAddCommGroup E] [NormedSpace K E] := ∀ (x : ℕ → E), W (K := K) x → ∀ g : ℕ → E →L[K] K, W (K := K) g → Tendsto (fun n => g n (x n)) atTop (𝓝 0)
/-- Reflexivity in its equivalent weak sequential compactness formulation. -/
def ReflexiveSeq (K E : Type*) [RCLike K] [NormedAddCommGroup E] [NormedSpace K E] := ∀ x : ℕ → E, (∀ n, ‖x n‖ ≤ 1) → ∃ y : E, ∃ s : ℕ → ℕ, StrictMono s ∧ W (K := K) (fun n => x (s n) - y)
theorem main : ∀ (K E : Type*) [RCLike K] [NormedAddCommGroup E] [NormedSpace K E] [CompleteSpace E] [Nontrivial E], ReflexiveSeq K E → ∀ A : Submodule K (E →L[K] E), IsClosed (A : Set (E →L[K] E)) → (∀ x : E, x ≠ 0 → ∀ y : E, ∃ T ∈ A, T x = y) → RCC A → (∀ B : Submodule K (E →L[K] E), IsClosed (B : Set (E →L[K] E)) → A ≤ B → RCC B → A = B) → DP K A := by sorry
end OMA.S_mo_438596
