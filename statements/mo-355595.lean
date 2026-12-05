import Mathlib
/-! # Second derivative estimates for a subsolution of linear elliptic equation
https://mathoverflow.net/questions/355595 -/
namespace OMA.S_mo_355595
open Set MeasureTheory
open scoped ENNReal
abbrev E (n : ℕ) := Fin (n+1) → ℝ
noncomputable def D {n} (u : E n → ℝ) (i : Fin (n+1)) (x : E n) := deriv (fun t : ℝ => u (x + t • Pi.single i 1)) 0
def domain {n} (s : Set (E n)) := IsOpen s ∧ IsConnected s
/-- Dimension is `n+1`. Use the entrywise sum norm on Hessians. -/
theorem main : ∀ (n : ℕ) (l L : ℝ), 0 < l → l ≤ L → ∃ p : ℝ, 0 < p ∧ ∃ C : ℝ≥0∞ → ℝ, ∀ (s t : Set (E n)), domain s → domain t → IsCompact (closure t) → closure t ⊆ s → ∀ (a : E n → Fin (n+1) → Fin (n+1) → ℝ) (b : E n → E n) (u f : E n → ℝ), (∀ x ∈ s, ∀ v : E n, l * (∑ i, v i ^ 2) ≤ (∑ i, ∑ j, a x i j * v i * v j) ∧ (∑ i, ∑ j, a x i j * v i * v j) ≤ L * (∑ i, v i ^ 2)) → (∃ k : ℝ, 0 ≤ k ∧ ∀ x ∈ s, ∀ y ∈ s, segment ℝ x y ⊆ s → ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α + β = 1 → (u (α • x + β • y) + k * ∑ i, ((α • x + β • y) i)^2) ≤ α * (u x + k * ∑ i, (x i)^2) + β * (u y + k * ∑ i, (y i)^2)) → MemLp f (n+1) (volume.restrict s) → (∀ᵐ x ∂volume.restrict s, 0 ≤ (∑ i, ∑ j, a x i j * D (D u i) j x) + (∑ i, b x i * D u i x) + f x) → ((∫⁻ x, ENNReal.ofReal (∑ i, ∑ j, |D (D u i) j x|) ^ p ∂volume.restrict t) ^ (1/p)) ≤ ENNReal.ofReal (C (eLpNorm f (n+1) (volume.restrict s))) := by sorry
end OMA.S_mo_355595
