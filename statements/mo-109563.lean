import Mathlib

namespace OMA.S_mo_109563

open Matrix Filter
open scoped Topology

def mass {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (m : ℕ) : Fin n → ℝ :=
  v ᵥ* Q^m

def hittingTail {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℕ → ℝ
  | 0 => 1
  | m+1 => ∑ j, mass Q v m j

def halfBlock {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (s : ℕ) : Prop :=
  0 < s ∧ ∀ i, (∃ m, 0 < mass Q v m i) → ∑ j, (Q^s) i j ≤ 1/2

theorem main : ∀ (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ),
    (∀ i j, 0 ≤ Q i j) → (∀ i, ∑ j, Q i j ≤ 1) →
    (∀ i, 0 ≤ v i) → (∑ i, v i) ≤ 1 →
    Tendsto (fun m => hittingTail Q v (m+1)) atTop (𝓝 0) →
    ∃ s : ℕ, IsLeast {l | halfBlock Q v l} s ∧
      (∀ k : ℕ, hittingTail Q v (s*k+1) ≤ (1/2 : ℝ)^k) ∧
      ∀ ε : ℝ, 0 < ε → hittingTail Q v (s * ⌈ε⁻¹⌉₊ + 1) ≤ ε := by
  sorry

end OMA.S_mo_109563
