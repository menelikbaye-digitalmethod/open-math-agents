import Mathlib
/-! # Holder-Besov space and time continuity
https://mathoverflow.net/questions/472497 -/
namespace OMA.S_mo_472497
open Filter Topology
open scoped ContDiff
/-- Periodic distributions on the unit circle in Fourier coordinates. -/
def Distribution := {a : ℤ → ℂ // ∃ C : ℝ, ∃ N : ℕ, ∀ k, ‖a k‖ ≤ C * (1 + |(k:ℝ)|)^N}
noncomputable def block (m : ℝ → ℝ) (a : ℤ → ℂ) (x : UnitAddCircle) : ℂ :=
  ∑' k : ℤ, (m k : ℂ) * a k * fourier k x
def bound (α : ℝ) (lo hi : ℝ → ℝ) (a : ℤ → ℂ) (C : ℝ) : Prop :=
  (∀ x, ‖block lo a x‖ ≤ C) ∧ ∀ (j : ℕ) x, ((2:ℝ)^j)^α * ‖block (fun k => hi (k / 2^j)) a x‖ ≤ C
noncomputable def heat (r : ℝ) (a : ℤ → ℂ) (k : ℤ) : ℂ := (Real.exp (-r * (k:ℝ)^2) : ℝ) * a k
theorem main : ∀ α : ℝ, 0 < α → α < 2 → ∀ lo hi : ℝ → ℝ,
  ContDiff ℝ ∞ lo → ContDiff ℝ ∞ hi → (∀ k, 1 ≤ |k| → lo k = 0) →
  (∀ k, |k| ≤ 1/2 ∨ 2 ≤ |k| → hi k = 0) →
  (∀ k, lo k + ∑' j : ℕ, hi (k / 2^j) = 1) →
  ∃ g : Distribution, bound α lo hi g.val 1 ∧
    ¬ (∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] (0:ℝ), bound α lo hi (heat r g.val - g.val) ε) := by sorry
end OMA.S_mo_472497
