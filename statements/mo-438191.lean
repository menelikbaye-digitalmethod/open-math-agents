import Mathlib

/-! # Approximation of viscosity subsolution
https://mathoverflow.net/questions/438191

The proposed approximation, in one space dimension (necessary even for the general claim).
We use the upper touching paraboloid characterization of viscosity subsolutions:
any quadratic locally above the graph and equal at the contact point must have
second derivative at least A. This is equivalent to testing with C² functions,
by majorizing a touching test by its quadratic Taylor polynomial plus δ|y-x|².
-/
namespace OMA.S_mo_438191
open Set Filter Topology

def subsol (D : Set ℝ) (u : ℝ → ℝ) (A : ℝ) : Prop :=
  ∀ x ∈ D, ∀ p q : ℝ, (∀ᶠ y in 𝓝 x,
    u y ≤ u x + p * (y-x) + q/2 * (y-x)^2) → A ≤ q

def holderBound (D : Set ℝ) (f : ℝ → ℝ) (α K : ℝ) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, |f x - f y| ≤ K * |x-y| ^ α

theorem main : ∀ (D : Set ℝ), IsOpen D → Bornology.IsBounded D → IsConnected D →
  ∀ (α A : ℝ) (u : ℝ → ℝ), 0 < α → α ≤ 1 → 0 < A →
  (∃ K ≥ 0, holderBound D u α K) → subsol D u A →
  ∀ ε : ℝ, 0 < ε → ∃ v : ℝ → ℝ, ContDiffOn ℝ 2 v D ∧
    (∀ x ∈ D, (1-ε)*A ≤ deriv (deriv v) x) ∧
    ∃ B ≥ 0, ∃ K ≥ 0, B + K ≤ ε ∧ (∀ x ∈ D, |u x-v x| ≤ B) ∧
      holderBound D (fun x : ℝ => u x-v x) α K := by sorry
end OMA.S_mo_438191
