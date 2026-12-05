import Mathlib

/-! # About Alexeev and Nakamura's paper "on Mumford's construction of degenerating abelian varieites"
https://mathoverflow.net/questions/127256

Write `s σ` for the supporting slope `dA(α(σ))`. The incident supporting
half-spaces of the cone are given at the origin. We describe the translated
cone, the inward dual covector of each supporting half-space in spatial-first
order, and the lower height of the cone (for a finite nonempty slope family).
-/
namespace OMA.S_mo_127256

theorem main :
    ∀ (V : Type*) [AddCommGroup V] [Module ℝ V]
      (σ : Type*) [Fintype σ] [Nonempty σ]
      (s : σ → (V →ₗ[ℝ] ℝ)) (A : V → ℝ) (c : V),
      let K : Set (V × ℝ) := {p | ∀ i, s i p.1 ≤ p.2}
      let Kc := (fun p : V × ℝ => (c + p.1, A c + p.2)) '' K
      (∀ x t, (x, t) ∈ Kc ↔ ∀ i, s i (x - c) ≤ t - A c) ∧
      (∀ i, ∃! n : (V →ₗ[ℝ] ℝ) × ℝ,
        n.2 = 1 ∧ ∀ x t, n.1 x + n.2 * t = t - s i x) ∧
      (∀ i, ((-s i, 1) : (V →ₗ[ℝ] ℝ) × ℝ).2 = 1 ∧
        ∀ x t, s i (x - c) ≤ t - A c ↔
          0 ≤ (-s i) (x - c) + (1 : ℝ) * (t - A c)) ∧
      (∀ x, ∃ h : ℝ, IsGreatest (Set.range fun i => s i (x - c)) h ∧
        ∀ t, (x, t) ∈ Kc ↔ A c + h ≤ t) := by sorry

end OMA.S_mo_127256
