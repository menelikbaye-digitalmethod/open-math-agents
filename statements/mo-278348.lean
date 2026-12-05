import Mathlib
/-! # Superharmonic functions and amenability
https://mathoverflow.net/questions/278348

A sufficient richness condition: there is a finitely additive probability p
(not assumed invariant) such that, for every subset A of G, the function
x ↦ 1 + p(x⁻¹ A) belongs to X. The conclusion is an invariant finitely
additive probability on all subsets, the invariant-mean formulation of
amenability. No uniformity in A is required in the ratio convergence.
-/
namespace OMA.S_mo_278348
open Filter Topology
structure Prob (G : Type*) where
  mass : Set G → ℝ
  bounds : ∀ A, mass A ∈ Set.Icc 0 1
  full : mass Set.univ = 1
  add : ∀ A B, Disjoint A B → mass (A ∪ B) = mass A + mass B
noncomputable def walk {G : Type*} [Group G] (S : Finset G) (f : G → ℝ) (x : G) : ℝ := (∑ s ∈ S, f (x * s)) / S.card
def test {G : Type*} [Group G] (p : Prob G) (A : Set G) (x : G) : ℝ := 1 + p.mass ((x * ·) ⁻¹' A)
theorem main : ∀ {G : Type*} [Group G] (S : Finset G), S.Nonempty → Subgroup.closure (S : Set G) = ⊤ → ∀ (X : Set (G → ℝ)), Convex ℝ X → (∀ f ∈ X, walk S f ∈ X) → (∀ f ∈ X, ∀ x, 0 ≤ f x ∧ walk S f x ≤ f x) → ∀ (x : ℕ → G), (∀ f ∈ X, ∀ g : G, Tendsto (fun n => f (g * x n) / f (x n)) atTop (𝓝 1)) → (∃ p : Prob G, ∀ A, test p A ∈ X) → ∃ m : Prob G, ∀ g : G, ∀ A : Set G, m.mass ((g * ·) ⁻¹' A) = m.mass A := by sorry
end OMA.S_mo_278348
