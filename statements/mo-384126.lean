import Mathlib
/-! # A quasi-isometric embedding of a convex cocompact subgroup
https://mathoverflow.net/questions/384126

Geometric-action version. `subdivide` records subdivision of an ambient minimizing segment in the convex set into unit steps. `dense` is the bounded orbit-cover consequence of cocompactness. The displacement generating sets are finite for the proper discrete action, compact for the ambient action on G/K.
-/
namespace OMA.S_mo_384126
structure Data (H X : Type*) [Group H] [MetricSpace X] [MulAction H X] (o : X) where
  C : Set X
  base : o ∈ C
  orbit : ∀ h : H, h • o ∈ C
  iso : ∀ (h : H) (x y : X), dist (h • x) (h • y) = dist x y
  R : ℝ
  pos : 0 ≤ R
  dense : ∀ x ∈ C, ∃ h : H, dist x (h • o) ≤ R
  subdivide : ∀ x ∈ C, ∀ y ∈ C, ∃ (n : ℕ) (f : ℕ → X), 0 < n ∧ (n : ℝ) ≤ dist x y + 1 ∧ f 0 = x ∧ f n = y ∧ (∀ i, f i ∈ C) ∧ ∀ i < n, dist (f i) (f (i+1)) ≤ 1
def gens {H X : Type*} [Group H] [MetricSpace X] [MulAction H X] {o : X} (D : Data H X o) := {h : H | dist o (h • o) ≤ 2*D.R+1}
def spells {H : Type*} [Group H] (S : Set H) (g : H) (n : ℕ) := ∃ l : List H, l.prod = g ∧ (∀ a ∈ l, a ∈ S) ∧ l.length ≤ n
noncomputable def wl {H : Type*} [Group H] (S : Set H) (g : H) : ℕ := sInf {n | spells S g n}
theorem main : ∀ {H G X : Type*} [Group H] [Group G] [TopologicalSpace G] [MetricSpace X] [MulAction H X] [MulAction G X] {o : X} (D : Data H X o) (E : Data G X o) (ρ : H →* G), Function.Injective ρ → (∀ h : H, ρ h • o = h • o) → (gens D).Finite → IsCompact (gens E) → (∃ L : ℝ, 1 ≤ L ∧ ∀ a b : H, (wl (gens D) (a⁻¹*b) : ℝ) / L - 1 ≤ wl (gens E) ((ρ a)⁻¹*ρ b) ∧ (wl (gens E) ((ρ a)⁻¹*ρ b) : ℝ) ≤ L * wl (gens D) (a⁻¹*b) + 1) := by sorry
end OMA.S_mo_384126
