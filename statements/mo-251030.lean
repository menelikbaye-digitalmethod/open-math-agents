import Mathlib
/-! # Can every exact interpolation space be realized by a multilinearly exact functor?
https://mathoverflow.net/questions/251030

We test the universal realization principle on the full collection of weighted
ℓ¹ couples of positive finite dimension. Any exact functor on all Banach
couples restricts to a norm assignment here (the intersection and sum have
the same underlying vector space), acting on maps by the maps themselves.
-/
namespace OMA.S_mo_251030
structure Couple where
  n : ℕ
  pos : 0 < n
  w : Fin n → ℝ
  v : Fin n → ℝ
  hw : ∀ i, 0 < w i
  hv : ∀ i, 0 < v i
abbrev V (A : Couple) := Fin A.n → ℝ
noncomputable def wt {n : ℕ} (w x : Fin n → ℝ) := ∑ i, w i * |x i|
abbrev Assignment := (A : Couple) → V A → ℝ
def LinearExact (F : Assignment) : Prop := ∀ (A D : Couple) (T : V A →ₗ[ℝ] V D) (c : ℝ),
  (∀ x, wt D.w (T x) ≤ c * wt A.w x) → (∀ x, wt D.v (T x) ≤ c * wt A.v x) →
  ∀ x, F D (T x) ≤ c * F A x
def BilinearExact (F : Assignment) : Prop := ∀ (A D H : Couple) (T : V A →ₗ[ℝ] V D →ₗ[ℝ] V H) (c : ℝ),
  (∀ x y, wt H.w (T x y) ≤ c * wt A.w x * wt D.w y) →
  (∀ x y, wt H.v (T x y) ≤ c * wt A.v x * wt D.v y) →
  ∀ x y, F H (T x y) ≤ c * F A x * F D y
noncomputable def average : Assignment := fun A x => (wt A.w x + wt A.v x) / 2
/-- The average of the endpoint norms defines an exact linear interpolation
functor, yet at some couple its value cannot be realized by ANY assignment
satisfying the bilinear functor estimate. -/
theorem main : LinearExact average ∧ ∃ A : Couple, ¬ ∃ F : Assignment,
    F A = average A ∧ BilinearExact F := by sorry
end OMA.S_mo_251030
