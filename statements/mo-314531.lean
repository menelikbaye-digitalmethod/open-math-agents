import Mathlib
/-! # A geometric rank of Riemannian manifolds
https://mathoverflow.net/questions/314531

Use the embedded unit sphere in two blocks of Euclidean coordinates. For the
round metric the Gauss formula is R(u,v)v = (v·v)u - (u·v)v. Its scalar
product with u is the sectional curvature numerator.
-/
namespace OMA.S_mo_314531
abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev A (m : ℕ) := E m × E m
noncomputable def dot {m : ℕ} (x y : A m) : ℝ := inner ℝ x.1 y.1 + inner ℝ x.2 y.2
def sphere (m : ℕ) : Set (A m) := {x | dot x x = 1}
noncomputable def curv {m : ℕ} (u v : A m) := dot v v • u - dot u v • v
def attainable (m k : ℕ) : Prop := ∃ X : Fin k → A m → A m,
 (∀ i x, x ∈ sphere m → ∃ f : A m → A m, ContDiff ℝ ⊤ f ∧ ∀ᶠ y in nhdsWithin x (sphere m), X i y = f y) ∧
 (∀ i x, x ∈ sphere m → dot x (X i x) = 0) ∧
 (∀ x ∈ sphere m, LinearIndependent ℝ (fun i => X i x)) ∧
 (∀ i j, i ≠ j → ∀ x ∈ sphere m, dot (curv (X i x) (X j x)) (X i x) = 0)
theorem main : ∀ m ∈ ({2, 4} : Set ℕ), IsGreatest {k | attainable m k} 1 := by sorry
end OMA.S_mo_314531
