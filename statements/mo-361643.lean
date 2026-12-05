import Mathlib

/-!
# Tilings of lattice polytopes by moved lattice polytopes

Source: https://mathoverflow.net/questions/361643 (2020).
Credit: @yhay81

A quasi-lattice polytope is a polytope obtained by reflections, translations and rotations of
a lattice polytope. In a tiling of a lattice polytope by quasi-lattice polytopes, are all the
quasi-lattice polytopes necessarily lattice polytopes?

This is the first question of the post; the later questions about other sets `S` of affine maps
are not formalized. Here `ℝⁿ` is `Fin n → ℝ`, a lattice polytope is the convex hull of a finite
set of points of `ℤⁿ`, and the reflections, translations and rotations are the maps preserving
the Euclidean distance (the rigid motions). A tiling of `P` is a finite family of tiles, each
with nonempty interior, whose union is `P` and whose interiors are pairwise disjoint.
-/

namespace OMA.S_mo_361643

/-- The points of `ℤⁿ` inside `ℝⁿ`. -/
def toReal {n : ℕ} (z : Fin n → ℤ) : Fin n → ℝ := fun i => (z i : ℝ)

/-- `P` is the convex hull of finitely many lattice points. -/
def IsLatticePolytope {n : ℕ} (P : Set (Fin n → ℝ)) : Prop :=
  ∃ s : Finset (Fin n → ℤ), P = convexHull ℝ (toReal '' (s : Set (Fin n → ℤ)))

/-- `f` preserves the Euclidean distance. -/
def IsRigidMotion {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ x y, ∑ i, (f x i - f y i) ^ 2 = ∑ i, (x i - y i) ^ 2

/-- `T` is the image of a lattice polytope under a rigid motion. -/
def IsQuasiLatticePolytope {n : ℕ} (T : Set (Fin n → ℝ)) : Prop :=
  ∃ L f, IsLatticePolytope L ∧ IsRigidMotion f ∧ T = f '' L

/-- In every tiling of a lattice polytope by quasi-lattice polytopes, every tile is a lattice
polytope. -/
theorem main :
    ∀ (n : ℕ) (P : Set (Fin n → ℝ)) (ι : Type) [Fintype ι] (T : ι → Set (Fin n → ℝ)),
      IsLatticePolytope P → (∀ i, IsQuasiLatticePolytope (T i)) →
      (∀ i, (interior (T i)).Nonempty) → (⋃ i, T i) = P →
      (∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) →
      ∀ i, IsLatticePolytope (T i) := by
  sorry

end OMA.S_mo_361643
