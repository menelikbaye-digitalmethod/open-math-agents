import Mathlib

/-!
# Enumerating lattice subpolytopes without duplicates

Source: https://mathoverflow.net/questions/162178 .
Supply the finite list S of all lattice points of the input polytope. The first
part identifies the full-dimensional contained lattice polytopes with closed
subsets of S of the same affine span. The second gives a rooted enumeration
tree. Each parent inserts one point, so its possible children are obtained by
deleting a single point. A deterministic parent test avoids duplicates.
-/
namespace OMA.S_mo_162178
open Set
open scoped Classical

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
def integral {d} (x : Space d) : Prop := ∀ i, ∃ z : ℤ, x i = (z:ℝ)
def hull {d} (B : Finset (Space d)) := convexHull ℝ (B : Set (Space d))
noncomputable def spanPts {d} (B : Finset (Space d)) := affineSpan ℝ (B : Set (Space d))

def fullClosed {d} (S B : Finset (Space d)) : Prop :=
  B ⊆ S ∧ (∀ x ∈ S, x ∈ hull B → x ∈ B) ∧ spanPts B = spanPts S

def contained {d} (S : Finset (Space d)) (K : Set (Space d)) : Prop :=
  K ⊆ hull S ∧ affineSpan ℝ K = spanPts S ∧
    ∃ V : Finset (Space d), (∀ v ∈ V, integral v) ∧ K = hull V

theorem main : ∀ d (S : Finset (Space d)),
    (∀ x, x ∈ S ↔ integral x ∧ x ∈ hull S) →
    (∃ e : {B // fullClosed S B} ≃ {K // contained S K},
      ∀ B, (e B).val = hull B.val) ∧
    (∃ parent : {B // fullClosed S B} → {B // fullClosed S B},
      (∀ B, B.val = S → (parent B).val = S) ∧
      (∀ B, B.val ≠ S → ∃ x ∈ S \ B.val, (parent B).val = insert x B.val) ∧
      (∀ B, (parent^[S.card-B.val.card] B).val = S)) := by
  sorry

end OMA.S_mo_162178
