import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Odd spectral moments for conjugate subgroups

Source: https://mathoverflow.net/questions/510001 (opq)
Credit: @OriRune

The post's equivalent trace formulation uses the matrix of the right Cayley
operator. Its entries are zero or one, so the traces of its powers can be
computed over the natural numbers without changing the inequality.
-/

namespace OMA.S_mo_510001

open scoped Pointwise

noncomputable def subgroupElements {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) : Finset G :=
  (H : Set G).toFinite.toFinset

/-- The common elements of the two product sets, without multiplicity. -/
def overlap {G : Type} [Group G] [DecidableEq G]
    (s t : Finset G) : Finset G :=
  (s * t) ∩ (t * s)

/-- Entry `(x,y)` records whether `y = x * g` for some `g ∈ s`. -/
def cayleyMatrix {G : Type} [Group G] [DecidableEq G] (s : Finset G) :
    Matrix G G ℕ :=
  fun x y => if x⁻¹ * y ∈ s then 1 else 0

theorem main :
    ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
      ∀ T₁ T₂ : Subgroup G,
        (∃ g : G, T₂ = T₁.map (MulAut.conj g).toMonoidHom) →
        ∀ k : ℕ, 1 ≤ k →
          let A := overlap (subgroupElements T₁) (subgroupElements T₂)
          A.card ^ (2 * k + 1) ≤ Matrix.trace (cayleyMatrix A ^ (2 * k + 1)) := by
  sorry

end OMA.S_mo_510001
