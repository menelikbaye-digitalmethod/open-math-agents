import Mathlib
/-! # Simplicial basis in iterated bar construction
https://mathoverflow.net/questions/423926

Categorical Hopf formula in a category such as commutative DG algebras:
H is a cogroup (group-valued representable functor), T the coproduct of
n+1 copies (tensor power). Number factor inclusions from RIGHT to LEFT,
so the image of the leftmost factor is the full iterated coproduct,
and the rightmost stays fixed. In ordinary left-to-right order the image
of factor j distributes its element by coproduct over slots j through n.
Thus on group-like tensors the output at slot t is b₀⋯bₜ. On general
tensors this is a linear change of coordinates, not a basis permutation.
The inverse uses the antipode on the adjacent factor. -/
namespace OMA.S_mo_423926
open CategoryTheory
universe u v
variable {C : Type u} [Category.{v} C]
def cum {G : Type*} [Group G] (x : ℕ → G) : ℕ → G
  | 0 => x 0
  | n+1 => x (n+1) * cum x n
def diff {G : Type*} [Group G] (x : ℕ → G) : ℕ → G
  | 0 => x 0
  | n+1 => x (n+1) * (x n)⁻¹
theorem main : ∀ (H : C) [g : ∀ R : C, Group (H ⟶ R)],
    (∀ {R S : C} (f : R ⟶ S) (a b : H ⟶ R), (a*b) ≫ f = (a ≫ f)*(b ≫ f)) →
    ∀ (n : ℕ) (T : C) (i : Fin (n+1) → (H ⟶ T)),
    (∀ (R : C) (a : Fin (n+1) → (H ⟶ R)), ∃! f : T ⟶ R, ∀ j, i j ≫ f = a j) →
    ∃ e : T ≅ T, ∀ (R : C) (f : T ⟶ R) (a : ℕ → (H ⟶ R)),
      (∀ j : Fin (n+1), i j.rev ≫ f = a j.val) → ∀ j : Fin (n+1), (i j.rev ≫ e.hom ≫ f = cum a j.val) ∧
        (i j.rev ≫ e.inv ≫ f = diff a j.val) := by sorry
end OMA.S_mo_423926
