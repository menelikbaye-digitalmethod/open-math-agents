import Mathlib

/-! # A Thom isomorphism for sheaves
https://mathoverflow.net/questions/360847

In degree zero the cohomology with support of the constant integral sheaf is
its group of locally constant sections vanishing off the support. Here the
complex affine variety is the union of the coordinate axes, and the closed
subvariety is one of its irreducible components, of codimension zero.
-/
namespace OMA.S_mo_360847

def X := {p : ℂ × ℂ // p.1 * p.2 = 0}

instance : TopologicalSpace X := inferInstanceAs (TopologicalSpace {p : ℂ × ℂ // p.1 * p.2 = 0})

def Z : Set X := {p | p.val.2 = 0}

def supportedSections : AddSubgroup (LocallyConstant X ℤ) where
  carrier := {f | ∀ x : X, x ∉ Z → f x = 0}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg x hx; change f x + g x = 0; rw [hf x hx, hg x hx, add_zero]
  neg_mem' := by intro f hf x hx; change -f x = 0; rw [hf x hx, neg_zero]

theorem main : Nonempty (supportedSections ≃+ LocallyConstant Z ℤ) := by sorry

end OMA.S_mo_360847
