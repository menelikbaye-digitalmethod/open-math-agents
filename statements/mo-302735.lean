import Mathlib

/-! # Which rings are the endomorphisms ring of some abelian groups?
https://mathoverflow.net/questions/302735

A presentation-theoretic necessary and sufficient condition: take integer column-finite matrices preserving a subgroup of the free integer module, and divide out the matrices with image in that subgroup. Matrices here are represented by linear maps on finitely supported integer vectors. No effectiveness or intrinsic ring-theoretic classification is asserted. -/
namespace OMA.S_mo_302735
universe u v

abbrev Free (ι : Type v) := ι →₀ ℤ

def stabilizer {ι : Type v} (N : Submodule ℤ (Free ι)) : Subring (Module.End ℤ (Free ι)) where
  carrier := {f | ∀ x ∈ N, f x ∈ N}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by intro f g hf hg x hx; exact N.add_mem (hf x hx) (hg x hx)
  neg_mem' := by intro f hf x hx; exact N.neg_mem (hf x hx)
  mul_mem' := by intro f g hf hg x hx; exact hf _ (hg x hx)

theorem main : ∀ (R : Type u) [Ring R],
    (∃ (A : Type v) (_ : AddCommGroup A), Nonempty (R ≃+* AddMonoid.End A)) ↔
    (∃ (ι : Type v) (N : Submodule ℤ (Free ι)) (I : Ideal (stabilizer N))
      (_ : I.IsTwoSided),
      (∀ f : stabilizer N, f ∈ I ↔ ∀ x, (f : Module.End ℤ (Free ι)) x ∈ N) ∧
      Nonempty (R ≃+* ((stabilizer N) ⧸ I))) := by sorry

end OMA.S_mo_302735
