import Mathlib
/-! # How does one compute the group action of the automorphism group on integral cohomology?
https://mathoverflow.net/questions/470905

Bounded-index description for an involution (in particular, for a curve with automorphism group of order two). Choose an integral basis of the torsion-free cohomology. On the internal direct sum of the plus and minus lattices the generator acts by the two signs.
-/
namespace OMA.S_mo_470905
abbrev L (r : ℕ) := Fin r → ℤ
def plus {r} (s : L r ≃+ L r) : AddSubgroup (L r) where
  carrier := {x | s x = x}
  zero_mem' := map_zero s
  add_mem' := by intro x y hx hy; change s (x+y) = x+y; rw [map_add, hx, hy]
  neg_mem' := by intro x hx; change s (-x) = -x; rw [map_neg, hx]
def minus {r} (s : L r ≃+ L r) : AddSubgroup (L r) where
  carrier := {x | s x = -x}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy; change s (x+y) = -(x+y); rw [map_add, hx, hy]; abel
  neg_mem' := by intro x hx; change s (-x) = - -x; rw [map_neg, hx]
theorem main : ∀ (r : ℕ) (s : L r ≃+ L r), (∀ x, s (s x) = x) →
  Disjoint (plus s) (minus s) ∧ 0 < (plus s ⊔ minus s).index ∧ (plus s ⊔ minus s).index ≤ 2^r := by sorry
end OMA.S_mo_470905
