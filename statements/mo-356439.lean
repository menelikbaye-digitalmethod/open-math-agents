import Mathlib

/-! # Subsupermanifolds defined using ideal, transversal example
https://mathoverflow.net/questions/356439

A global-sections formulation of the transverse coordinate argument. The patch
rings need not be commutative. Extension means extension by zero after
multiplication by a subordinate partition function. A patch can be a union
of disjoint coordinate neighborhoods with section ring their product.
-/
namespace OMA.S_mo_356439

structure PatchedRestriction (A B : Type) [Ring A] [Ring B] (q : A →+* B) where
  n : ℕ
  U : Fin n → RingCat
  Z : Fin n → RingCat
  res : ∀ i, A →+* U i
  resZ : ∀ i, B →+* Z i
  cut : ∀ i, U i →+* Z i
  ext : ∀ i, U i →+ A
  extZ : ∀ i, Z i →+ B
  square : ∀ i a, cut i (res i a) = resZ i (q a)
  ext_square : ∀ i u, q (ext i u) = extZ i (cut i u)
  ext_mul : ∀ i u a, ext i (u * res i a) = ext i u * a
  sum_ext : ∀ a, ∑ i, ext i (res i a) = a
  sum_extZ : ∀ b, ∑ i, extZ i (resZ i b) = b

theorem main :
    ∀ (M N L P : Type) [Ring M] [Ring N] [Ring L] [Ring P]
      (j : M →+* N) (ψ : M →+* L) (q : L →+* P)
      (D : PatchedRestriction L P q),
      (∀ a, j a = 0 → q (ψ a) = 0) →
      (∀ i, Function.Surjective (D.cut i)) →
      (∀ i, ∃ g : Finset M, (∀ a ∈ g, j a = 0) ∧
        RingHom.ker (D.cut i) = Ideal.span ((D.res i ∘ ψ) '' (g : Set M))) →
      Function.Surjective q ∧ RingHom.ker q = Ideal.map ψ (RingHom.ker j) := by sorry

end OMA.S_mo_356439
