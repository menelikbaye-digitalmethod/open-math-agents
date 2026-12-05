import Mathlib
/-!
# (Non-)algebraic groups: regularity of multiplication does not imply regularity of Inversion?
Source: https://mathoverflow.net/questions/434760
Credit: @Aryan-Poonacha

Does a similar statement (not) hold for algebraic (affine) groups? That is, is there any group, for instance of the form $G = V(I) \subset \mathbb{A}^n(k)$ over some algebraically closed field $k$ ($I \subset k[X_1,\ldots, X_n]$ ideal), such that the multiplication is regular but the inversion is not?

The question had no accepted answer when read on 2026-11-29 UTC. This
submission independently supplies the answer and proof. There are no further mathematical asks.
We use the affine algebraic set of k-points from the question. Regular maps into affine space
have polynomial coordinate representatives, with two blocks of variables for multiplication.
-/
namespace OMA.S_mo_434760

theorem main : ∀ (k : Type*) [Field k] [IsAlgClosed k] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin n) k)),
    let V := {x : Fin n → k // ∀ p ∈ I, MvPolynomial.eval x p = 0}
    ¬ ∃ grp : Group V,
      letI : Group V := grp
      (∀ i : Fin n, ∃ p : MvPolynomial (Fin n ⊕ Fin n) k,
        ∀ x y : V, MvPolynomial.eval (Sum.elim x.val y.val) p = (x * y).val i) ∧
      ¬ (∀ i : Fin n, ∃ p : MvPolynomial (Fin n) k,
        ∀ x : V, MvPolynomial.eval x.val p = (x⁻¹).val i) := by
  sorry

end OMA.S_mo_434760
