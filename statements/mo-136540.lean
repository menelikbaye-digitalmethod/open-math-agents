import Mathlib

/-!
# Polynomial identities for mod p matrices

Source: https://mathoverflow.net/questions/136540
Credit: @marcusbuffett

Question: can there be a polynomial f over the field F_p in non-commuting variables
X_1, ..., X_r such that (1) f(A_1, ..., A_r) = 0 for all n x n matrices A_i over F_p,
and (2) f has a non-trivial monomial of total degree less than n?

Reading: non-commutative polynomials over ZMod p in r variables are FreeAlgebra (ZMod p) (Fin r);
evaluation at matrices is FreeAlgebra.lift. A monomial is a word w in FreeMonoid (Fin r), its total
degree is the length of w, and it is non-trivial in f when its coefficient, read off through
FreeAlgebra.equivMonoidAlgebraFreeMonoid, is nonzero.

The statement records the answer: no such polynomial exists, for every prime p and all n and r.
-/

namespace OMA.S_mo_136540

theorem main :
    ∀ p : ℕ, p.Prime → ∀ n r : ℕ, ¬ ∃ f : FreeAlgebra (ZMod p) (Fin r),
      (∀ A : Fin r → Matrix (Fin n) (Fin n) (ZMod p), FreeAlgebra.lift (ZMod p) A f = 0) ∧
      ∃ w : FreeMonoid (Fin r), w.length < n ∧
        (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff w ≠ 0 := by
  sorry

end OMA.S_mo_136540
