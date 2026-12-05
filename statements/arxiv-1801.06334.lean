import Mathlib

/-!
# A left pre-Lie product induces a Lie algebra

Cécile Mammez, *On the combinatorics of the Hopf algebra of dissection
diagrams*, Proposition 14. https://arxiv.org/abs/1801.06334

The commutator of a bilinear left pre-Lie product is a Lie bracket.
The resulting Lie algebra has the original addition and scalar multiplication.
-/

namespace OMA.S_arxiv_1801_06334

theorem main : ∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (p : V →ₗ[K] V →ₗ[K] V)
    (preLie : ∀ x y z, p x (p y z) - p (p x y) z = p y (p x z) - p (p y x) z),
    ∃ (L : LieRing V) (M : @LieAlgebra K V _ L),
      L.toAddCommGroup = ‹AddCommGroup V› ∧
      (∀ x y, @Bracket.bracket V V L.toBracket x y = p x y - p y x) ∧
      (∀ (a : K) (x : V), @SMul.smul K V M.toModule.toSMul a x = a • x) := by
  sorry

end OMA.S_arxiv_1801_06334
