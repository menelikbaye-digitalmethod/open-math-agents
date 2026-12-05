import Mathlib

/-!
# MathOverflow 506004: When is a (commutative) k[ε]-algebra isomorphic to a subalgebra of M_n(k[ε]) for some n?

Source: https://mathoverflow.net/questions/506004
Credit: @YevhenDiachenko0

Let `k` be a field and `k[ε] = k[x]/(x^2)` the dual numbers. The question concerns commutative
`k[ε]`-algebras `A`, finite-dimensional over `k`, that embed into `M_n(k[ε])` as a
`k[ε]`-subalgebra for some `n`. It observes that `ann(ε)^2 = 0` is necessary and asks: is it
sufficient? We state the sufficiency claim.

Conventions: `k[ε]` is Mathlib's `DualNumber k` with `ε = DualNumber.eps`; `A` is a commutative
ring with an `Algebra (DualNumber k) A` structure; finite-dimensionality over `k` is expressed as
`Module.Finite (DualNumber k) A` (equivalent, since `k[ε]` is two-dimensional over `k`);
`ann(ε)^2 = 0` says that any two elements killed by the image of `ε` have product zero; an
embedding as a `k[ε]`-subalgebra is an injective `k[ε]`-algebra homomorphism into
`Matrix (Fin n) (Fin n) (DualNumber k)`.
-/

namespace OMA.S_mo_506004

theorem main : ∀ (k : Type) [Field k] (A : Type) [CommRing A] [Algebra (DualNumber k) A]
    [Module.Finite (DualNumber k) A],
    (∀ a b : A, algebraMap (DualNumber k) A DualNumber.eps * a = 0 →
      algebraMap (DualNumber k) A DualNumber.eps * b = 0 → a * b = 0) →
    ∃ (n : ℕ) (f : A →ₐ[DualNumber k] Matrix (Fin n) (Fin n) (DualNumber k)),
      Function.Injective f := by
  sorry

end OMA.S_mo_506004
