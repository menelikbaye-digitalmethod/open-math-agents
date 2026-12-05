import Mathlib

/-!
# Extending elements of the dual of a Hopf subalgebra to the Hopf dual of the whole algebra

Source: https://mathoverflow.net/questions/402794 (Alain Rochefort, 29 August 2021)
Credit: @sobrien032

> Let $B$ be a Hopf subalgebra of $A$. We can certainly consider the Hopf dual $B^{\circ}$.
> Is it true that any element of $B^{\circ}$ can be extended to an element of $A^{\circ}$?

`main` states the affirmative answer.

Conventions:
* `k` is an arbitrary field. Both `A` and `B` are Hopf algebras over `k`, with
  multiplication allowed to be noncommutative.
  The three types are placed in an arbitrary common Lean universe. Structures presented
  in different universes can be transported to a common one.
* A Hopf subalgebra is presented by an injective bialgebra homomorphism `i : B →ₐc[k] A`.
  A bialgebra homomorphism between Hopf algebras preserves antipodes by uniqueness of the
  convolution inverse, so its image is a Hopf subalgebra and every Hopf subalgebra has
  such an inclusion.
* `InHopfDual k C f` says that the `k`-linear functional `f : C →ₗ[k] k` vanishes
  on some two-sided ideal `I` of `C` such that `C ⧸ I` is a finite-dimensional
  `k`-vector space. Over a field this is `Module.Finite k (C ⧸ I)`.
* Extension along `i` means pointwise equality on every element of `B`.
  The predicate expresses membership in the Hopf dual directly. The question does not
  require operations on the Hopf dual itself. All mathematical conditions are retained.
-/

namespace OMA.S_mo_402794

universe u

/-- Membership in the Hopf dual, expressed using a two-sided ideal of finite codimension. -/
def InHopfDual (k C : Type*) [Field k] [Ring C] [Algebra k C] (f : C →ₗ[k] k) : Prop :=
  ∃ (I : Ideal C) (hI : I.IsTwoSided),
    letI := hI
    Module.Finite k (C ⧸ I) ∧ ∀ x ∈ I, f x = 0

/-- Every member of the Hopf dual of a Hopf subalgebra extends to the ambient Hopf dual. -/
theorem main :
    ∀ (k : Type u) [Field k] (A : Type u) [Ring A] [HopfAlgebra k A]
      (B : Type u) [Ring B] [HopfAlgebra k B] (i : B →ₐc[k] A),
      Function.Injective i → ∀ f : B →ₗ[k] k, InHopfDual k B f →
        ∃ g : A →ₗ[k] k, InHopfDual k A g ∧ ∀ b : B, g (i b) = f b := by
  sorry

end OMA.S_mo_402794
