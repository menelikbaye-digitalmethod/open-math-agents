import Mathlib

/-!
# Noether normalisation over $\mathbf{Z}$

Source: https://mathoverflow.net/questions/283975
Credit: @faddat

The question: `Is there a Noether normalisation [result] for finitely generated (flat) algebras
over Z (or more generally principal ideal domains)? It seems one can tensorise with the quotient
field and then apply the usual Noether normalisation [result]. I couldn't find this in the
literature, so I suspect it is wrong.` In the comments the asker is pointed to the version
that holds after inverting a nonzero integer and asks: `Can one omit the localisation in the case
of a PID and a flat algebra?`

Formalisation.  The Noether normalisation property for a finitely generated algebra `A` over a base
ring `k` says: there are `d` and algebraically independent elements `x_1, ..., x_d` of `A` such
that `A` is a finite module over the polynomial subring `k[x_1, ..., x_d]`.  Equivalently there
is an injective `k`-algebra homomorphism `g : k[X_1, ..., X_d] → A` which is finite
(`RingHom.Finite`: `A` is a finitely generated module over the polynomial ring via `g`).  This
is exactly how Mathlib phrases Noether normalisation over a field
(`exists_finite_inj_algHom_of_fg`).  We state the asked claim with base ring `ℤ` (the case the
title and the question single out), without any localisation:

* `A` is a commutative ring, with its unique `ℤ`-algebra structure;
* `Algebra.FiniteType ℤ A`: `A` is a finitely generated `ℤ`-algebra;
* `Module.Flat ℤ A`: `A` is flat over `ℤ` (the parenthetical hypothesis of the question; we
  include it since it only makes the claim weaker and the asker asks about it explicitly);
* `Nontrivial A`: the zero ring is excluded, because for the zero ring no map from a polynomial
  ring over `ℤ` is injective and the claim would fail for a silly reason.

The claim is false: `A = ℤ[1/2]` is a counterexample (it is not finite over any polynomial
subring, since `1/2` is not integral over `ℤ`).  The statement below is the claim as asked.
-/

namespace OMA.S_mo_283975

/-- every finitely generated flat nonzero ℤ-algebra is finite over a polynomial subring over ℤ -/
theorem main : ∀ (A : Type) [CommRing A] [Nontrivial A] [Algebra.FiniteType ℤ A] [Module.Flat ℤ A],
    ∃ (d : ℕ) (g : MvPolynomial (Fin d) ℤ →ₐ[ℤ] A),
      Function.Injective g ∧ g.toRingHom.Finite := by
  sorry

end OMA.S_mo_283975
