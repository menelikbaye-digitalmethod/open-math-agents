import Mathlib

/-!
# Uncountable Lüroth problem

Source: https://mathoverflow.net/questions/98619 (Ali Enayat, 2012-06-01; CC BY-SA).
Credit: @Toolbloxindex

Fix a prime field $F$ and an uncountable collection $X$ of algebraically independent
indeterminates over $F$. “Is there an example of a subfield $E$ of $F(X)$ of the same cardinality as $X$ that is not isomorphic to $F(X)$?”

Conventions: The prime field $F$ is an arbitrary Mathlib field whose smallest subfield
is the whole field. The independent indeterminates are indexed by an arbitrary type $X$
with Mathlib's `Uncountable` property. The field $F(X)$ is `FractionRing (MvPolynomial X F)`.
The witness is a Mathlib `Subfield` of that field. Its cardinality is the cardinality of
its underlying subtype, compared with the cardinality of $X$ after lifting the latter
to the ambient universe. A field isomorphism is a Mathlib ring equivalence.

Not stated here: The assertion about copies of $F(X)$ inside same-cardinality subfields,
the negative answers to the finite-variable Lüroth problem for $n=2$ and $n=3$, and the
2005 Math Forum history.
-/

namespace OMA.S_mo_98619

universe u v

theorem main :
    ∀ (F : Type u) [Field F],
      (((⊥ : Subfield F) = ⊤) →
        ∀ (X : Type v), (Uncountable X →
          ∃ E : Subfield (FractionRing (MvPolynomial X F)),
            Cardinal.mk ↥E = Cardinal.lift.{u} (Cardinal.mk X) ∧
              ¬ Nonempty (↥E ≃+* FractionRing (MvPolynomial X F)))) := by
  sorry

end OMA.S_mo_98619
