import Mathlib

/-!
# Descent of isomorphisms between quotients of polynomial algebras

Source: https://mathoverflow.net/questions/507808
Credit: @artnoage

Let `R` be a unique factorization domain with fraction field `K` and a maximal subfield `S`.
Suppose `f` and `g` are irreducible polynomials in `S[X]` that remain irreducible in `K[X]`,
and `K[X] / (f) ≅ K[X] / (g)` as `K`-algebras. The question asks whether
`S[X] / (f) ≅ S[X] / (g)` as `S`-algebras.
-/

namespace OMA.S_mo_507808

/-- A subring `S` of `R` is a maximal subfield if it is a field and is not properly contained
in any other subfield of `R`. -/
def IsMaximalSubfield {R : Type} [CommRing R] (S : Subring R) : Prop :=
  IsField S ∧ ∀ T : Subring R, IsField T → S ≤ T → T = S

theorem main :
    ∀ (R : Type) [CommRing R] [IsDomain R],
      UniqueFactorizationMonoid R →
      ∀ (S : Subring R),
        IsMaximalSubfield S →
        ∀ f g : Polynomial S,
          let K := FractionRing R
          let emb : S →+* K := (algebraMap R K).comp S.subtype
          Irreducible f → Irreducible g →
          Irreducible (f.map emb) → Irreducible (g.map emb) →
          Nonempty ((Polynomial K ⧸ Ideal.span {f.map emb}) ≃ₐ[K]
            (Polynomial K ⧸ Ideal.span {g.map emb})) →
          Nonempty ((Polynomial S ⧸ Ideal.span {f}) ≃ₐ[S]
            (Polynomial S ⧸ Ideal.span {g})) := by
  sorry

end OMA.S_mo_507808
