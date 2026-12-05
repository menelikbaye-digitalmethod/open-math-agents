import Mathlib

/-!
Smith and Wang ask for tractably computable linear isomorphism invariants
over rings other than ℂ (https://arxiv.org/abs/1910.09751, Section 1.2).
For finite underlying modules over any commutative ring, evaluate finite
systems of homogeneous linear equations involving the two pique operators.
The numbers of solutions form a complete family of invariants.

Each entry is obtainable by integer linear algebra. In the explicit finite
abelian group model, present the additive group by one generator per element
and the addition table relations. In a product take one copy per equation.
Adjoining the columns below presents the quotient by their image subgroup.
Its order is the product of Smith diagonal entries. This uses polynomially
many rows, columns and term evaluations per test. Completeness concerns the
family of tests; it does not assert a polynomial bound on their number.
-/

namespace OMA.S_arxiv_1910_09751

open scoped Classical

structure Pique (S A : Type) [CommRing S] [AddCommGroup A] [Module S A] where
  right : A ≃ₗ[S] A
  left : A ≃ₗ[S] A

inductive Term (S ι : Type) where
  | var : ι → Term S ι
  | add : Term S ι → Term S ι → Term S ι
  | sub : Term S ι → Term S ι → Term S ι
  | smul : S → Term S ι → Term S ι
  | right : Term S ι → Term S ι
  | left : Term S ι → Term S ι

variable {S A B ι : Type} [CommRing S] [AddCommGroup A] [Module S A]
  [AddCommGroup B] [Module S B]

def value (P : Pique S A) (v : ι → A) : Term S ι → A
  | .var i => v i
  | .add t u => value P v t + value P v u
  | .sub t u => value P v t - value P v u
  | .smul s t => s • value P v t
  | .right t => P.right (value P v t)
  | .left t => P.left (value P v t)

noncomputable def entry (P : Pique S A) (E : Finset (Term S ι)) : ℕ :=
  Nat.card {v : ι → A // ∀ t ∈ E, value P v t = 0}

noncomputable def columns (P : Pique S A) (E : Finset (Term S ι)) :
    AddSubgroup (E → A) := AddSubgroup.closure (Set.range
    (fun z : ι × A => fun t : E => value P (Pi.single z.1 z.2) t.val))

def Isomorphic (P : Pique S A) (Q : Pique S B) : Prop :=
  ∃ e : A ≃ₗ[S] B, (∀ a, e (P.right a) = Q.right (e a)) ∧
    (∀ a, e (P.left a) = Q.left (e a))

theorem main : ∀ (S A B : Type) [CommRing S] [AddCommGroup A] [Module S A]
    [Fintype A] [AddCommGroup B] [Module S B] [Fintype B] (P : Pique S A) (Q : Pique S B),
    (Isomorphic P Q ↔ ∀ (ι : Type) [Fintype ι] (E : Finset (Term S ι)), entry P E = entry Q E) ∧
    (∀ (ι : Type) [Fintype ι] (E : Finset (Term S ι)),
      entry P E * Nat.card (columns P E) = Fintype.card A ^ Fintype.card ι) := by
  sorry

end OMA.S_arxiv_1910_09751
