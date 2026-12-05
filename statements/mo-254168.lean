import Mathlib

/-!
# Factorially closed subrings

Source: https://mathoverflow.net/questions/254168
Credit: @thomasfredrickson

The post quotes Lemma 3.2: let `A` be a UFD and `R ⊆ A` a subring with `R^* = A^*`. Then the following
are equivalent: (i) every irreducible element of `R` remains irreducible in `A`; (ii) `R` is factorially
closed in `A`, i.e. if `x, y ∈ A` satisfy `x * y ∈ R - {0}`, then `x, y ∈ R`.
It asks whether a similar result holds when the UFD assumption is replaced by the weaker assumption that
`A` is atomic and every nonzero nonunit of `A` has only finitely many nonassociate irreducible divisors,
perhaps together with the additional assumptions `A = R[a]` with `a` algebraic over `R` (and irreducible
in `A`), or `R ⊆ A` an integral extension.

Formalization notes:
* `main` asserts the equivalence (i) ⇔ (ii) under ALL of the suggested assumptions at once (the strongest
  combination), so a refutation of `main` shows that none of the suggested weaker hypotheses suffices.
* `A` is an integral domain and `R` a subring of `A`; `R^* = A^*` says that the units of `A` are exactly the
  images of the units of `R`.
* Atomic: every nonzero nonunit is a finite product of irreducible elements.
* Finitely many nonassociate irreducible divisors: for every nonzero nonunit `x`, the set of associate
  classes of irreducible divisors of `x` is finite.
* `A = R[a]` is `Subring.closure (insert a R) = ⊤`. The element `a` is assumed integral over `R` (root of a
  monic polynomial with coefficients in `R`); together with `A = R[a]` this makes `R ⊆ A` an integral
  extension and implies that `a` is algebraic over `R`. Finally `a` is irreducible in `A`.
-/

namespace OMA.S_mo_254168

/-- `A` is atomic: every nonzero nonunit is a product of irreducible elements. -/
def IsAtomicDomain (A : Type*) [CommRing A] : Prop :=
  ∀ x : A, x ≠ 0 → ¬ IsUnit x → ∃ f : Multiset A, (∀ b ∈ f, Irreducible b) ∧ f.prod = x

/-- Every nonzero nonunit of `A` has only finitely many nonassociate irreducible divisors. -/
def FinitelyManyIrreducibleDivisors (A : Type*) [CommRing A] : Prop :=
  ∀ x : A, x ≠ 0 → ¬ IsUnit x → (Associates.mk '' {b : A | Irreducible b ∧ b ∣ x}).Finite

theorem main : ∀ (A : Type) [CommRing A] [IsDomain A] (R : Subring A),
    (∀ x : A, IsUnit x ↔ ∃ u : Rˣ, ((u : R) : A) = x) →
    IsAtomicDomain A → FinitelyManyIrreducibleDivisors A →
    ∀ a : A, Subring.closure (insert a (R : Set A)) = ⊤ →
    (∃ p : Polynomial R, p.Monic ∧ p.eval₂ R.subtype a = 0) →
    Irreducible a →
    ((∀ r : R, Irreducible r → Irreducible (r : A)) ↔
      (∀ x y : A, x * y ∈ R → x * y ≠ 0 → x ∈ R ∧ y ∈ R)) := by
  sorry

end OMA.S_mo_254168
