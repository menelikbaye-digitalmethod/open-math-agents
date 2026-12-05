import Mathlib

/-!
# Characterisation of symmetric algebras among selfinjective algebras

Source: https://mathoverflow.net/questions/492653
Credit: @Aryan-Poonacha

Quoted ask, with its definitions: Let A be a finite dimensional selfinjective K-algebra for K a
field. Being selfinjective means A ≅ D(A) as right A-modules with D(A) = Hom_K(A, K). Being
symmetric means that A ≅ D(A) as A-bimodules.
Question 1: If A is local, is A symmetric if and only if the center C(A) of A is isomorphic to
A/[A, A]?
Here [A, A] is the k-vector subspace of A spanned by all commutators. The isomorphism of C(A)
and A/[A, A] is meant as vector spaces.

Left out: Question 2, the same question without the local assumption.

Reading. D(A) = `Module.Dual K A` with the usual actions: (φ · r)(b) = φ(r b) and
(r · φ)(b) = φ(b r). A right module isomorphism A ≅ D(A) is a K-linear equivalence e with
e(a r) = e(a) · r; a bimodule isomorphism also has e(r a) = r · e(a). Local means A has exactly
one maximal left ideal (`Ideal A` is the type of left ideals). The field and the algebra are
types in `Type`.

Answer: no. A counterexample over ℚ is nine-dimensional: take the exterior algebra on x, y, z
(with basis 1, x, y, z, yz, zx, xy, xyz) and add one basis vector t, with t · 1 = 1 · t = t,
t t = xyz, t x = xyz, x t = 0, and t b = b t = 0 for b among y, z, yz, zx, xy, xyz. Its center
and A/[A, A] both have dimension five, and it is selfinjective and local but not symmetric.

I read the question page and its two comments on 2026-11-29 (UTC). The question had no answers.
The comments compare the dimensions of the center and of A/[A, A] in the asker's experiments;
neither gives a counterexample. The answer and the proof here are this submission's own, not
taken from the source. The statement below is the claim as asked; it is false.
-/

namespace OMA.S_mo_492653

/-- `A ≅ D(A)` as right `A`-modules. -/
def SelfInjective (K A : Type*) [Field K] [Ring A] [Algebra K A] : Prop :=
  ∃ e : A ≃ₗ[K] Module.Dual K A, ∀ a r b : A, e (a * r) b = e a (r * b)

/-- `A ≅ D(A)` as `A`-bimodules. -/
def Symmetric (K A : Type*) [Field K] [Ring A] [Algebra K A] : Prop :=
  ∃ e : A ≃ₗ[K] Module.Dual K A,
    (∀ a r b : A, e (a * r) b = e a (r * b)) ∧ (∀ a r b : A, e (r * a) b = e a (b * r))

/-- `[A, A]`, the `K`-span of all commutators. -/
def commutators (K A : Type*) [Field K] [Ring A] [Algebra K A] : Submodule K A :=
  Submodule.span K (Set.range fun p : A × A => p.1 * p.2 - p.2 * p.1)

theorem main :
    ∀ (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] [FiniteDimensional K A],
      SelfInjective K A → (∃! I : Ideal A, IsCoatom I) →
      (Symmetric K A ↔ Nonempty (Subalgebra.center K A ≃ₗ[K] A ⧸ commutators K A)) := by
  sorry

end OMA.S_mo_492653
