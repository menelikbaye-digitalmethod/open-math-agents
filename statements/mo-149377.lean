import Mathlib

/-!
# Replacing commutative C*-algebras by simple ones

Source: https://mathoverflow.net/questions/149377 (Ulrich Pennig, 2013-11-19; CC BY-SA).
Credit: @Toolbloxindex

Is there a simple C$^*$-algebra $A$ with $K_*(A) \cong K_*(\mathbb{C})$ such that there is an injection $Homeo(\mathbb{R}^{2n}) \to Aut(A)$?

Conventions: The dimension parameter ranges over all natural numbers, with Euclidean space given by
`Fin (2 * n) → ℝ` in the product topology. Algebras use Mathlib's complex
`NonUnitalCStarAlgebra` structure, which allows algebras with or without a unit. Simplicity
requires a nonzero algebra whose only norm-closed two-sided ideals are zero and the whole algebra.
The injection is a group homomorphism from all self-homeomorphisms to all complex linear
star-algebra automorphisms, with both groups under composition. Operator K-theory is taken as
a pair of additive groups in degrees zero and one, with a degree-preserving isomorphism.
Each group is presented by norm-homotopy classes of idempotents or invertibles in finite
matrices over the forced unitization, using block sum for addition and killing the classes
from the scalar inclusion. Mathlib supplies the unitization, matrices, paths, free abelian
groups, and group quotients. The carrier of the algebra lies in the statement's universe.

Not stated here: The introductory question about a functorial construction for arbitrary commutative
C*-algebras, the example involving a trivial action on the scalars, and the comment about permuting
tensor factors.
-/

namespace OMA.S_mo_149377

universe u

/-- A nonzero C*-algebra with no proper nonzero norm-closed two-sided ideal. -/
def IsSimpleCStarAlgebra (A : Type u) [NonUnitalCStarAlgebra A] : Prop :=
  Nontrivial A ∧
    ∀ I : TwoSidedIdeal A, IsClosed (I : Set A) → (I = ⊥ ∨ I = ⊤)

/-- The matrices used in degree zero are idempotents, and those in degree one are invertible. -/
def Admissible {R : Type*} [Ring R] {n : ℕ} (degree : Fin 2)
    (x : Matrix (Fin n) (Fin n) R) : Prop :=
  if degree = 0 then x * x = x else IsUnit x

/-- An admissible matrix over the forced complex unitization of the algebra. -/
abbrev KMatrix (A : Type u) [NonUnitalCStarAlgebra A] (degree : Fin 2) (n : ℕ) :=
  {x : Matrix (Fin n) (Fin n) (Unitization ℂ A) // Admissible degree x}

/-- A generator of a K-group consists of its matrix size and its admissible matrix. -/
abbrev KGenerator (A : Type u) [NonUnitalCStarAlgebra A] (degree : Fin 2) :=
  Σ n : ℕ, KMatrix A degree n

/-- The relations identify homotopic matrices, make block sum additive, and kill scalar classes. -/
inductive KRelation (A : Type u) [NonUnitalCStarAlgebra A] (degree : Fin 2) :
    FreeAbelianGroup (KGenerator A degree) → Prop
  | homotopy {n : ℕ} (x y : KMatrix A degree n) (p : Path x y) :
      KRelation A degree (FreeAbelianGroup.of ⟨n, x⟩ - FreeAbelianGroup.of ⟨n, y⟩)
  | blockSum {m n : ℕ} (x : KMatrix A degree m) (y : KMatrix A degree n)
      (z : KMatrix A degree (m + n))
      (h : z.val = Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks x.val 0 0 y.val)) :
      KRelation A degree
        (FreeAbelianGroup.of ⟨m + n, z⟩ - FreeAbelianGroup.of ⟨m, x⟩ -
          FreeAbelianGroup.of ⟨n, y⟩)
  | scalar {n : ℕ} (x : KMatrix A degree n)
      (s : Matrix (Fin n) (Fin n) ℂ) (hs : Admissible degree s)
      (h : x.val = s.map (algebraMap ℂ (Unitization ℂ A))) :
      KRelation A degree (FreeAbelianGroup.of ⟨n, x⟩)

/-- The operator K-group in the given degree, reduced by the split scalar summand. -/
abbrev KGroup (A : Type u) [NonUnitalCStarAlgebra A] (degree : Fin 2) :=
  FreeAbelianGroup (KGenerator A degree) ⧸
    AddSubgroup.closure {r | KRelation A degree r}

theorem main : ∀ n : ℕ, ∃ (A : Type u) (structureA : NonUnitalCStarAlgebra A),
    letI := structureA
    IsSimpleCStarAlgebra A ∧
      (∀ degree : Fin 2, Nonempty (KGroup A degree ≃+ KGroup ℂ degree)) ∧
      (∃ f : ((Fin (2 * n) → ℝ) ≃ₜ (Fin (2 * n) → ℝ)) →* (A ≃⋆ₐ[ℂ] A),
        Function.Injective f) := by sorry

end OMA.S_mo_149377
