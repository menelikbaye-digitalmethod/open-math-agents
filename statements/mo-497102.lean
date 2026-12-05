import Mathlib

/-!
# MathOverflow 497102

Source: https://mathoverflow.net/questions/497102

The post collects several open Ext-nonvanishing conjectures for modules
over noetherian rings. This file formalizes the ones stated there for
finite-dimensional algebras and for group algebras (the comment on the
principal-block conjecture only supplies earlier references, and does
not settle any of the claims).

A later remark in the post asks for related lists in the commutative
noetherian setting and mentions a Hochschild-cohomology statement for
blocks of group algebras with nontrivial defect; those items are not
included in `main`.

Conventions: modules are left modules; `D(A)` is the `k`-linear dual
`Hom_k(A, k)`, made into a left `A`-module by `(a • f)(x) = f(x * a)`;
an algebra is self-injective when the left regular module is injective;
the grade of a module is the least degree in which `Ext^i(M, A)` is
nonzero (or `⊤` if it always vanishes); two simples lie in the same
block of a finite-dimensional algebra when they lie in the same
linkage class for the Ext-quiver.
-/

open CategoryTheory CategoryTheory.Limits MonoidAlgebra Representation

namespace OMA.S_mo_497102

universe u

/-- Right multiplication by a fixed element, as a `k`-linear map. -/
noncomputable def mulRightLinear (k A : Type u) [Field k] [Ring A] [Algebra k A]
    (a : A) : A →ₗ[k] A where
  toFun x := x * a
  map_add' x y := add_mul x y a
  map_smul' r x := Algebra.smul_mul_assoc r x a

/-- The left `A`-module structure on `D(A) = Hom_k(A, k)`. -/
noncomputable instance dualLeftModule (k A : Type u) [Field k] [Ring A] [Algebra k A] :
    Module A (Module.Dual k A) where
  smul a f := f.comp (mulRightLinear k A a)
  one_smul f := by
    ext x
    change f (x * (1 : A)) = f x
    simp
  mul_smul a b f := by
    ext x
    change f (x * (a * b)) = f (x * a * b)
    simp [mul_assoc]
  smul_zero a := by
    ext x
    change (0 : Module.Dual k A) (x * a) = (0 : Module.Dual k A) x
    simp
  smul_add a f g := by
    ext x
    change (f + g) (x * a) = f (x * a) + g (x * a)
    simp
  add_smul a b f := by
    ext x
    change f (x * (a + b)) = f (x * a) + f (x * b)
    simp [mul_add]
  zero_smul f := by
    ext x
    change f (x * (0 : A)) = (0 : Module.Dual k A) x
    simp [mul_zero]

/-- The standard duality module `D(A)`. -/
noncomputable def dualModule (k A : Type u) [Field k] [Ring A] [Algebra k A] :
    ModuleCat.{u} A :=
  ModuleCat.of A (Module.Dual k A)

/-- The regular left module `A`. -/
noncomputable def regularModule (A : Type u) [Ring A] : ModuleCat.{u} A :=
  ModuleCat.of A A

/-- An algebra is self-injective when the left regular module is injective. -/
def IsSelfInjectiveAlgebra (A : Type u) [Ring A] : Prop :=
  Injective (regularModule A)

/-- The first Tachikawa conjecture: if `A` is not self-injective, then
some `Ext^i(D(A), A)` is nonzero. -/
def FirstTachikawa (k A : Type u) [Field k] [Ring A] [Algebra k A]
    [CategoryTheory.HasExt.{u} (ModuleCat.{u} A)] : Prop :=
  ¬ IsSelfInjectiveAlgebra A →
    ∃ i : ℕ, 1 ≤ i ∧
      ¬ Subsingleton
        (CategoryTheory.Abelian.Ext.{u} (dualModule k A) (regularModule A) i)

/-- The second Tachikawa conjecture: if `A` is self-injective, then
every non-projective module `M` has some `Ext^i(M, M)` nonzero. -/
def SecondTachikawa (A : Type u) [Ring A]
    [CategoryTheory.HasExt.{u} (ModuleCat.{u} A)] : Prop :=
  IsSelfInjectiveAlgebra A →
    ∀ (M : ModuleCat.{u} A),
      ¬ Projective M →
        ∃ i : ℕ, 1 ≤ i ∧
          ¬ Subsingleton (CategoryTheory.Abelian.Ext.{u} M M i)

/-- The grade of a module, or `⊤` if `Ext^i(M, A)` vanishes for all `i`. -/
noncomputable def grade (A : Type u) [Ring A]
    [CategoryTheory.HasExt.{u} (ModuleCat.{u} A)]
    (M : ModuleCat.{u} A) : WithTop ℕ :=
  sInf {(n : WithTop ℕ) | ∃ i : ℕ, n = i ∧
    ¬ Subsingleton (CategoryTheory.Abelian.Ext.{u} M (regularModule A) i)}

/-- The strong Nakayama conjecture: every module has finite grade. -/
def StrongNakayama (A : Type u) [Ring A]
    [CategoryTheory.HasExt.{u} (ModuleCat.{u} A)] : Prop :=
  ∀ (M : ModuleCat.{u} A), grade A M ≠ ⊤

/-- The generalised Nakayama conjecture: every simple module has finite
grade. -/
def GeneralisedNakayama (A : Type u) [Ring A]
    [CategoryTheory.HasExt.{u} (ModuleCat.{u} A)] : Prop :=
  ∀ (S : ModuleCat.{u} A), Simple S → grade A S ≠ ⊤

/-- The extreme no-loop conjecture: if `Ext¹(S, S) ≠ 0` for a simple
module `S`, then `Ext^i(S, S) ≠ 0` for infinitely many `i`. -/
def ExtremeNoLoop (A : Type u) [Ring A]
    [CategoryTheory.HasExt.{u} (ModuleCat.{u} A)] : Prop :=
  ∀ (S : ModuleCat.{u} A),
    Simple S →
      ¬ Subsingleton (CategoryTheory.Abelian.Ext.{u} S S 1) →
        Set.Infinite {i : ℕ |
          ¬ Subsingleton (CategoryTheory.Abelian.Ext.{u} S S i)}

/-- The group algebra `k[G]`. -/
abbrev groupAlgebra (k G : Type*) [Semiring k] [Group G] : Type _ :=
  MonoidAlgebra k G

/-- The trivial `k[G]`-module `k`. -/
noncomputable def trivialModule (k G : Type u) [Field k] [Group G] :
    ModuleCat.{u} (groupAlgebra k G) :=
  ModuleCat.of (groupAlgebra k G) (trivial k G k).asModule

/-- If `Ext¹(S, S) ≠ 0` for a simple `k[G]`-module, then
`Ext^i(S, S) ≠ 0` for every `i ≥ 1`. -/
def SimpleExtPersistence (k G : Type u) [Field k] [Group G]
    [CategoryTheory.HasExt.{u} (ModuleCat.{u} (groupAlgebra k G))] : Prop :=
  ∀ (S : ModuleCat.{u} (groupAlgebra k G)),
    Simple S →
      ¬ Subsingleton (CategoryTheory.Abelian.Ext.{u} S S 1) →
        ∀ i : ℕ, 1 ≤ i →
          ¬ Subsingleton (CategoryTheory.Abelian.Ext.{u} S S i)

/-- The same persistence statement, with "simple" weakened to
"indecomposable". -/
def IndecomposableExtPersistence (k G : Type u) [Field k] [Group G]
    [CategoryTheory.HasExt.{u} (ModuleCat.{u} (groupAlgebra k G))] : Prop :=
  ∀ (S : ModuleCat.{u} (groupAlgebra k G)),
    Indecomposable S →
      ¬ Subsingleton (CategoryTheory.Abelian.Ext.{u} S S 1) →
        ∀ i : ℕ, 1 ≤ i →
          ¬ Subsingleton (CategoryTheory.Abelian.Ext.{u} S S i)

/-- The group algebra of the symmetric group in characteristic not `2`
has no loops: `Ext¹(S, S) = 0` for every simple module. -/
def SymmetricGroupNoLoops (k : Type u) [Field k] (n : ℕ)
    [CategoryTheory.HasExt.{u} (ModuleCat.{u} (groupAlgebra k (Equiv.Perm (Fin n))))] :
    Prop :=
  ringChar k ≠ 2 →
    ∀ (S : ModuleCat.{u} (groupAlgebra k (Equiv.Perm (Fin n)))),
      Simple S →
        Subsingleton (CategoryTheory.Abelian.Ext.{u} S S 1)

/-- Two simples are adjacent in the Ext-quiver if `Ext¹` does not
vanish in at least one direction. -/
def ExtAdjacent (A : Type u) [Ring A]
    [CategoryTheory.HasExt.{u} (ModuleCat.{u} A)]
    (S T : ModuleCat.{u} A) : Prop :=
  ¬ Subsingleton (CategoryTheory.Abelian.Ext.{u} S T 1) ∨
    ¬ Subsingleton (CategoryTheory.Abelian.Ext.{u} T S 1)

/-- Linkage of modules along the Ext-quiver. For finite-dimensional
algebras, the linkage classes of simples are the blocks. -/
inductive InSameLinkageClass {A : Type u} [Ring A]
    [CategoryTheory.HasExt.{u} (ModuleCat.{u} A)] :
    ModuleCat.{u} A → ModuleCat.{u} A → Prop
  | refl (S : ModuleCat.{u} A) : InSameLinkageClass S S
  | step {S T U : ModuleCat.{u} A} :
      InSameLinkageClass S T → ExtAdjacent A T U → Simple U →
        InSameLinkageClass S U

/-- A simple module lies in the principal block when it is linked to
the trivial module. -/
def InPrincipalBlock (k G : Type u) [Field k] [Group G]
    [CategoryTheory.HasExt.{u} (ModuleCat.{u} (groupAlgebra k G))]
    (S : ModuleCat.{u} (groupAlgebra k G)) : Prop :=
  Simple S ∧ InSameLinkageClass S (trivialModule k G)

/-- A simple module in the principal block has some `Ext^i(S, k)`
nonzero. -/
def PrincipalBlockSimpleExt (k G : Type u) [Field k] [Group G]
    [CategoryTheory.HasExt.{u} (ModuleCat.{u} (groupAlgebra k G))] : Prop :=
  ∀ (S : ModuleCat.{u} (groupAlgebra k G)),
    InPrincipalBlock k G S →
      ∃ i : ℕ, ¬ Subsingleton
        (CategoryTheory.Abelian.Ext.{u} S (trivialModule k G) i)

/-- The Ext-nonvanishing conjectures recorded in the post, for
finite-dimensional algebras and for group algebras. -/
theorem main :
    (∀ (k A : Type u) [Field k] [Ring A] [Algebra k A] [Module.Finite k A]
      [CategoryTheory.HasExt.{u} (ModuleCat.{u} A)],
      FirstTachikawa k A ∧ SecondTachikawa A ∧ StrongNakayama A ∧
        GeneralisedNakayama A ∧ ExtremeNoLoop A) ∧
    (∀ (k G : Type u) [Field k] [Group G] [Fintype G]
      [CategoryTheory.HasExt.{u} (ModuleCat.{u} (groupAlgebra k G))],
      SimpleExtPersistence k G ∧ IndecomposableExtPersistence k G ∧
        PrincipalBlockSimpleExt k G) ∧
    (∀ (k : Type u) [Field k] (n : ℕ)
      [CategoryTheory.HasExt.{u}
        (ModuleCat.{u} (groupAlgebra k (Equiv.Perm (Fin n))))],
      SymmetricGroupNoLoops k n) := by
  sorry

end OMA.S_mo_497102
