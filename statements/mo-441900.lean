import Mathlib

/-!
# Right transferred model structure on the category of algebras in a Grothendieck topos

Source: https://mathoverflow.net/questions/441900

The question asks:
Let `M` be a model category that is a Grothendieck topos, and let `T` be a multisorted finitary
algebraic theory with set of sorts `S`. Does the right transferred model structure on the category
of `T`-algebras in `M` (along the forgetful functor `Alg_T(M) ⥤ M^S`) always exist?

Translation choices.
* A Grothendieck topos is a category `M : Type 1` (`[Category.{0} M]`) equivalent to the category
  `Sheaf J Type` of sheaves of sets on some small site `(C, J)`. We also include `[HasLimits M]`
  and `[HasColimits M]` as hypotheses (matching the bicomplete model category convention).
* A model category structure on `M` is Mathlib's `HomotopicalAlgebra.ModelCategory M`.
* A multisorted finitary algebraic theory `T` is given by a multisorted finitary signature
  (a type of sorts, a type of operation symbols with finite arities, input sorts, and output sort)
  together with a family of equations between well-sorted terms in finite variable contexts.
* A `T`-algebra in `M` consists of a carrier object in `M` for each sort and a morphism in `M`
  interpreting each operation symbol from the finite product of its input carriers to its output
  carrier, satisfying all equations of `T`. Morphisms are families of morphisms in `M` commuting
  with every operation.
* A right transferred model structure on `Algebra T M` along the forgetful functor to `M^S` is a
  `HomotopicalAlgebra.ModelCategory (Algebra T M)` whose weak equivalences and fibrations are
  created sortwise by the forgetful functor to `M`.
-/

namespace OMA.S_mo_441900

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

/-- A category `M` is a Grothendieck topos if it is equivalent to `Sheaf J Type` for some
small category `C` and Grothendieck topology `J` on `C`. -/
def IsGrothendieckTopos (M : Type 1) [Category.{0} M] : Prop :=
  ∃ (C : Type) (_ : SmallCategory C) (J : GrothendieckTopology C),
    Nonempty (M ≌ Sheaf J Type)

/-- A multisorted finitary algebraic signature. -/
structure MultisortedSignature where
  SortIdx : Type
  Op : Type
  arity : Op → ℕ
  dom : (o : Op) → Fin (arity o) → SortIdx
  cod : Op → SortIdx

/-- Well-sorted terms over a multisorted signature `sig` in a finite variable context `ctx`. -/
inductive Term (sig : MultisortedSignature) {n : ℕ} (ctx : Fin n → sig.SortIdx) :
    sig.SortIdx → Type
  | var (i : Fin n) : Term sig ctx (ctx i)
  | app (o : sig.Op) (args : ∀ k : Fin (sig.arity o), Term sig ctx (sig.dom o k)) :
      Term sig ctx (sig.cod o)

/-- An equation between two well-sorted terms in a common finite variable context. -/
structure Equation (sig : MultisortedSignature) where
  n : ℕ
  ctx : Fin n → sig.SortIdx
  sort : sig.SortIdx
  lhs : Term sig ctx sort
  rhs : Term sig ctx sort

/-- A multisorted finitary algebraic theory: a signature together with a family of equations. -/
structure FinitaryAlgebraicTheory where
  sig : MultisortedSignature
  EqIdx : Type
  eqs : EqIdx → Equation sig

/-- Categorical interpretation of a term in a category `M` with finite products. -/
noncomputable def evalTerm {sig : MultisortedSignature} {M : Type 1}
    [Category.{0} M] [HasFiniteProducts M]
    (carrier : sig.SortIdx → M)
    (interp : ∀ o : sig.Op,
      (∏ᶜ fun i : Fin (sig.arity o) => carrier (sig.dom o i)) ⟶ carrier (sig.cod o))
    {n : ℕ} {ctx : Fin n → sig.SortIdx} {s : sig.SortIdx} :
    Term sig ctx s → ((∏ᶜ fun i : Fin n => carrier (ctx i)) ⟶ carrier s)
  | .var i => Pi.π (fun j : Fin n => carrier (ctx j)) i
  | .app o args => Pi.lift (fun k => evalTerm carrier interp (args k)) ≫ interp o

/-- A `T`-algebra internal to a category `M` with finite products. -/
structure Algebra (T : FinitaryAlgebraicTheory) (M : Type 1)
    [Category.{0} M] [HasFiniteProducts M] where
  carrier : T.sig.SortIdx → M
  op : ∀ o : T.sig.Op,
    (∏ᶜ fun i : Fin (T.sig.arity o) => carrier (T.sig.dom o i)) ⟶ carrier (T.sig.cod o)
  eq_holds : ∀ e : T.EqIdx,
    evalTerm carrier op (T.eqs e).lhs = evalTerm carrier op (T.eqs e).rhs

/-- A homomorphism of `T`-algebras in `M`. -/
structure AlgebraHom {T : FinitaryAlgebraicTheory} {M : Type 1}
    [Category.{0} M] [HasFiniteProducts M] (A B : Algebra T M) where
  hom : ∀ s : T.sig.SortIdx, A.carrier s ⟶ B.carrier s
  map_op : ∀ o : T.sig.Op,
    Limits.Pi.map (fun i : Fin (T.sig.arity o) => hom (T.sig.dom o i)) ≫ B.op o =
      A.op o ≫ hom (T.sig.cod o)

instance algebraCategory (T : FinitaryAlgebraicTheory) (M : Type 1)
    [Category.{0} M] [HasFiniteProducts M] : Category.{0} (Algebra T M) where
  Hom := AlgebraHom
  id A :=
    { hom := fun s => 𝟙 (A.carrier s)
      map_op := fun o => by
        rw [Category.comp_id]
        have h : Limits.Pi.map (fun i : Fin (T.sig.arity o) => 𝟙 (A.carrier (T.sig.dom o i))) =
            𝟙 _ := by
          apply Limits.Pi.hom_ext
          intro i
          simp
        rw [h, Category.id_comp] }
  comp f g :=
    { hom := fun s => f.hom s ≫ g.hom s
      map_op := fun o => by
        have h : Limits.Pi.map
            (fun i : Fin (T.sig.arity o) => f.hom (T.sig.dom o i) ≫ g.hom (T.sig.dom o i)) =
            Limits.Pi.map (fun i : Fin (T.sig.arity o) => f.hom (T.sig.dom o i)) ≫
              Limits.Pi.map (fun i : Fin (T.sig.arity o) => g.hom (T.sig.dom o i)) := by
          apply Limits.Pi.hom_ext
          intro i
          simp
        rw [h, Category.assoc, g.map_op o, ← Category.assoc, f.map_op o, Category.assoc] }
  id_comp f := by
    cases f
    congr 1
    funext s
    exact Category.id_comp _
  comp_id f := by
    cases f
    congr 1
    funext s
    exact Category.comp_id _
  assoc f g h := by
    cases f
    cases g
    cases h
    congr 1
    funext s
    exact Category.assoc _ _ _

/-- Existence of the right transferred model structure on `Algebra T M` along the forgetful
functor to `M^S`, where weak equivalences and fibrations are created sortwise in `M`. -/
def ExistsRightTransferredModelStructure (T : FinitaryAlgebraicTheory) (M : Type 1)
    [Category.{0} M] [ModelCategory M] : Prop :=
  ∃ (_ : ModelCategory (Algebra T M)),
    (∀ {A B : Algebra T M} (f : A ⟶ B),
      WeakEquivalence f ↔ ∀ s : T.sig.SortIdx, WeakEquivalence (f.hom s)) ∧
    (∀ {A B : Algebra T M} (f : A ⟶ B),
      Fibration f ↔ ∀ s : T.sig.SortIdx, Fibration (f.hom s))

theorem main :
    ∀ (M : Type 1) [Category.{0} M] [ModelCategory M] [HasLimits M] [HasColimits M],
      IsGrothendieckTopos M →
      ∀ (T : FinitaryAlgebraicTheory),
        ExistsRightTransferredModelStructure T M := by
  sorry

end OMA.S_mo_441900
