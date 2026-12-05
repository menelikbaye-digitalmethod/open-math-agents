import Mathlib

/-!
# Closure properties of fibrations (cartesian functor)

Source: https://mathoverflow.net/questions/478952
Credit: @isaiahadams7

The post asks:
'Given fibrations $P$ and $Q$ over the same base and a cartesian functor $F$ as shown below.
I know that when $P$ is discrete, one can easily show that $F$ is a fibration. But this is not
true in general when $P$ is not. So if $P$ is not, we take $Q=id_B$ assuming $B$ is nontrivial,
then $F$ is right adjoint to $P$, in the sense that $F$ picks a terminal object in each fiber to
$P$, so $F$ is not a fibration?'

`main` formalizes the asker's question about the case they propose: Q is the identity of a
nontrivial B, P is a fibration that is not discrete, and F is a cartesian functor over B
(so a section of P) picking a terminal object of each fiber of P. The question is whether F
then fails to be a fibration. `main` says that such an F need not be a fibration: not every F
of this shape is fibered. The asker's earlier claims (the discrete case holds, and the general
case fails) and the follow-up remarks about fibers equivalent to the one-object category and
the linked theorem are not covered.

Reading choices:
* Fibration means Mathlib's `Functor.IsFibered` (cartesian lifts exist for every base arrow
  and cartesian arrows compose), which is the usual Grothendieck fibration.
* Cartesian means Mathlib's `Functor.IsCartesian`. With Q the identity of B, a cartesian functor
  is a functor F with `F ⋙ P = 𝟭 B` (strict equality, since the diagram commutes) that sends
  identity-cartesian arrows to P-cartesian arrows. This is the helper `IsCartesianFunctor`.
* B nontrivial means B has two distinct objects (`Nontrivial B`).
* P not discrete means P is not a discrete fibration. A discrete fibration is a functor where
  every base arrow into P b has exactly one lift with codomain b (helper `IsDiscreteFibration`).
* F(R) terminal in the fiber of P over R means that every object x over R has exactly one arrow
  x to F(R) lying over the identity of R (helper `IsFiberTerminal`). That is terminality in
  Mathlib's `Functor.Fiber`. The post says this is what it means for F to be right adjoint to P.
* Categories are taken in `Type` with morphisms in `Type`. A counterexample there answers the
  question.
* The question 'so F is not a fibration?' is read as asking whether F fails to be a fibration in
  general. F is sometimes a fibration (for example P = F = identity, but then P is discrete), so
  the claim that it is never one is not the intended reading.
* The answer is read as yes: `main` is the statement that such an F need not be a fibration.

Disclosure: the question was asked by Siya. The answer by Alec Rhea says that in general F will
not be a fibration (only its restrictions to fibers are), without an explicit example. A comment
by Elias Guisado Villalgordo points to the discrete case as a known proposition.
-/

open CategoryTheory

namespace OMA.S_mo_478952

/-- A functor `F : D ⥤ E` between categories fibered by `P : E ⥤ B` and `Q : D ⥤ B` is
cartesian if it sends every `Q`-cartesian arrow over `f` to a `P`-cartesian arrow over `f`. -/
def IsCartesianFunctor {B E D : Type} [Category.{0} B] [Category.{0} E] [Category.{0} D]
    (P : E ⥤ B) (Q : D ⥤ B) (F : D ⥤ E) : Prop :=
  ∀ {R S : B} (f : R ⟶ S) {a b : D} (φ : a ⟶ b), Q.IsCartesian f φ → P.IsCartesian f (F.map φ)

/-- `P` is a discrete fibration: every arrow `f : R ⟶ P b` has exactly one lift `φ : a ⟶ b`. -/
def IsDiscreteFibration {B E : Type} [Category.{0} B] [Category.{0} E] (P : E ⥤ B) : Prop :=
  ∀ {R : B} {b : E} (f : R ⟶ P.obj b), ∃! x : (Σ a : E, a ⟶ b), P.IsHomLift f x.2

/-- The object `t` is terminal in the fiber of `P` over `R`: every object `x` over `R` has
exactly one arrow `x ⟶ t` lying over the identity of `R`. -/
def IsFiberTerminal {B E : Type} [Category.{0} B] [Category.{0} E] (P : E ⥤ B) (R : B)
    (t : E) : Prop :=
  P.obj t = R ∧ ∀ x : E, P.obj x = R → ∃! g : x ⟶ t, P.IsHomLift (𝟙 R) g

/-- Not every cartesian section `F` of a non-discrete fibration `P` over a nontrivial base
(so `Q` is the identity), picking a terminal object in each fiber of `P`, is a fibration. -/
theorem main : ¬ ∀ (B E : Type) [Category.{0} B] [Category.{0} E] (P : E ⥤ B) (F : B ⥤ E),
    Nontrivial B → P.IsFibered → ¬ IsDiscreteFibration P → F ⋙ P = 𝟭 B →
    IsCartesianFunctor P (𝟭 B) F → (∀ R : B, IsFiberTerminal P R (F.obj R)) → F.IsFibered := by
  sorry

end OMA.S_mo_478952
