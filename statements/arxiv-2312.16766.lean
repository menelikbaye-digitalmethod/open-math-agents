import Mathlib

/-!
# Highest weight condition for graded Jordan weight modules

Source: https://arxiv.org/abs/2312.16766v1 (Conjecture D and the rank-one example in Section 3.3).
Credit: @marcusbuffett

Conjecture D asserts the Cline–Parshall–Scott highest weight condition for
finite-dimensional graded modules over the central extension of the
Tits–Kantor–Koecher algebra. The paper explicitly includes the rank-one free
Jordan algebra. Its central extension is the current algebra sl₂(ℂ)[t].
The statement below is the conjecture on this rank, which suffices for a
counterexample to the claim for all ranks.

A graded module is encoded by its homogeneous projections and its action
on the monomials x tⁿ. Linearity in x and the bracket relations on monomials
give exactly the full polynomial current-algebra action. The highest weight
condition is Definition 3.1 of Cline, Parshall and Scott (1988).
-/

open scoped BigOperators

namespace OMA.S_arxiv_2312_16766

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
abbrev Sl := LieAlgebra.SpecialLinear.sl (Fin 2) ℂ

/-- A finite-dimensional graded representation of the polynomial current algebra. -/
structure Rep where
  V : Type
  [addV : AddCommGroup V]
  [moduleV : Module ℂ V]
  [finiteV : FiniteDimensional ℂ V]
  proj : ℤ → Module.End ℂ V
  orthogonal (i j : ℤ) (v : V) :
    proj i (proj j v) = if i = j then proj j v else 0
  grading : ∃ S : Finset ℤ, (∀ i ∉ S, proj i = 0) ∧ ∀ v : V, (∑ i ∈ S, proj i v) = v
  act : ℕ → Sl →ₗ[ℂ] Module.End ℂ V
  shifts (n : ℕ) (x : Sl) (j : ℤ) (v : V) :
    proj j (act n x v) = act n x (proj (j - n) v)
  bracket (m n : ℕ) (x y : Sl) (v : V) :
    act (m + n) ⁅x, y⁆ v = act m x (act n y v) - act n y (act m x v)

instance (R : Rep) : AddCommGroup R.V := R.addV
instance (R : Rep) : Module ℂ R.V := R.moduleV
instance (R : Rep) : FiniteDimensional ℂ R.V := R.finiteV

structure Hom (X Y : Rep) where
  map : X.V →ₗ[ℂ] Y.V
  grade (i : ℤ) (v : X.V) : map (X.proj i v) = Y.proj i (map v)
  equivariant (n : ℕ) (x : Sl) (v : X.V) : map (X.act n x v) = Y.act n x (map v)

def Injective (I : Rep) : Prop :=
  ∀ (A B : Rep) (u : Hom A B) (f : Hom A I), Function.Injective u.map →
    ∃ g : Hom B I, ∀ v : A.V, g.map (u.map v) = f.map v

def EnoughInjectives : Prop :=
  ∀ A : Rep, ∃ (I : Rep) (f : Hom A I), Function.Injective f.map ∧ Injective I

/-- An isomorphism in the graded module category. -/
def Isomorphic (X Y : Rep) : Prop :=
  ∃ f : Hom X Y, Function.Bijective f.map

def Simple (X : Rep) : Prop :=
  Nontrivial X.V ∧
    ∀ (U : Rep) (i : Hom U X), Function.Injective i.map →
      i.map = 0 ∨ Function.Surjective i.map

/-- Realizes a quotient inside the category by a short exact sequence. -/
def HasQuotient {A B : Rep} (i : Hom A B) (C : Rep) : Prop :=
  ∃ p : Hom B C, Function.Surjective p.map ∧ LinearMap.ker p.map = LinearMap.range i.map

/-- For finite length objects a simple is a composition factor exactly when it is a subquotient. -/
def CompositionFactor (S X : Rep) : Prop :=
  ∃ (U : Rep) (i : Hom U X) (p : Hom U S), Function.Injective i.map ∧ Function.Surjective p.map

/-- An injective envelope is an essential embedding into an injective object. -/
def IsEnvelope {S I : Rep} (i : Hom S I) : Prop :=
  Function.Injective i.map ∧ Injective I ∧
    ∀ (X : Rep) (g : Hom I X), Function.Injective (g.map.comp i.map) → Function.Injective g.map

/-- The costandard filtration of an injective envelope in CPS Definition 3.1.
Since the envelope is finite dimensional, the filtration has finite length. -/
def HasGoodFiltration {Λ : Type} [PartialOrder Λ]
    (costandard : Λ → Rep) (label : Λ) (I : Rep) : Prop :=
  ∃ (n : ℕ) (F : ℕ → Rep) (inclusion : ∀ k, Hom (F k) I),
    Isomorphic (F 0) (costandard label) ∧ Function.Surjective (inclusion n).map ∧
    (∀ k ≤ n, Function.Injective (inclusion k).map) ∧
    ∀ k < n, ∃ (μ : Λ) (i : Hom (F k) (F (k + 1))),
      label < μ ∧ (inclusion (k + 1)).map.comp i.map = (inclusion k).map ∧
      HasQuotient i (costandard μ)

/-- Cline–Parshall–Scott's highest weight condition on this category.
Directed unions, the Grothendieck condition, finite length, and finiteness
of Hom spaces and composition multiplicities are automatic for these
finite-dimensional representations. -/
structure CPSHighestWeight where
  weights : Type
  [order : PartialOrder weights]
  intervalFinite (a b : weights) : (Set.Icc a b).Finite
  simple : weights → Rep
  simpleObjects (a : weights) : Simple (simple a)
  coversSimples (X : Rep) : Simple X → ∃ a, Isomorphic X (simple a)
  distinctSimples {a b : weights} : Isomorphic (simple a) (simple b) → a = b
  costandard : weights → Rep
  costandardInclusion (a : weights) : Hom (simple a) (costandard a)
  costandardFactors (a : weights) : Function.Injective (costandardInclusion a).map ∧
    ∃ Q : Rep, HasQuotient (costandardInclusion a) Q ∧
      ∀ b, CompositionFactor (simple b) Q → b < a
  enoughInjectives : EnoughInjectives
  envelopes (a : weights) :
    ∃ (I : Rep) (i : Hom (simple a) I), IsEnvelope i ∧ HasGoodFiltration costandard a I

theorem main : Nonempty CPSHighestWeight := by sorry

end OMA.S_arxiv_2312_16766
