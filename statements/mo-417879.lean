import Mathlib

/-!
# Continuity of convolution on an étale Hausdorff groupoid

Source: https://mathoverflow.net/questions/417879

Let $G$ be an étale Hausdorff groupoid, with source and range maps local
homeomorphisms. For continuous compactly supported functions $f,g:G\to\mathbb C$,
why is $(f\star g)(\gamma)=\sum_{\alpha\beta=\gamma}f(\alpha)g(\beta)$ continuous?

Formalization notes:
* A small groupoid is represented by its object type and a Mathlib groupoid
  instance. The arrow space is the dependent sum of all morphism types, with
  topology given independently of the object topology.
* The topological groupoid operations are the unit, inverse, and multiplication
  maps. The pair space for multiplication has the subspace topology, and its
  first coordinate is the arrow applied last in categorical composition.
* The range and source maps are local homeomorphisms and the arrow space is
  Hausdorff. The convolution uses the finite sum on the multiplication fiber,
  with zero contributions omitted by the finite-support sum operation.
* The conclusion asks for continuity. A disproof would exhibit a groupoid and
  continuous compactly supported functions for which this convolution is
  discontinuous.
-/

open CategoryTheory

namespace OMA.S_mo_417879

universe u v

abbrev Arrow (O : Type u) [Groupoid.{v} O] :=
  Σ X : O, Σ Y : O, X ⟶ Y

variable {O : Type u} [Groupoid.{v} O]

def source (a : Arrow O) : O := a.1

def target (a : Arrow O) : O := a.2.1

def unit (x : O) : Arrow O := ⟨x, x, 𝟙 x⟩

def inverse (a : Arrow O) : Arrow O := ⟨target a, source a, Groupoid.inv a.2.2⟩

abbrev Composable (O : Type u) [Groupoid.{v} O] :=
  {p : Arrow O × Arrow O // target p.2 = source p.1}

def multiply (p : Composable O) : Arrow O :=
  ⟨source p.1.2, target p.1.1, p.1.2.2.2 ≫ eqToHom p.2 ≫ p.1.1.2.2⟩

noncomputable def convolution (f g : Arrow O → ℂ) (a : Arrow O) : ℂ :=
  ∑ᶠ p : {p : Composable O // multiply p = a}, f p.1.1.1 * g p.1.1.2

theorem main : ∀ (O : Type u) [Groupoid.{v} O] [TopologicalSpace O]
    [TopologicalSpace (Arrow O)] [T2Space (Arrow O)],
    IsLocalHomeomorph (source : Arrow O → O) →
    IsLocalHomeomorph (target : Arrow O → O) →
    Continuous (unit : O → Arrow O) →
    Continuous (inverse : Arrow O → Arrow O) →
    Continuous (multiply : Composable O → Arrow O) →
    ∀ (f g : Arrow O → ℂ), Continuous f → Continuous g →
      HasCompactSupport f → HasCompactSupport g → Continuous (convolution f g) := by
  sorry

end OMA.S_mo_417879
