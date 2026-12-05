import Mathlib

/-!
Source: https://mathoverflow.net/questions/317291
Credit: @joaonevess

> Given a Hausdorff, locally compact space $X$, let us consider a
> semi-continuous field $\{A_x\}_{x\in X}$ of C*-algebras over $X$,
> such that $A_x$ is one-dimensional for every $x$ in a dense subset
> $D$ of $X$, while the dimension of $A_x$ is bigger than one for
> $x$ in $X\setminus D$.
>
> Is it possible to build an example in which $D$ fails to be open.

The asker's answer gives an example via a compact projection, with fibers
the algebras of complex continuous functions on the inverse images of
points. This proof uses the same construction with a different compact
projection and one-point or two-point inverse images.

Semi-continuous means upper semicontinuous, as for the fields of a
C(X)-algebra in the answer. We use the local section description.
The distinguished sections form a complex non-unital star algebra, have
dense values in each fiber, have upper semicontinuous norm functions,
and contain every section locally uniformly approximable by them.
Algebras are complex and may be unital or non-unital. Dimensions are
complex vector space dimensions, expressed as cardinal ranks.
There are no numerical source data.
-/

namespace OMA.S_mo_317291

open Set Filter
open scoped Topology Cardinal

def IsUpperField {X : Type} [TopologicalSpace X] {A : X → Type}
    [∀ x, NonUnitalCStarAlgebra (A x)]
    (Γ : NonUnitalStarSubalgebra ℂ (∀ x, A x)) : Prop :=
  (∀ x, Dense (range fun s : Γ => s.1 x)) ∧
  (∀ s ∈ Γ, UpperSemicontinuous fun x => ‖s x‖) ∧
  (∀ s : ∀ x, A x, (∀ x, ∀ ε > (0 : ℝ),
    ∃ t ∈ Γ, ∀ᶠ y in 𝓝 x, ‖s y - t y‖ < ε) → s ∈ Γ)


theorem main :
    ∃ (X : Type) (t : TopologicalSpace X), letI := t
      T2Space X ∧ LocallyCompactSpace X ∧
      ∃ (A : X → Type) (a : ∀ x, NonUnitalCStarAlgebra (A x)), letI := a
        ∃ (Γ : NonUnitalStarSubalgebra ℂ (∀ x, A x)) (D : Set X),
          IsUpperField Γ ∧ Dense D ∧ (¬ IsOpen D) ∧
          (∀ x ∈ D, Module.rank ℂ (A x) = 1) ∧
          (∀ x ∉ D, 1 < Module.rank ℂ (A x)) := by
  sorry

end OMA.S_mo_317291
