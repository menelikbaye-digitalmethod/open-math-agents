import Mathlib

/-!
# Continuous maps between Peano continua

Source: https://mathoverflow.net/questions/477462
Credit: @0jz

A Peano continuum is a compact, connected, metrizable space which is locally connected;
it is nondegenerate if it has more than one point. The question asks, for nondegenerate
Peano continua `X`, `Y`, with `C(X, Y)` the space of continuous maps with the uniform
topology:

* is the identity of `C(X, X)` not isolated (Question 1)?
* does `C(X, Y)` contain no isolated point (Question 2)?

`main` states both questions for all nondegenerate Peano continua. (The third bullet of
the source, an `ε`-`δ` restatement asking for a map `g` uniformly `ε`-close to a given
`f`, is cut off mid-formula in the site's snapshot of the question and appears to be a
metric rephrasing of Question 2; only the two complete questions are stated.)

Formalization notes:
* A Peano continuum is stated as: compact, connected, metrizable (Mathlib's
  `MetrizableSpace`), and locally connected (Mathlib's `LocallyConnectedSpace`).
* Nondegenerate is `Nontrivial`. `C(X, Y)` is Mathlib's `ContinuousMap X Y` with its
  topology; `f` is isolated when the singleton `{f}` is open.

Formalization: AI-generated (OpenCode, model GLM-5.3), submitted by @0jz.
-/

namespace OMA.S_mo_477462

/-- A Peano continuum: a compact, connected, metrizable, locally connected space. -/
def IsPeanoContinuum (X : Type) [TopologicalSpace X] : Prop :=
  CompactSpace X ∧ ConnectedSpace X ∧ LocallyConnectedSpace X ∧
    @TopologicalSpace.MetrizableSpace X _

/-- `f` is an isolated point of the function space `C(X, Y)`. -/
def IsolatedMap (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (f : ContinuousMap X Y) : Prop :=
  IsOpen {f}

/-- The QUESTIONS of MathOverflow 477462: for every nondegenerate Peano continuum `X`,
the identity of `C(X, X)` is not isolated, and for all nondegenerate Peano continua
`X`, `Y`, the space `C(X, Y)` has no isolated point. -/
theorem main :
    ∀ (X : Type) (t : TopologicalSpace X),
      @IsPeanoContinuum X t → Nontrivial X →
        ∀ (Y : Type) (tY : TopologicalSpace Y),
          @IsPeanoContinuum Y tY → Nontrivial Y →
            (∀ f : @ContinuousMap X Y t tY, ¬ @IsolatedMap X Y t tY f) ∧
              ¬ @IsolatedMap X X t t (@ContinuousMap.id X t) := by
  sorry

end OMA.S_mo_477462
