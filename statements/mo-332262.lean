import Mathlib

/-!
# When does a function space with compact-open topology have countable chain condition?

Source: https://mathoverflow.net/questions/332262
Credit: @Yatima1984

The question asks, in its second paragraph (quoted):
`McCoy and Ntantu [Topological Properties of Spaces of Continuous Functions, Page 68] pointed out
that Vidossich had prove that $C_k(X)$ has ccc if $X$ is submetrizable. Who can give a proof of
this statement?`

Asks left out: the open-ended first paragraph asking for general necessary and sufficient conditions
and references.

Reading choices, all standard (following McCoy and Ntantu, *Topological Properties of Spaces of
Continuous Functions*):
* `$C_k(X)$` is the space `C(X, ℝ)` of continuous real-valued functions on `X` endowed with the
  compact-open topology (`ContinuousMap.compactOpen`, the default topology on `C(X, ℝ)` in Mathlib).
* `X` is submetrizable if there exists a metric space `M` and a continuous injective map `X → M`
  (equivalently, `X` admits a coarser metrizable topology).
* A topological space `Y` has the countable chain condition (ccc) if every family of pairwise
  disjoint nonempty open subsets of `Y` is countable.

There was no posted answer on MathOverflow. The proof in the paired submission is our own.
-/

namespace OMA.S_mo_332262

/-- A topological space `X` is submetrizable if it admits a continuous injection into a metric
space (equivalently, a coarser metrizable topology). -/
def Submetrizable (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (M : Type) (_ : MetricSpace M) (f : X → M), Continuous f ∧ Function.Injective f

/-- A topological space `Y` satisfies the countable chain condition (ccc) if every set of pairwise
disjoint nonempty open subsets of `Y` is countable. -/
def HasCCC (Y : Type) [TopologicalSpace Y] : Prop :=
  ∀ 𝒰 : Set (Set Y), (∀ U ∈ 𝒰, IsOpen U ∧ U.Nonempty) → 𝒰.PairwiseDisjoint id → 𝒰.Countable

theorem main : ∀ (X : Type) [TopologicalSpace X], Submetrizable X → HasCCC C(X, ℝ) := by
  sorry

end OMA.S_mo_332262
