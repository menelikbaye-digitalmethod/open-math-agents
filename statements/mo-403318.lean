import Mathlib

/-!
# How can one construct this dendrite?

Source: https://mathoverflow.net/questions/403318 (Kevin Beanland, 6 September 2021)
Credit: @sobrien032

“Let $K$ be a dendrite containing for each $n>2$ exactly one cut-point of degree $n$ so that
the cut-points are dense in $K$.” The question asks, “How does one construct $K$?” and
“What is the degree of a cut point?”

`main` states that such a dendrite exists. The proof supplies one by attaching intervals,
following the construction suggested by Bill Johnson and Alessandro Codenotti in the comments.

* A dendrite is a nonempty compact connected locally connected metrizable space containing no
  embedded circle. The topology is Hausdorff. A continuous injection from the complex unit
  circle is an embedding here because its domain is compact and its codomain is Hausdorff.
* The degree of a point is the number of connected components of the space with that point
  deleted. The extended cardinal `ENat.card` records an infinite component count as infinity.
  A cut point is a point whose deletion disconnects the space. Every point of degree greater
  than two is therefore a cut point.
* “The cut-points” refers to the distinguished points of finite degree greater than two.
  This density also implies density of the set of all cut points. The range is all natural
  numbers strictly greater than two, with uniqueness for each such degree separately.
* The Banach space motivation, the history, and the stated consequences for homeomorphisms
  and surjective isometries are background to the construction question.
-/

namespace OMA.S_mo_403318

/-- A dendrite is a locally connected metrizable continuum without a simple closed curve. -/
def IsDendrite (K : Type*) [TopologicalSpace K] : Prop :=
  CompactSpace K ∧ T2Space K ∧ ConnectedSpace K ∧ LocallyConnectedSpace K ∧
    TopologicalSpace.MetrizableSpace K ∧
    ¬ ∃ f : ↥(Metric.sphere (0 : ℂ) 1) → K, Continuous f ∧ Function.Injective f

/-- The number of connected components after deleting the point. -/
noncomputable def degree {K : Type*} [TopologicalSpace K] (x : K) : ℕ∞ :=
  ENat.card (ConnectedComponents ↥({y : K | y ≠ x} : Set K))

/-- There exists a dendrite with a unique point of each finite degree above two, densely. -/
theorem main : ∃ (K : Type) (t : TopologicalSpace K),
    letI := t
    IsDendrite K ∧ (∀ n : ℕ, 2 < n → ∃! x : K, degree x = (n : ℕ∞)) ∧
      Dense {x : K | ∃ n : ℕ, 2 < n ∧ degree x = (n : ℕ∞)} := by
  sorry

end OMA.S_mo_403318
