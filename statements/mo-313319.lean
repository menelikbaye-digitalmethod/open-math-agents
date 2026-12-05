import Mathlib

/-!
# Is each Peano continuum a topological fractal?

Source: https://mathoverflow.net/questions/313319 (Lviv Scottish Book; the problem is due to
Taras Banakh; CC BY-SA 4.0).
Credit: @jeremyfo

The source: Problem. Is each Peano continuum a topological fractal? A compact Hausdorff space
`X` is a topological fractal if `X = ⋃ i, f i (X)` for some continuous maps
`f 1, …, f n : X → X` such that for any sequence `(g i)` of maps taken among `f 1, …, f n`,
the intersection `⋂ m, g 0 ∘ ⋯ ∘ g m (X)` is a singleton.

`main` states the positive answer. A counterexample is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* A Peano continuum has its standard meaning: a nonempty compact connected locally connected
  metrizable space. Here it is given by a metric space with these properties; nonempty is part
  of Mathlib's `ConnectedSpace`.
* The maps `f 1, …, f n` are indexed by `Fin n`, and a sequence of them by a map `ℕ → Fin n`.
-/

namespace OMA.S_mo_313319

universe u

/-- The composition `f (g 0) ∘ ⋯ ∘ f (g m)`. -/
def comp {X : Type u} {n : ℕ} (f : Fin n → X → X) (g : ℕ → Fin n) : ℕ → X → X
  | 0 => f (g 0)
  | m + 1 => comp f g m ∘ f (g (m + 1))

/-- `X` is a topological fractal: it is covered by the images of finitely many continuous
self-maps `f i`, and for every sequence `g` of indices the intersection of the images of the
compositions `f (g 0) ∘ ⋯ ∘ f (g m)` is a singleton. -/
def IsTopologicalFractal (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (n : ℕ) (f : Fin n → X → X), (∀ i, Continuous (f i)) ∧
    (⋃ i, Set.range (f i)) = Set.univ ∧
    ∀ g : ℕ → Fin n, ∃ x : X, (⋂ m : ℕ, Set.range (comp f g m)) = {x}

theorem main :
    ∀ (X : Type u) [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
      [LocallyConnectedSpace X], IsTopologicalFractal X := by
  sorry

end OMA.S_mo_313319
