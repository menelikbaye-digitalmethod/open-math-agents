import Mathlib

/-!
# Does each compact topological group admit a discontinuous homomorphism to a Polish group?

Source: https://mathoverflow.net/questions/269124 (Taras Banakh, CC BY-SA 3.0).
Credit: @jeremyfo

The source: Problem. Does each infinite compact topological group `K` admit a discontinuous
homomorphism `h : K → P` to a Polish group `P`?

`main` states the positive answer. A counterexample (an infinite compact group all of whose
homomorphisms to Polish groups are continuous) is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* A compact topological group is Hausdorff, the standard convention for compact groups.
* A Polish group is a topological group whose topology is Polish.
* The Polish group is taken in `Type`. A Polish space has at most continuum many points, so
  this loses nothing.

Not stated here: Problem 0 of the source, the special case of metrizable zero-dimensional
`K`, to which the source reduces the problem.
-/

namespace OMA.S_mo_269124

universe u

theorem main :
    ∀ (K : Type u) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
      [T2Space K] [Infinite K],
      ∃ (P : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : IsTopologicalGroup P)
        (_ : PolishSpace P) (h : K →* P), ¬ Continuous h := by
  sorry

end OMA.S_mo_269124
