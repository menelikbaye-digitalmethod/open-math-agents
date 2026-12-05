import Mathlib

/-!
# A kind of algebraic sphere?

Source: https://mathoverflow.net/questions/393635 (kiran, 2021-05-24; CC BY-SA).
Credit: @Toolbloxindex

Let $Sch$ be the 1-category of schemes. Is there a cosimplicial scheme $D^\bullet$ and a sequence of schemes $S_1, S_2, ...$ such that the geometric realization of the simplicial set $Hom_{Sch}(D^\bullet,S_n)$ is homotopy equivalent to the topological $n$-sphere $S^n$?

Conventions: `AlgebraicGeometry.Scheme.{u}` is the ordinary category of schemes in an arbitrary
universe. A cosimplicial scheme is a `CosimplicialObject` in that category. The positive natural
numbers `ℕ+` index the sequence from 1, and the same cosimplicial scheme serves all indices.
The simplicial set is `D.op ⋙ yoneda.obj (S n)`, with operators given by precomposition.
`SSet.toTop` gives its geometric realization. The sphere is the radius-one metric sphere centered
at zero in real Euclidean space with `n + 1` coordinates, with its subspace topology.
`Nonempty (ContinuousMap.HomotopyEquiv _ _)` expresses the existence of a homotopy equivalence.

Not stated here: The analogous example in topological spaces and the constructions suggested in the
source comment.
-/

namespace OMA.S_mo_393635

open CategoryTheory

universe u

theorem main :
    ∃ (D : CosimplicialObject AlgebraicGeometry.Scheme.{u})
      (S : ℕ+ → AlgebraicGeometry.Scheme.{u}),
      ∀ n : ℕ+, Nonempty (ContinuousMap.HomotopyEquiv
        (SSet.toTop.obj (D.op ⋙ yoneda.obj (S n)))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin ((n : ℕ) + 1))) 1)) := by
  sorry

end OMA.S_mo_393635
