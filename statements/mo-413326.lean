import Mathlib

/-!
# Local immersion of finite CW complexes

Source: https://mathoverflow.net/questions/413326 (piper1967, 2022-01-07; CC BY-SA).
Credit: @Toolbloxindex

Given a finite CW complex of dimension $n$, can it be locally immersed into $\mathbb{R}^{2n}$? By local immersion I mean in the sense of Spivak, i.e., every point has a neighborhood where the function is one-one. The claim asserts the existence of one such continuous map for each complex.

Conventions: The dimension $n$ is a natural number. The Hausdorff space `X` has a Mathlib `CWComplex` structure on its whole carrier. `CWComplex.Finite` means there are finitely many cells in total. Exact dimension $n$ means there is an $n$-cell and there are no higher-dimensional cells. The target is `EuclideanSpace ℝ (Fin (2 * n))`, with $2n$ real coordinates indexed from zero. The map is a `ContinuousMap`, and `IsLocallyInjective` means every point belongs to an open set on which that same map is injective.

Not stated here: The introductory assertion about global immersion into Euclidean space and the motivating assertion about global immersion of the indicated Moore spaces into $\mathbb{R}^{2n+1}$.
-/

namespace OMA.S_mo_413326

theorem main :
    ∀ (n : ℕ) (X : Type*) [TopologicalSpace X] [T2Space X]
      [Topology.CWComplex (Set.univ : Set X)]
      [Topology.CWComplex.Finite (Set.univ : Set X)],
      ((Nonempty (Topology.CWComplex.cell (Set.univ : Set X) n) ∧
          (∀ m : ℕ, (n < m → IsEmpty (Topology.CWComplex.cell (Set.univ : Set X) m)))) →
        ∃ f : ContinuousMap X (EuclideanSpace ℝ (Fin (2 * n))), IsLocallyInjective f) := by
  sorry

end OMA.S_mo_413326
