import Mathlib

namespace OMA.S_mo_358485

/-!
MathOverflow 358485, "A spectral characterization of path connected spaces"
(https://mathoverflow.net/questions/358485).

"Let $X$ be a compact Hausdorff topological space with the following property: For every
continuous function $f:X\to \mathbb{C}$ the image $f(X)$ is a path connected subset of
$\mathbb{C}$. Is such a space $X$ necessarily a path connected space?"

`main` is the positive answer: every compact Hausdorff space all of whose continuous complex
images are path connected is path connected.
(The answer is no: the comments point to the extended long line, on which every continuous
real or complex function is eventually constant.)
-/

theorem main :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X],
      (∀ f : C(X, ℂ), IsPathConnected (Set.range f)) → PathConnectedSpace X := by
  sorry

end OMA.S_mo_358485
