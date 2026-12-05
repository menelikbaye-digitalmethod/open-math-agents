import Mathlib

/-!
# Resilient subsets inject into intersection subspaces of a central hyperplane arrangement

Source: https://arxiv.org/abs/2401.13143, Lemma 2.3 (Roman Vershynin, "Are most Boolean functions
determined by low frequencies?")

Let x_1, ..., x_N be vectors in R^n, viewed as the normals of a central hyperplane arrangement.
A subset I of the index set is resilient (Definition 2.2) if the linear span of the x_i with
i in I contains no x_j with j outside I. An intersection subspace is the intersection of a
subfamily of the hyperplanes (the empty subfamily gives the whole space). Lemma 2.3, which the
paper attributes implicitly to Zuev, says that the number of intersection subspaces is at least
the number of resilient subsets.

Modelling notes. The ambient space is `EuclideanSpace ℝ (Fin n)` and the system of vectors is an
arbitrary map `x : Fin N → EuclideanSpace ℝ (Fin n)`. The i-th hyperplane is the orthogonal
complement of the line spanned by `x i`; no vector is assumed nonzero (for a zero vector this
complement is the whole space), which only makes the statement more general. Intersection
subspaces are counted as distinct subspaces, not as index sets, via `Set.ncard` of the range of
`intersectionSubspace x`; both sets counted are finite. This is the paper's proved lemma, not its
open Question 1.4, which is not stated here.
-/

namespace OMA.S_arxiv_2401_13143

/-- Definition 2.2: the index set `I` is resilient for the system `x` if the linear span of
the vectors `x i` with `i ∈ I` contains no vector `x j` with `j ∉ I`. -/
def Resilient {N n : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin n)) (I : Finset (Fin N)) : Prop :=
  ∀ j, j ∉ I → x j ∉ Submodule.span ℝ (x '' (I : Set (Fin N)))

/-- The intersection subspace determined by the subfamily `J`: the intersection over `j ∈ J` of
the hyperplanes orthogonal to `x j` (the whole space when `J` is empty). -/
noncomputable def intersectionSubspace {N n : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin n))
    (J : Finset (Fin N)) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  ⨅ j ∈ J, (Submodule.span ℝ {x j})ᗮ

theorem main : ∀ (N n : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin n)),
    Set.ncard {I : Finset (Fin N) | Resilient x I} ≤
      Set.ncard (Set.range (intersectionSubspace x)) := by
  sorry

end OMA.S_arxiv_2401_13143
