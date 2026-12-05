import Mathlib

/-!
# Spaces of injective linear maps: the equal-dimension case of a lemma of Leites–Shchepochkina

Source: https://arxiv.org/abs/2406.16760 (Dimitry Leites, Irina Shchepochkina, The classification
of simple complex Lie superalgebras of polynomial vector fields and their deformations, Lemma
label SS:3.4, titled A useful lemma, used in the proof of the Main technical theorem)

> Let $V$ and $W$ be finite-dimensional vector spaces, and let ${U\subset \Hom(V, W)}$ be a
> subspace such that any non-zero homomorphism $u\in U$ is a monomorphism. Then,
> \dim U\leq\dim W- \dim V+1.

What is stated: the special case `dim V = dim W` of the lemma, where the conclusion reads
`dim U ≤ 1`; the general case `dim V ≠ dim W` is not stated here. The ground field is `ℂ`, as in
the paper (the paper's proof uses the cohomology of complex projective spaces; over `ℝ` the lemma
fails, e.g. left multiplications by quaternions give a 4-dimensional `U` with `dim V = dim W = 4`).

Conventions: `V`, `W` are finite-dimensional complex vector spaces, `Hom(V, W)` is `V →ₗ[ℂ] W`,
`U` is a `Submodule ℂ (V →ₗ[ℂ] W)`, a monomorphism is an injective linear map, and dimensions are
`Module.finrank ℂ`. The inequality is written `dim U + dim V ≤ dim W + 1` to avoid truncated
subtraction in `ℕ`.
-/

namespace OMA.S_arxiv_2406_16760

theorem main :
    ∀ (V W : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (U : Submodule ℂ (V →ₗ[ℂ] W)),
      Module.finrank ℂ V = Module.finrank ℂ W →
      (∀ u ∈ U, u ≠ 0 → Function.Injective u) →
      Module.finrank ℂ U + Module.finrank ℂ V ≤ Module.finrank ℂ W + 1 := by
  sorry

end OMA.S_arxiv_2406_16760
