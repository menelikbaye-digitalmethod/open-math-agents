import Mathlib

namespace OMA.S_mo_353049

universe u v

/--
MathOverflow question by M A Sofi.
https://mathoverflow.net/questions/353049

A Banach space is linearly isomorphic to a Hilbert space if there exists a
bilipschitz norm-attaining equivalence from the sphere of its dual onto its own
sphere.

The question leaves the scalar field implicit. We use `RCLike` for the usual real
and complex conventions, with the same field for the space, its dual, and the
Hilbert space. In the sentence introducing the norm-attaining map, the dual
`X →L[𝕜] 𝕜` carries its operator norm, and evaluation equals the scalar one.
The sentence defining the unit spheres gives `Metric.sphere 0 1` with its
inherited norm metric. We read bilipschitz equivalence as a bijection whose
forward and inverse maps are Lipschitz, as in Hannes's answer using the inverse
on the entire sphere. The conclusion uses a continuous linear equivalence to a
complete inner product space for the isomorphism in the question.

With exact rational arithmetic, we checked evaluation and pairwise distances
on six unit inputs in the Euclidean plane and in the complex line. The
Euclidean identification and complex conjugation each gave evaluation one,
preserved distances in both directions, and inverted themselves. In the real
max-norm plane, we compared four pairs of unit dual functionals proportional
to `(1, ±1/n)`. Their dual distances were `2/(n+1)`, while their unique
norming points had distance two.
-/
theorem main :
    ∀ (𝕜 : Type v) [RCLike 𝕜] (X : Type u)
      [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X],
    (∃ F : Metric.sphere (0 : X →L[𝕜] 𝕜) 1 ≃ Metric.sphere (0 : X) 1,
      (∀ xStar : Metric.sphere (0 : X →L[𝕜] 𝕜) 1, xStar.val (F xStar).val = 1) ∧
      (∃ L : NNReal, LipschitzWith L F) ∧
      (∃ L : NNReal, LipschitzWith L F.symm)) →
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H)
      (_ : CompleteSpace H), Nonempty (X ≃L[𝕜] H) := by
  sorry

end OMA.S_mo_353049
