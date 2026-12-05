import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.Complex.Module

/-!
# Does an étale equivalence relation of schemes induce an equivalence relation on points?

Source: https://mathoverflow.net/questions/21751
Credit: @yhay81

For a presentation `R ⇉ U → X` of an algebraic space with `R = U ×_X U`, the question asks
whether the map `|R| → |U| ×_{|X|} |U|` on underlying points is injective. A comment answers
no, with `X = Spec ℝ` and `U = Spec ℂ`.

Stated here: that example, in ring form. Then `R = Spec (ℂ ⊗[ℝ] ℂ)`, and since `|X|` is a
single point, `|U| ×_{|X|} |U|` is `|Spec ℂ| × |Spec ℂ|`. The map sends a prime `p` of
`ℂ ⊗[ℝ] ℂ` to its preimages under the two inclusions `a ↦ a ⊗ 1` and `b ↦ 1 ⊗ b`. The
theorem says this map `PrimeSpectrum (ℂ ⊗[ℝ] ℂ) → PrimeSpectrum ℂ × PrimeSpectrum ℂ` is not
injective.

Not stated here: the general question for étale equivalence relations, the first comment's
claim that the Stacks Project lemma itself holds, and anything about schemes beyond this
affine example.
-/

namespace OMA.S_mo_21751

open TensorProduct

/-- The map `|Spec (ℂ ⊗[ℝ] ℂ)| → |Spec ℂ| × |Spec ℂ|` given by the two projections is not
injective. -/
theorem main :
    ¬ Function.Injective (fun p : PrimeSpectrum (ℂ ⊗[ℝ] ℂ) =>
      (PrimeSpectrum.comap (Algebra.TensorProduct.includeLeft : ℂ →ₐ[ℝ] ℂ ⊗[ℝ] ℂ).toRingHom p,
        PrimeSpectrum.comap (Algebra.TensorProduct.includeRight : ℂ →ₐ[ℝ] ℂ ⊗[ℝ] ℂ).toRingHom
          p)) := by
  sorry

end OMA.S_mo_21751
