import Mathlib

/-!
# Hardy-Littlewood in Sobolev Spaces

Source: https://mathoverflow.net/questions/323465
Credit: @ogaarden

Asked by Sanchit (2019), no answers. In dimension `3`, for `0 < ν < 3`, the source asks:
is the following inequality true (for some Sobolev exponent `s = s(ν)`)?

  `‖ ∫ |v - v_*|^{-ν} f(v_*) dv_* ‖_{L^∞_v} ≤ ‖f‖_{H^{s(ν)}}`.

The follow-up ("if `ν < 2`, can we arrange `s < 1/2`?") refines the main question and is
not part of the statement below, which is the main question.

Translation notes.

* The source writes the inequality without a constant, exactly as it writes the
  Hardy-Littlewood-Sobolev inequality it quotes (which only holds with a constant). The
  standard reading, used here, is "`≤ C ‖f‖_{H^s}` for a constant `C` independent of `f`".
* `s(ν)` is a real exponent depending only on `ν`; it is quantified after `ν`. Allowing
  every real `s` loses nothing: `‖f‖_{H^s}` is nondecreasing in `s`.
* As usual for an a priori estimate, `f` ranges over the Schwartz functions `𝓢(ℝ³, ℂ)`,
  which are dense in every `H^s`. For such `f` and `0 < ν < 3` the integral converges
  absolutely for every `v` and defines a continuous function of `v`, so its `L^∞` norm
  is the supremum over `v` of its absolute value; the statement bounds it at every `v`.
* `‖f‖_{H^s}^2 = ∫ (1 + |ξ|^2)^s |f̂(ξ)|^2 dξ` with Mathlib's Fourier transform `𝓕`
  (the `2π` convention). Other normalisations change `‖·‖_{H^s}` only by factors bounded
  above and below by positive constants depending on `s`, which the constant `C` absorbs.
* At `v_* = v` the kernel is evaluated as `0 ^ (-ν) = 0` (Mathlib's `Real.rpow`); this is
  a single point, so it does not affect the integral.
-/

namespace OMA.S_mo_323465

open MeasureTheory
open scoped FourierTransform

/-- Euclidean space `ℝ³`. -/
abbrev V := EuclideanSpace ℝ (Fin 3)

/-- The Riesz potential `∫ |v - v_*|^{-ν} f(v_*) dv_*` of the source. -/
noncomputable def riesz (ν : ℝ) (f : SchwartzMap V ℂ) (v : V) : ℂ :=
  ∫ w, ((‖v - w‖ ^ (-ν) : ℝ) : ℂ) * f w

/-- The Sobolev norm `‖f‖_{H^s} = (∫ (1 + |ξ|^2)^s |f̂(ξ)|^2 dξ)^{1/2}`. -/
noncomputable def sobolevNorm (s : ℝ) (f : SchwartzMap V ℂ) : ℝ :=
  Real.sqrt (∫ ξ, (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 (⇑f) ξ‖ ^ 2)

/-- The source's question: for every `0 < ν < 3` in dimension `3`, there is an exponent
`s = s(ν)` and a constant `C` with `‖∫ |v - v_*|^{-ν} f(v_*) dv_*‖_{L^∞} ≤ C ‖f‖_{H^s}`. -/
theorem main : ∀ ν : ℝ, 0 < ν → ν < 3 → ∃ s : ℝ, ∃ C : ℝ,
    ∀ (f : SchwartzMap V ℂ) (v : V), ‖riesz ν f v‖ ≤ C * sobolevNorm s f := by
  sorry

end OMA.S_mo_323465
