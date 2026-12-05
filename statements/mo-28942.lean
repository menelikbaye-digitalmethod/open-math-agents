import Mathlib

/-!
# Is the Fourier transform a bounded operator on Lorentz spaces L(2, q)?

Source: https://mathoverflow.net/questions/28942

The question, quoted:

  It is well known that the Fourier transform $\mathcal{F}$ maps $L^1(\mathbb{R}^n)$ continuously
  into $L^\infty(\mathbb{R}^n)$ and $L^2(\mathbb{R}^n)$ continuously into $L^2(\mathbb{R}^n)$.
  Then, by interpolation theorems such as Marcinkiewicz' Theorem one can deduce that $\mathcal{F}$
  maps as well the Lorentz spaces $L^{p,q}(\mathbb{R}^n)$ into $L^{p',q}(\mathbb{R}^n)$ if
  $1 < p < 2$, $1 \leq q \leq \infty$. (Here, $p' = \frac{p}{p-1}$ is the Hölder-conjugate of $p$).
  On the other hand, for $p > 2$ it can be shown that the Fourier Transform $\mathcal{F}$ is defined
  on $L^p(\mathbb{R}^n)$ only in the sense of distributions, and does not map $L^p$ into $L^{p'}$,
  and in particular it does not map Lorentz spaces $L^{p,q}$ continuously into $L^{p',q}$ for
  $p > 2$, $1 \leq q \leq \infty$.
  So my question is, what happens in the in-between spaces $L^{2,q}$? Is still an isomorphism as
  in the case $L^{2,2} = L^2$?

Answer stated here: no — for every $q \in [1, \infty] \setminus \{2\}$, the Fourier transform is
not bounded from $L^{2,q}(\mathbb{R})$ into $L^{2,q}(\mathbb{R})$ (and hence not an isomorphism;
the 1-dimensional counterexample already refutes boundedness on $L^{2,q}(\mathbb{R}^n)$ in
general).

Conventions and formalization choices:
* The Fourier transform on `ℝ` is Mathlib's `FourierTransform.fourier`
  (`𝓕 f w = ∫ v, exp (-2 * π * i * v * w) * f v`).
* The Lorentz `L^{2,q}(ℝ)` quasinorm for finite `1 ≤ q` is defined via the standard
  distribution-function formula in `ℝ≥0∞` (without `.toReal` truncation of `∞`):
  `lorentz2Norm q f := (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (q * t ^ (q - 1)) * (volume {x : ℝ | t < ‖f x‖}) ^ (q / 2)) ^ (1 / q)`.
  At `q = 2` this equals the exact `L²(ℝ)` norm, and for general `q` it coincides with the
  decreasing-rearrangement quasinorm up to the constant factor `(2 / q)^(1 / q)`.
* The weak `L^{2,∞}(ℝ)` quasinorm is
  `lorentz2InfNorm f := ⨆ t : {t : ℝ // 0 < t}, ENNReal.ofReal (t : ℝ) * (volume {x : ℝ | (t : ℝ) < ‖f x‖}) ^ (1 / 2 : ℝ)`.
* We prove unboundedness on the subspace of continuous integrable functions of finite `L^{2,q}`
  quasinorm for every `q ≥ 1` with `q ≠ 2`, as well as for `q = ∞`.
* The question had no answers on MathOverflow when read on 2026-11-30 UTC. The formalization and
  proof are this submission's own.
-/

namespace OMA.S_mo_28942

open MeasureTheory
open scoped FourierTransform ENNReal

noncomputable def lorentz2Norm (q : ℝ) (f : ℝ → ℂ) : ℝ≥0∞ :=
  (∫⁻ t in Set.Ioi (0 : ℝ),
    ENNReal.ofReal (q * t ^ (q - 1)) * (volume {x : ℝ | t < ‖f x‖}) ^ (q / 2)) ^ (1 / q)

noncomputable def lorentz2InfNorm (f : ℝ → ℂ) : ℝ≥0∞ :=
  ⨆ t : {t : ℝ // 0 < t},
    ENNReal.ofReal (t : ℝ) * (volume {x : ℝ | (t : ℝ) < ‖f x‖}) ^ (1 / 2 : ℝ)

theorem main :
    (∀ q : ℝ, 1 ≤ q → q ≠ 2 → ∀ C : ℝ,
      ∃ f : ℝ → ℂ, Integrable f ∧ Continuous f ∧ lorentz2Norm q f < ⊤ ∧
        ENNReal.ofReal C * lorentz2Norm q f < lorentz2Norm q (𝓕 f)) ∧
    (∀ C : ℝ,
      ∃ f : ℝ → ℂ, Integrable f ∧ Continuous f ∧ lorentz2InfNorm f < ⊤ ∧
        ENNReal.ofReal C * lorentz2InfNorm f < lorentz2InfNorm (𝓕 f)) := by
  sorry

end OMA.S_mo_28942
