import Mathlib

namespace OMA.S_arxiv_2308_16794

open Filter MeasureTheory
open scoped ENNReal Topology

/-- The squared homogeneous Sobolev seminorm in the Gagliardo representation,
up to a positive factor depending only on s. -/
noncomputable def energy (s : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ z : ℝ × ℝ,
    ENNReal.ofReal ((f z.1 - f z.2)^2 / Real.rpow |z.1 - z.2| (1 + 2 * s))

noncomputable def criticalExponent (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 / (1 - 2 * s))

noncomputable def bubble (s a b c : ℝ) (x : ℝ) : ℝ :=
  c * Real.rpow (a + (x - b)^2) (-(1 - 2 * s) / 2)

/-- The Sobolev constant for this normalization, evaluated on an optimizer. -/
noncomputable def sobolevConstant (s : ℝ) : ℝ :=
  (energy s (bubble s 1 0 1)).toReal /
    (eLpNorm (bubble s 1 0 1) (criticalExponent s) volume).toReal ^ 2

noncomputable def distanceSquared (s : ℝ) (f : ℝ → ℝ) : ℝ :=
  sInf {D : ℝ | ∃ a b c : ℝ, 0 < a ∧ c ≠ 0 ∧
    D = (energy s (fun x => f x - bubble s a b c x)).toReal}

def Admissible (s : ℝ) (f : ℝ → ℝ) : Prop :=
  MemLp f (criticalExponent s) volume ∧ energy s f < ⊤ ∧ 0 < distanceSquared s f

noncomputable def quotient (s : ℝ) (f : ℝ → ℝ) : ℝ :=
  ((energy s f).toReal -
    sobolevConstant s * (eLpNorm f (criticalExponent s) volume).toReal ^ 2) /
    distanceSquared s f

/-- König's Conjecture 2 in https://arxiv.org/abs/2308.16794. The best
one-dimensional Bianchi–Egnell quotient equals the local spectral gap,
and every minimizing sequence approaches the bubble family after
normalizing its homogeneous Sobolev seminorm. -/
theorem main : ∀ s : ℝ, 0 < s → s < 1 / 2 →
    let localGap := 4 * s / (3 + 2 * s)
    sInf {q : ℝ | ∃ f : ℝ → ℝ, Admissible s f ∧ q = quotient s f} = localGap ∧
    ∀ f : ℕ → ℝ → ℝ,
      (∀ n, Admissible s (f n) ∧ energy s (f n) = 1) →
      Tendsto (fun n => quotient s (f n)) atTop (𝓝 localGap) →
      Tendsto (fun n => distanceSquared s (f n)) atTop (𝓝 0) := by
  sorry

end OMA.S_arxiv_2308_16794
