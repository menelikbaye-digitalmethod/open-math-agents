import Mathlib

/-!
# MathOverflow 408526: (Sharp) bounds on E(XYZ) given all the bivariate marginals

Source: https://mathoverflow.net/questions/408526
-- Credit: @max-otc

Claim refuted in the answers (user44143's answer, whose update says the bounds are not sharp):
for `X` real-valued, `Y` taking two values `a ≥ b` and `Z` taking two values `c ≥ d`, with
consistent inputs, the maximum of `E[XYZ]` over all joint laws with the given pairwise
marginals equals the minimum of the eight displayed upper bounds.

Inputs: `p_ac, p_ad, p_bc, p_bd` are the probabilities of `(Y,Z)`. `Q_a, Q_b` are the quantile
functions of `X | Y = a` and `X | Y = b`. `Q_c, Q_d` are the quantile functions of `X | Z = c`
and `X | Z = d`. Here `p_a = p_ac + p_ad`, `p_c = p_ac + p_bc`, etc., and
`W_a = p_a ∫_0^1 Q_a`, etc.

Conventions: a joint law is a probability measure on `ℝ × Bool × Bool`, with the coordinates
`(X, [Y = a], [Z = c])`. The quantile functions are monotone on `ℝ` and integrable on `[0,1]`.
The law with quantile function `Q` is the pushforward of Lebesgue measure on `[0,1]` by `Q`.
The upper limit of the integral in the `Q_d` term of the third group of bounds is read as
`p_ad / p_d` (the source writes `p_ad / p_a`, which looks like a typo).
-/

namespace OMA.S_mo_408526

open MeasureTheory

/-- The law with quantile function `Q`: pushforward of Lebesgue measure on `[0,1]`. -/
noncomputable def qlaw (Q : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).map Q

/-- `μ` is a joint law of `(X, [Y=a], [Z=c])` with the given pairwise marginals. -/
def IsJoint (pac pad pbc pbd : ℝ) (Qa Qb Qc Qd : ℝ → ℝ)
    (μ : Measure (ℝ × Bool × Bool)) : Prop :=
  IsProbabilityMeasure μ ∧
  μ {ω | ω.2 = (true, true)} = ENNReal.ofReal pac ∧
  μ {ω | ω.2 = (true, false)} = ENNReal.ofReal pad ∧
  μ {ω | ω.2 = (false, true)} = ENNReal.ofReal pbc ∧
  μ {ω | ω.2 = (false, false)} = ENNReal.ofReal pbd ∧
  (μ.restrict {ω | ω.2.1 = true}).map Prod.fst = ENNReal.ofReal (pac + pad) • qlaw Qa ∧
  (μ.restrict {ω | ω.2.1 = false}).map Prod.fst = ENNReal.ofReal (pbc + pbd) • qlaw Qb ∧
  (μ.restrict {ω | ω.2.2 = true}).map Prod.fst = ENNReal.ofReal (pac + pbc) • qlaw Qc ∧
  (μ.restrict {ω | ω.2.2 = false}).map Prod.fst = ENNReal.ofReal (pad + pbd) • qlaw Qd

/-- `E[XYZ]` under `μ`, with `Y = a` or `b` and `Z = c` or `d`. -/
noncomputable def expXYZ (a b c d : ℝ) (μ : Measure (ℝ × Bool × Bool)) : ℝ :=
  ∫ ω, ω.1 * (if ω.2.1 then a else b) * (if ω.2.2 then c else d) ∂μ

/-- The minimum of the eight upper bounds from the answer. -/
noncomputable def bound (a b c d pac pad pbc pbd : ℝ) (Qa Qb Qc Qd : ℝ → ℝ) : ℝ :=
  let pa := pac + pad
  let pb := pbc + pbd
  let pc := pac + pbc
  let pd := pad + pbd
  let Wa := pa * ∫ q in (0 : ℝ)..1, Qa q
  let Wb := pb * ∫ q in (0 : ℝ)..1, Qb q
  let Wc := pc * ∫ q in (0 : ℝ)..1, Qc q
  let Wd := pd * ∫ q in (0 : ℝ)..1, Qd q
  let A := a * d * Wa + b * c * Wc + b * d / 2 * (Wb + Wd - Wa - Wc)
  let B := a * c * Wa + b * d * Wd + b * c / 2 * (Wb + Wc - Wa - Wd)
  let C := a * c * Wc + b * d * Wb + a * d / 2 * (Wa + Wd - Wb - Wc)
  let D := a * d * Wd + b * c * Wb + a * c / 2 * (Wa + Wc - Wb - Wd)
  min (min (min (A + (a - b) * (c - d) * (pa * ∫ q in (0 : ℝ)..(pac / pa), Qa (1 - q)))
              (A + (a - b) * (c - d) * (pc * ∫ q in (0 : ℝ)..(pac / pc), Qc (1 - q))))
          (min (B + (a - b) * (d - c) * (pa * ∫ q in (0 : ℝ)..(pad / pa), Qa q))
              (B + (a - b) * (d - c) * (pd * ∫ q in (0 : ℝ)..(pad / pd), Qd q))))
      (min (min (C + (b - a) * (c - d) * (pb * ∫ q in (0 : ℝ)..(pbc / pb), Qb q))
              (C + (b - a) * (c - d) * (pc * ∫ q in (0 : ℝ)..(pbc / pc), Qc q)))
          (min (D + (b - a) * (d - c) * (pb * ∫ q in (0 : ℝ)..(pbd / pb), Qb (1 - q)))
              (D + (b - a) * (d - c) * (pd * ∫ q in (0 : ℝ)..(pbd / pd), Qd (1 - q)))))

/-- The claimed sharpness: for consistent inputs, the maximum of `E[XYZ]` over joint laws with
the given pairwise marginals exists and equals the minimum of the eight bounds. -/
theorem main :
    ∀ (a b c d pac pad pbc pbd : ℝ) (Qa Qb Qc Qd : ℝ → ℝ),
      b ≤ a → d ≤ c →
      0 ≤ pac → 0 ≤ pad → 0 ≤ pbc → 0 ≤ pbd →
      pac + pad + pbc + pbd = 1 →
      Monotone Qa → Monotone Qb → Monotone Qc → Monotone Qd →
      IntervalIntegrable Qa volume 0 1 → IntervalIntegrable Qb volume 0 1 →
      IntervalIntegrable Qc volume 0 1 → IntervalIntegrable Qd volume 0 1 →
      (∃ μ, IsJoint pac pad pbc pbd Qa Qb Qc Qd μ) →
      IsGreatest
        {t : ℝ | ∃ μ, IsJoint pac pad pbc pbd Qa Qb Qc Qd μ ∧ t = expXYZ a b c d μ}
        (bound a b c d pac pad pbc pbd Qa Qb Qc Qd) := by
  sorry

end OMA.S_mo_408526
