import Mathlib

/-!
# Continuity of the minimum Sobolev energy when an interval is split at a moving point

Source: https://mathoverflow.net/questions/254585
Credit: @harryxo

For a smooth real function on [0, 1], minimize the sum of the squared weak
derivative and the squared difference from the given function over the
Sobolev space on (0, 1) with one point removed. The first question asks
whether the infimum varies continuously with the removed point.

Formalization notes:
* `H1Data` consists of a square-integrable function and its square-integrable
  weak derivative. The defining identity tests against smooth functions
  with compact support in the open interval.
* The two open intervals on each side of the removed point have independent
  Sobolev data. Affine rescaling puts both pairs of data on the unit interval
  with Lebesgue measure. Endpoints have measure zero.
* On a piece of length ℓ, the change of variables multiplies the squared
  fitting norm by ℓ and the squared derivative norm by 1/ℓ. The two
  separate infima add, and the square of the infimum of nonnegative
  residual norms is the infimum of their squares.
* The smooth datum agrees on the closed interval with a real function
  that is smooth there. Continuity in `main` is on the subtype (0, 1).
  A disproof would give such a datum for which the minimum energy is
  discontinuous at an interior split.
-/

open Set MeasureTheory
open scoped unitInterval

namespace OMA.S_mo_254585

noncomputable section

abbrev L2 := Lp ℝ 2 (volume : Measure I)

abbrev Split := ↥(Ioo (0 : ℝ) 1)

def H1Data :=
  {v : L2 × L2 // ∀ φ : ℝ → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ →
    tsupport φ ⊆ Ioo 0 1 →
      (∫ t : I, v.1 t * deriv φ t) = -(∫ t : I, v.2 t * φ t)}

def unitPoint (x : Split) : I := ⟨x, x.2.1.le, x.2.2.le⟩

noncomputable def leftDatum (f : C(I, ℝ)) (x : Split) : L2 :=
  ContinuousMap.toLp 2 volume ℝ
    (f.comp ⟨Set.Icc.convexComb 0 (unitPoint x), Set.Icc.continuous_convexComb _ _⟩)

noncomputable def rightDatum (f : C(I, ℝ)) (x : Split) : L2 :=
  ContinuousMap.toLp 2 volume ℝ
    (f.comp ⟨Set.Icc.convexComb (unitPoint x) 1, Set.Icc.continuous_convexComb _ _⟩)

noncomputable def residual (length : ℝ) (f : L2) (v : H1Data) : ℝ :=
  Real.sqrt ((Real.sqrt length * ‖v.1.1 - f‖) ^ 2 +
    ((Real.sqrt length)⁻¹ * ‖v.1.2‖) ^ 2)

noncomputable def side (length : ℝ) (f : L2) : ℝ :=
  sInf (range (residual length f))

noncomputable def minimumEnergy (f : C(I, ℝ)) (x : Split) : ℝ :=
  side x (leftDatum f x) ^ 2 + side (1 - x) (rightDatum f x) ^ 2

theorem main : ∀ f : C(I, ℝ),
    (∃ g : ℝ → ℝ, ContDiffOn ℝ ⊤ g (Icc 0 1) ∧ ∀ t : I, g t = f t) →
    Continuous (minimumEnergy f) := by
  sorry

end

end OMA.S_mo_254585
