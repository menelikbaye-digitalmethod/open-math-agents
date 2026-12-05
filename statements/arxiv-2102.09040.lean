import Mathlib

/-!
# The winding angle of a continuous closed arc is a multiple of two pi

Sergey Nadtochiy, Mykhaylo Shkolnikov, and Xiling Zhang, *Scaling limits of external
multi-particle DLA on the plane and the supercooled Stefan problem*, the winding-number
quantization stated immediately after Lemma 4.4.
https://arxiv.org/abs/2102.09040

Reparametrize the closed arc to the unit interval and lift its direction around the
avoided point to a continuous real angle. The lift's total change equals the sum of
angular increments in Definition 4.3, since between consecutive stopping times the
direction avoids the ray opposite to the starting direction. The units are radians.
-/

namespace OMA.S_arxiv_2102_09040

open unitInterval

noncomputable def direction (γ : C(I, ℂ)) (z : ℂ) (hz : ∀ t, γ t ≠ z) : C(I, Real.Angle) := by
  refine ⟨fun t => ((γ t - z).arg : Real.Angle), continuous_iff_continuousAt.mpr fun t => ?_⟩
  have hcurve : ContinuousAt (fun s : I => γ s - z) t :=
    γ.continuous.continuousAt.sub continuousAt_const
  exact (Complex.continuousAt_arg_coe_angle (sub_ne_zero.mpr (hz t))).comp'
    (f := fun s : I => γ s - z) (x := t) hcurve

noncomputable def liftedAngle (γ : C(I, ℂ)) (z : ℂ) (hz : ∀ t, γ t ≠ z) : C(I, ℝ) :=
  (AddCircle.isCoveringMap_coe (2 * Real.pi : ℝ)).liftPath
    (direction γ z hz) (γ 0 - z).arg rfl

noncomputable def windingAngle (γ : C(I, ℂ)) (z : ℂ) (hz : ∀ t, γ t ≠ z) : ℝ :=
  liftedAngle γ z hz 1 - liftedAngle γ z hz 0

theorem main : ∀ (γ : C(I, ℂ)) (z : ℂ) (hz : ∀ t, γ t ≠ z), γ 0 = γ 1 →
    ∃ k : ℤ, windingAngle γ z hz = 2 * Real.pi * k := by
  sorry

end OMA.S_arxiv_2102_09040
