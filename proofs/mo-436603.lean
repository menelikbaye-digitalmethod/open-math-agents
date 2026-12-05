import OMAStatements.S_mo_436603
import Mathlib

open MeasureTheory Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_436603.main := by
  intro n V E D θ x s bound w Z p hs hm hi hp hDm hb hbi hD hx
  have hbound : ∀ᵐ y ∂volume, ∀ t ∈ s, ‖-(w t y • D t y)‖ ≤ bound y := by
    simpa only [norm_neg] using hb
  have hz : HasFDerivAt Z (∫ y, -(w θ y • D θ y) ∂volume) θ := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (F := w)
      (F' := fun t y => -(w t y • D t y)) hs hm hi hDm.neg hbound hbi
    filter_upwards [hD] with y hy t ht
    convert (hy t ht).neg.exp using 1 <;> try simp [w, smul_neg]
    all_goals rfl
  have heq : (Z θ)⁻¹ • (∫ y, -(w θ y • D θ y) ∂volume) =
      -(∫ y, p θ y • D θ y ∂volume) := by
    rw [integral_neg, smul_neg, ← integral_smul]
    congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      change (Z θ)⁻¹ • (w θ y • D θ y) = (w θ y / Z θ) • D θ y
      rw [smul_smul, div_eq_mul_inv, mul_comm]
  have hlog := hz.log hp.ne'
  rw [heq] at hlog
  refine ⟨hlog, ?_⟩
  have hh := hx.neg.sub hlog
  rw [sub_neg_eq_add] at hh
  apply hh.congr_of_eventuallyEq
  have hne : ∀ᶠ t in 𝓝 θ, Z t ≠ 0 := hz.continuousAt.eventually_ne hp.ne'
  filter_upwards [hne] with t ht
  simp [p, w, Real.log_div (Real.exp_ne_zero _) ht]
