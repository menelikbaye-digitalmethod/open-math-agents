import OMAStatements.S_mo_357871
import Mathlib

namespace OMA.P_mo_357871

open Filter Topology

/-- The points `t n = 1 / (n + 1)`. -/
noncomputable def tt (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- The values `xs n = 0` for even `n` and `1 / n` for odd `n`. -/
noncomputable def xx (n : ℕ) : ℝ := if n % 2 = 0 then 0 else 1 / (n : ℝ)

lemma tt_inj : Function.Injective tt := by
  intro a b h
  unfold tt at h
  have ha : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  rw [div_eq_div_iff ha.ne' hb.ne'] at h
  exact_mod_cast (by linarith : (a : ℝ) = b)

lemma tt_pos (n : ℕ) : 0 < tt n := by unfold tt; positivity

lemma tt_lim : Tendsto tt atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

lemma xx_lim : Tendsto xx atTop (𝓝 0) := by
  apply squeeze_zero (fun n => ?_) (fun n => ?_) (tendsto_const_div_atTop_nhds_zero_nat 1)
  · unfold xx; split_ifs <;> positivity
  · unfold xx; split_ifs
    · positivity
    · exact le_rfl

end OMA.P_mo_357871

open OMA.P_mo_357871 Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357871.main) := by
  intro h
  obtain ⟨g, g', hc, hd, hg, h0⟩ := h ℝ tt xx 0 tt_inj tt_pos tt_lim xx_lim
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) (1 / 2)
    (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  set p : ℝ := 1 / (2 * (k : ℝ) + 2) with hp
  set q : ℝ := 1 / (2 * (k : ℝ) + 1) with hq
  have hpq : p < q := by
    rw [hp, hq]
    apply one_div_lt_one_div_of_lt <;> [positivity; linarith]
  have htq : tt (2 * k) = q := by
    rw [hq]; unfold tt; push_cast; ring_nf
  have htp : tt (2 * k + 1) = p := by
    rw [hp]; unfold tt; push_cast; ring_nf
  have hgq : g q = 0 := by
    have := hg (2 * k)
    rw [htq] at this
    rw [this]
    unfold xx
    simp
  have hgp : g p = p * (1 / (2 * (k : ℝ) + 1)) := by
    have := hg (2 * k + 1)
    rw [htp] at this
    rw [this]
    unfold xx
    rw [if_neg (by omega)]
    push_cast
    simp [smul_eq_mul]
  obtain ⟨ξ, hξ, hξ'⟩ := exists_hasDerivAt_eq_slope g g' hpq
    (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => hd s)
  have hslope : g' ξ = -1 := by
    rw [hξ', hgq, hgp, hp, hq]
    have h1 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < 2 * (k : ℝ) + 2 := by positivity
    field_simp
    ring
  have hξpos : 0 < ξ := lt_trans (by rw [hp]; positivity) hξ.1
  have hξδ : dist ξ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hξpos]
    refine lt_of_lt_of_le hξ.2 (le_trans ?_ hk.le)
    rw [hq]
    apply one_div_le_one_div_of_le (by positivity)
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have := hδ' hξδ
  rw [hslope, h0, Real.dist_eq] at this
  norm_num at this
