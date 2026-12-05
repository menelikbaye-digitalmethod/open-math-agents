import OMAStatements.S_mo_302614
import Mathlib
open OMA.S_mo_302614 Filter Set Topology
private noncomputable def t (n : ℕ) : D := ⟨((1 / ((n:ℝ)+1+1) : ℝ) : ℂ), by
  rw [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),div_lt_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
private theorem ht : Tendsto t atTop (𝓝 o) := by
  apply tendsto_subtype_rng.mpr
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  simpa [t,o,Function.comp_def,Nat.cast_add,add_assoc] using (Complex.continuous_ofReal.tendsto 0).comp h
theorem OMA.solution : type_of% @OMA.S_mo_302614.main := by
  classical
  rintro g hg f hc hf ⟨e⟩ hs ⟨U,hU,h0,hT⟩
  let k := e.symm 1
  have hk : k ≠ 0 := by simp [k]
  let v := fun n => f (t n) k.val
  have hv : Tendsto v atTop (𝓝 0) := by simpa [v,Function.comp_def,AddMonoidHom.mem_ker.mp k.property] using ((hc k.val).tendsto o).comp ht
  have hn (n) : 0 < ‖v n‖ := by
    apply norm_pos_iff.mpr
    intro h
    have ne : t n ≠ o := by intro eq; have hh := congrArg Subtype.val eq; change ((1 / ((n:ℝ)+1+1) : ℝ) : ℂ) = 0 at hh; exact (by exact_mod_cast (ne_of_gt (show (0:ℝ) < 1 / ((n:ℝ)+1+1) by positivity)) : ((1 / ((n:ℝ)+1+1) : ℝ) : ℂ) ≠ 0) hh
    apply hk; apply Subtype.ext; apply (hf (t n) ne).1
    simpa [v] using h
  let q := Quotient.mk (rel f)
  have cq : Continuous q := continuous_quot_mk
  have nh := (hU.preimage (cq.comp (continuous_const.prodMk continuous_id))).mem_nhds (x := (0 : E g)) h0
  obtain ⟨b,hb,sub⟩ := Metric.mem_nhds_iff.mp nh
  obtain ⟨r,hr,hr'⟩ : ∃ r ∈ Ioo 0 b, r ∉ range (fun h => ‖f o h‖) := by
    by_contra! hh
    exact hb.not_ge (Cardinal.Real.Ioo_countable_iff.mp ((countable_range (fun h => ‖f o h‖)).mono hh))
  let m := fun n => ⌊r / ‖v n‖⌋
  let w := fun n => m n • v n
  have bounds (n) : ‖w n‖ ≤ r ∧ r - ‖v n‖ ≤ ‖w n‖ := by
    have ha := Int.floor_le (r / ‖v n‖)
    have hc' := Int.lt_floor_add_one (r / ‖v n‖)
    have hp : 0 ≤ m n := Int.floor_nonneg.mpr (div_nonneg hr.1.le (hn n).le)
    have normw : ‖w n‖ = (m n : ℝ) * ‖v n‖ := by
      change ‖m n • v n‖ = _
      rw [← Int.cast_smul_eq_zsmul ℝ, norm_smul,Real.norm_eq_abs,abs_of_nonneg (Int.cast_nonneg hp)]
    rw [normw]; constructor
    · exact (le_div_iff₀ (hn n)).mp ha
    · have hh := (div_lt_iff₀ (hn n)).mp hc'; dsimp [m]; nlinarith
  obtain ⟨a,ha,s,hm,hw⟩ := (isCompact_closedBall (0:E g) r).tendsto_subseq (x := w) (fun n => by simpa [Metric.mem_closedBall] using (bounds n).1)
  have lim : Tendsto (fun n => ‖w n‖) atTop (𝓝 r) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ tendsto_const_nhds (fun n => (bounds n).2) (fun n => (bounds n).1)
    simpa using (tendsto_const_nhds (x := r)).sub hv.norm
  have ar : ‖a‖ = r := tendsto_nhds_unique hw.norm (lim.comp hm.tendsto_atTop)
  have haU : q (o,a) ∈ U := sub (by simpa [Metric.mem_ball,ar] using hr.2)
  have l1 := cq.continuousAt.tendsto.comp ((ht.comp hm.tendsto_atTop).prodMk_nhds hw)
  have l0 := cq.continuousAt.tendsto.comp ((ht.comp hm.tendsto_atTop).prodMk_nhds (tendsto_const_nhds (x := (0:E g))))
  have eq (n) : q (t (s n),0) = q (t (s n), w (s n)) := Quotient.sound ⟨trivial,rfl,m (s n) • k.val,by simp only [w,v,AddMonoidHom.map_zsmul,zero_add]⟩
  let z := fun n => q (t (s n),0)
  have l : Tendsto z atTop (𝓝 (q (o,a))) := l1.congr (fun n => (eq n).symm)
  let u : ℕ → U := fun n => if h : z n ∈ U then ⟨z n,h⟩ else ⟨q (o,0),h0⟩
  have he : z =ᶠ[atTop] fun n => (u n).val := by filter_upwards [l.eventually_mem (hU.mem_nhds haU)] with n hn; simp [u,hn]
  have hu : Tendsto u atTop (𝓝 (⟨q (o,a),haU⟩ : U)) := tendsto_subtype_rng.mpr (l.congr' he)
  have hu' : Tendsto u atTop (𝓝 (⟨q (o,0),h0⟩ : U)) := tendsto_subtype_rng.mpr (l0.congr' he)
  obtain ⟨_,_,h,p⟩ := Quotient.exact (congrArg Subtype.val (tendsto_nhds_unique hu' hu))
  have p' : a = f o h := by simpa using p
  exact hr' ⟨h, by simpa only [p'] using ar⟩
