import OMAStatements.S_mo_355109
import Mathlib
open Set Filter MeasureTheory OMA.S_mo_355109
noncomputable section
private def s (i : ℕ) : ℝ := 1 - 1 / ((i:ℝ)+1)
private theorem sm : StrictMono s := by
  intro i j hij
  unfold s
  have h : (i:ℝ) < j := by exact_mod_cast hij
  exact sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity) (by linarith)) _
private def band (i : ℕ) := Ioo (s i) (s (i+1))
private theorem bd {i : ℕ} {x : ℝ} (hx : x ∈ band i) : x ∈ D := by
  have h := sm.monotone (Nat.zero_le i)
  have hz : s 0 = 0 := by norm_num [s]
  have ht : s (i+1) < 1 := by unfold s; linarith [show 0 < 1 / (((i+1:ℕ):ℝ)+1) by positivity]
  exact ⟨lt_of_le_of_lt (hz ▸ h) hx.1, hx.2.trans ht⟩
private def U := ⋃ i : ℕ, band (2*i)
private theorem outside {i : ℕ} {x : ℝ} (hx : x ∈ band (2*i+1)) : x ∉ U := by
  intro H
  obtain ⟨j,hj⟩ := mem_iUnion.mp H
  by_cases h : j ≤ i
  · exact (not_lt_of_ge (sm.monotone (show 2*j+1 ≤ 2*i+1 by omega))) (hx.1.trans hj.2)
  · exact (not_lt_of_ge (sm.monotone (show 2*i+1+1 ≤ 2*j by omega))) (hj.1.trans hx.2)
theorem OMA.solution : type_of% @OMA.S_mo_355109.main := by
  have ho : IsOpen U := isOpen_iUnion fun _ => isOpen_Ioo
  obtain ⟨f,hf,hs,hr⟩ := ho.exists_contDiff_support_eq (n := ⊤)
  let E := ∫ x in D, (f x)^2 + (deriv f x)^2 + (deriv (deriv f) x)^2
  refine ⟨fun _ => f, fun _ => hs, fun _ x => (hr (mem_range_self x)).1, ⟨max 1 E, fun _ => ⟨fun x _ => ?_, le_max_right ..⟩⟩, ⟨z f, ?_, ?_, fun _ _ => tendsto_const_nhds⟩, ?_⟩
  · rw [abs_of_nonneg (hr (mem_range_self x)).1]; exact (hr (mem_range_self x)).2.trans (le_max_left ..)
  · exact Measurable.ite (measurableSet_eq_fun hs.continuous.measurable measurable_const) measurable_const measurable_const
  · intro x; simp only [z]; split <;> norm_num
  · rintro ⟨C,H⟩
    obtain ⟨v,hv,hC⟩ := H 0
    have pick (i : ℕ) : ∃ x ∈ band i, v x = z f x := by
      by_contra! hn
      have null : volume (band i) = 0 := by
        apply measure_mono_null (t := D ∩ {x | ¬ v x = z f x})
        · intro x hx; exact ⟨bd hx, hn x hx⟩
        · have hh := (ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp hv
          apply measure_mono_null _ (ae_iff.mp hh)
          intro x hx; exact fun q => hx.2 (q hx.1)
      rw [band,Real.volume_Ioo, ENNReal.ofReal_eq_zero] at null
      exact (not_le_of_gt (sub_pos.mpr (sm (Nat.lt_succ_self i)))) null
    choose p hp he using pick
    obtain ⟨k,hk⟩ := exists_nat_gt C
    have h := hC k (fun i => p (2*i)) (fun i => p (2*i+1)) (fun i _ => ⟨bd (hp _), bd (hp _), (hp _).2.trans (hp _).1⟩) (fun i _ => le_of_lt ((hp _).2.trans_le ((sm.monotone (show 2*i+1+1 ≤ 2*(i+1) by omega)).trans (hp _).1.le)))
    have val (i : ℕ) : |v (p (2*i+1)) - v (p (2*i))| = 1 := by
      have ha : p (2*i) ∈ Function.support f := hf ▸ mem_iUnion.mpr ⟨i,hp _⟩
      have hb : p (2*i+1) ∉ Function.support f := hf ▸ outside (hp _)
      simp only [Function.mem_support,not_not] at ha hb
      simp [he,z,ha,hb]
    simp only [val, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
    exact hk.not_ge h
