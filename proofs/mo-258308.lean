import OMAStatements.S_mo_258308

-- Credit: @artnoage

open OMA.S_mo_258308 Set Filter
open scoped Topology

private noncomputable def fn (x : ℝ) : ℝ := by classical exact if Irrational x then 1 else 0

private lemma cov_le (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) : (coverNum (graphOn fn) ε : ℝ) ≤ 6 / ε := by
  classical
  let n := ⌈1 / ε⌉₊
  let cell (jb : ℕ × Bool) : Set (ℝ × ℝ) :=
    Icc (jb.1 * ε) ((jb.1 + 1) * ε) ×ˢ {if jb.2 then (1 : ℝ) else 0}
  let T := ((Finset.range (n + 1)).product Finset.univ).image cell
  have hc : coverNum (graphOn fn) ε ≤ T.card := Nat.sInf_le ⟨T, rfl, fun U hU => by
    obtain ⟨jb, -, rfl⟩ := Finset.mem_image.mp hU
    refine Metric.ediam_le_of_forall_dist_le fun u hu v hv => ?_
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, show u.2 = _ from hu.2, show v.2 = _ from hv.2, dist_self]
    exact ⟨abs_le.mpr ⟨by linarith [hu.1.1, hv.1.2], by linarith [hu.1.2, hv.1.1]⟩, hε.le⟩,
    fun _ ⟨x, hx, heq⟩ => by
      subst heq
      let j := ⌊x / ε⌋₊
      have hfl := Nat.floor_le (div_nonneg hx.1 hε.le)
      have hj : j ≤ n := by exact_mod_cast hfl.trans ((div_le_div_of_nonneg_right hx.2 hε.le).trans (Nat.le_ceil _))
      have hm (b : Bool) : cell (j, b) ∈ T := Finset.mem_image.mpr
        ⟨(j, b), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), Finset.mem_univ _⟩, rfl⟩
      have hI : x ∈ Icc ((j : ℝ) * ε) ((j + 1) * ε) :=
        ⟨(le_div_iff₀ hε).mp hfl, ((div_lt_iff₀ hε).mp (Nat.lt_floor_add_one _)).le⟩
      by_cases hi : Irrational x
      · exact mem_iUnion₂.mpr ⟨_, hm true, hI, by simp [fn, hi]⟩
      · exact mem_iUnion₂.mpr ⟨_, hm false, hI, by simp [fn, hi]⟩⟩
  have hcard : (coverNum (graphOn fn) ε : ℝ) ≤ ((n : ℝ) + 1) * 2 := by
    exact_mod_cast hc.trans (Finset.card_image_le.trans (by simp))
  have hn : (n : ℝ) < 1 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have he : 1 ≤ 1 / ε := (le_div_iff₀ hε).mpr (by linarith)
  rw [show (6 : ℝ) / ε = 6 * (1 / ε) by ring]; linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258308.main) := by
  classical
  intro h
  refine not_lt_of_ge ?_ (h fn fun x hx hc => ?_)
  · let l := nhdsWithin (0 : ℝ) (Ioi 0)
    let J (ε : ℝ) := 1 + Real.log 6 / (-Real.log ε)
    have hJE : Tendsto (fun ε => (J ε : EReal)) l (𝓝 (1 : EReal)) :=
      continuous_coe_real_ereal.continuousAt.tendsto.comp <| by
        simpa [J, div_eq_mul_inv] using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).inv_tendsto_atTop.const_mul (Real.log 6))
    change Filter.liminf _ l ≤ 1
    rw [← hJE.liminf_eq]
    refine Filter.liminf_le_liminf ?_ (isBoundedUnder_of ⟨⊥, fun _ => bot_le⟩)
      (isCoboundedUnder_ge_of_eventually_le l (Eventually.of_forall fun _ => le_top))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)] with ε he he1
    refine EReal.coe_le_coe_iff.mpr ((div_le_iff₀ (neg_pos.mpr (Real.log_neg he he1))).mpr ?_)
    have hn : Real.log (coverNum (graphOn fn) ε) ≤ Real.log (6 / ε) := by
      rcases eq_or_ne (coverNum (graphOn fn) ε) 0 with hz | hz
      · rw [hz, Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg ((le_div_iff₀ he).mpr (by linarith [mem_Iio.mp he1]))
      · exact Real.log_le_log (by positivity) (cov_le ε he he1)
    rw [Real.log_div (by norm_num) he.ne'] at hn
    dsimp [J]; rw [add_mul, one_mul, div_mul_cancel₀ _ (neg_pos.mpr (Real.log_neg he he1)).ne']; linarith
  · obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.mp hc (1 / 2) (by norm_num)
    let a := max 0 (x - δ / 2); let b := min 1 (x + δ / 2)
    have hab : a < b := by apply max_lt <;> apply lt_min <;> linarith [hx.1, hx.2]
    have nr {y : ℝ} (ha : a < y) (hb : y < b) : y ∈ Icc (0 : ℝ) 1 ∧ dist y x < δ :=
      ⟨⟨(le_max_left _ _).trans ha.le, hb.le.trans (min_le_left _ _)⟩,
       Real.dist_eq y x ▸ abs_lt.mpr ⟨by linarith [le_max_right 0 (x - δ / 2)], by linarith [min_le_right 1 (x + δ / 2)]⟩⟩
    by_cases hi : Irrational x
    · obtain ⟨y, hya, hyb⟩ := exists_rat_btwn hab
      have hc' := hd (nr hya hyb).1 (nr hya hyb).2
      have hr : ¬ Irrational (y : ℝ) := fun h => h.ne_rat y rfl
      norm_num [fn, hi, hr, Real.dist_eq] at hc'
    · obtain ⟨y, hyi, hya, hyb⟩ := exists_irrational_btwn hab
      have hc' := hd (nr hya hyb).1 (nr hya hyb).2
      norm_num [fn, hi, hyi, Real.dist_eq] at hc'
