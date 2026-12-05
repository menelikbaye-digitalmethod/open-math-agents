import OMAStatements.S_mo_308679

open Filter Set MeasureTheory
open scoped Topology BigOperators Interval

namespace Mo308679

open OMA.S_mo_308679 intervalIntegral

noncomputable def dq (g : ℝ → ℝ) (h x : ℝ) : ℝ := (g (x + h) - g x) / h

noncomputable def averages (f g : ℝ → ℝ) (a b h : ℝ) : ℝ := ∫ x in a..b, f x * dq g h x

lemma continuous_dq {g : ℝ → ℝ} (hg : Continuous g) (h : ℝ) : Continuous (dq g h) := by
  unfold dq
  fun_prop

lemma integral_dq_eq {g : ℝ → ℝ} {a b h : ℝ}
    (hint : ∀ a b, IntervalIntegrable g volume a b)
    (hshift : IntervalIntegrable (fun x => g (x + h)) volume a b) :
    (∫ x in a..b, dq g h x) =
      ((∫ x in b..b + h, g x) - ∫ x in a..a + h, g x) / h := by
  unfold dq
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub hshift (hint _ _), integral_comp_add_right,
    integral_interval_sub_interval_comm' (hint _ _) (hint _ _) (hint _ _)]

lemma tendsto_dq_integral {g : ℝ → ℝ} (hg : Continuous g) (a b : ℝ) :
    Tendsto (fun h => ∫ x in a..b, dq g h x) (𝓝[≠] 0) (𝓝 (g b - g a)) := by
  have endpoint (c : ℝ) :
      Tendsto (fun h => (∫ x in c..c + h, g x) / h) (𝓝[≠] 0) (𝓝 (g c)) := by
    have hd := integral_hasDerivAt_right (a := c) (hg.intervalIntegrable c c)
      (hg.stronglyMeasurable.stronglyMeasurableAtFilter) (hg.continuousAt (x := c))
    simpa [smul_eq_mul, div_eq_inv_mul, add_comm] using hd.tendsto_slope_zero
  have he (h : ℝ) : (∫ x in a..b, dq g h x) =
      (∫ x in b..b+h, g x)/h - (∫ x in a..a+h, g x)/h := by
    rw [integral_dq_eq hg.intervalIntegrable
      ((hg.comp (continuous_id.add continuous_const)).intervalIntegrable a b), sub_div]
  simpa only [he] using (endpoint b).sub (endpoint a)

lemma uniform_dq {g : ℝ → ℝ} (hg : Continuous g) (hv : BoundedVariationOn g univ)
    (a b : ℝ) (hab : a ≤ b) :
    ∃ M ≥ (0 : ℝ), ∀ h, (∫ x in a..b, |dq g h x|) ≤ M := by
  let V := variationOnFromTo g univ a
  let C := (eVariationOn g univ).toReal
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have hV (x : ℝ) : ‖V x‖ ≤ C := by
    rw [Real.norm_eq_abs]
    exact variationOnFromTo.abs_le_eVariationOn hv
  have hm : Monotone V := fun _ _ h =>
    variationOnFromTo.monotoneOn hv.locallyBoundedVariationOn (mem_univ a)
      (mem_univ _) (mem_univ _) h
  refine ⟨2 * C, by positivity, fun h => ?_⟩
  have hiV : ∀ a b, IntervalIntegrable (dq V h) volume a b := fun a b =>
    (((hm.comp (monotone_id.add_const h)).intervalIntegrable).sub hm.intervalIntegrable).div_const h
  have hdom (x y : ℝ) : |g y - g x| ≤ |V y - V x| := by
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonneg (sub_nonneg.mpr (hm hxy))]
      exact variationOnFromTo.abs_sub_le_sub_of_le hv.locallyBoundedVariationOn
        (mem_univ a) (mem_univ x) (mem_univ y) hxy
    · rw [abs_sub_comm (g y), abs_sub_comm (V y), abs_of_nonneg (sub_nonneg.mpr (hm hyx))]
      exact variationOnFromTo.abs_sub_le_sub_of_le hv.locallyBoundedVariationOn
        (mem_univ a) (mem_univ y) (mem_univ x) hyx
  have hp (x : ℝ) : |dq g h x| ≤ dq V h x := by
    have hnn : 0 ≤ dq V h x := by
      unfold dq
      rcases le_total 0 h with hpos | hneg
      · exact div_nonneg (sub_nonneg.mpr (hm (by linarith))) hpos
      · exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm (by linarith))) hneg
    calc
      |dq g h x| ≤ |dq V h x| := by
        simp only [dq, abs_div]
        exact div_le_div_of_nonneg_right (hdom _ _) (abs_nonneg _)
      _ = dq V h x := abs_of_nonneg hnn
  have hle := integral_mono_on hab ((continuous_dq hg h).abs.intervalIntegrable a b)
    (hiV a b) (fun x _ => hp x)
  refine hle.trans ?_
  by_cases h0 : h = 0
  · simpa [h0, dq] using (show 0 ≤ 2 * C by positivity)
  have he := integral_dq_eq (fun a b => hm.intervalIntegrable (a := a) (b := b))
    ((hm.comp (monotone_id.add_const h)).intervalIntegrable (a := a) (b := b))
  rw [he]
  have hbd (c : ℝ) : |∫ x in c..c + h, V x| ≤ |h| * C := by
    simpa [Real.norm_eq_abs, mul_comm] using
      (norm_integral_le_of_norm_le_const (a := c) (b := c+h) (fun x _ => hV x))
  have htriangle : |(∫ x in b..b+h, V x) - ∫ x in a..a+h, V x| ≤
      |∫ x in b..b+h, V x| + |∫ x in a..a+h, V x| := by
    simpa using abs_sub_le (∫ x in b..b+h, V x) 0 (∫ x in a..a+h, V x)
  calc
    _ ≤ |((∫ x in b..b + h, V x) - ∫ x in a..a + h, V x) / h| := le_abs_self _
    _ = |(∫ x in b..b + h, V x) - ∫ x in a..a + h, V x| / |h| := abs_div _ _
    _ ≤ (|h| * C + |h| * C) / |h| :=
      div_le_div_of_nonneg_right (htriangle.trans (add_le_add (hbd b) (hbd a))) (abs_nonneg _)
    _ = 2 * C := by
      field_simp [abs_ne_zero.mpr h0]
      ring

lemma fine_partition (a b δ : ℝ) (hab : a ≤ b) (hδ : 0 < δ) :
    ∃ n : ℕ, ∃ t : ℕ → ℝ, Monotone t ∧ t 0 = a ∧ t n = b ∧
      ∀ i < n, t (i + 1) - t i < δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((b-a)/δ)
  have hn' : (0 : ℝ) < n := (div_nonneg (sub_nonneg.mpr hab) hδ.le).trans_lt hn
  let t (i : ℕ) := a + (b-a) * ((min i n : ℕ) : ℝ) / n
  refine ⟨n, t, ?_, by simp [t], ?_, ?_⟩
  · intro i j hij
    have hmin : (↑(min i n) : ℝ) ≤ ↑(min j n) := by exact_mod_cast min_le_min_right n hij
    dsimp [t]
    gcongr
  · simp only [t, min_self]
    field_simp
    ring
  · intro i hi
    have hs : i + 1 ≤ n := by omega
    simp only [t, min_eq_left (le_of_lt hi), min_eq_left hs, Nat.cast_add, Nat.cast_one]
    have hlt : (b-a) / n < δ :=
      (div_lt_iff₀ hn').mpr (by linarith [(div_lt_iff₀ hδ).mp hn])
    calc _ = (b-a) / n := by ring
         _ < δ := hlt

lemma estimates {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hv : BoundedVariationOn g univ) {a b : ℝ} (hab : a ≤ b) :
    ∀ ε > 0, ∃ δ > 0, ∀ (n : ℕ) (t c : ℕ → ℝ), Monotone t → t 0 = a → t n = b →
      (∀ i < n, t i ≤ c i ∧ c i ≤ t (i + 1)) →
      (∀ i < n, t (i + 1) - t i < δ) →
      ∀ᶠ h in 𝓝[≠] (0 : ℝ), |averages f g a b h - rsSum f g n t c| < ε := by
  intro ε hε
  obtain ⟨M, hM, hbound⟩ := uniform_dq hg hv a b hab
  let η := ε / (2 * (M + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (hf.continuousOn (s := Icc a b))) η hη
  refine ⟨δ, hδ, ?_⟩
  intro n t c ht hta htb hc hm
  let appr (h : ℝ) := ∑ i ∈ Finset.range n, f (c i) * (∫ x in t i..t (i+1), dq g h x)
  have hlim : Tendsto appr (𝓝[≠] 0) (𝓝 (rsSum f g n t c)) := by
    unfold appr rsSum
    apply tendsto_finsetSum
    intro i _
    exact tendsto_const_nhds.mul (tendsto_dq_integral hg _ _)
  have happrox (h : ℝ) : |averages f g a b h - appr h| ≤ η * M := by
    have hD := continuous_dq hg h
    have hfull : (∑ i ∈ Finset.range n, ∫ x in t i..t (i+1), f x * dq g h x) =
        averages f g a b h := by
      rw [sum_integral_adjacent_intervals (f := fun x => f x * dq g h x)
        (fun i _ => (hf.mul hD).intervalIntegrable _ _), hta, htb]
      rfl
    have hsum : (∑ i ∈ Finset.range n, ∫ x in t i..t (i+1), |dq g h x|) =
        ∫ x in a..b, |dq g h x| := by
      rw [sum_integral_adjacent_intervals (fun i _ => hD.abs.intervalIntegrable _ _), hta, htb]
    rw [← hfull]
    unfold appr
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ Finset.range n,
          |(∫ x in t i..t (i+1), f x * dq g h x) -
            f (c i) * (∫ x in t i..t (i+1), dq g h x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range n, η * (∫ x in t i..t (i+1), |dq g h x|) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        have hstep : t i ≤ t (i+1) := ht (by omega)
        have hs : Icc (t i) (t (i+1)) ⊆ Icc a b :=
          Icc_subset_Icc (hta ▸ ht (Nat.zero_le i)) (htb ▸ ht (by omega))
        have hci : c i ∈ Icc (t i) (t (i+1)) := hc i hi'
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
          (f := fun x => f x * dq g h x) (g := fun x => f (c i) * dq g h x)
          ((hf.mul hD).intervalIntegrable _ _) ((continuous_const.mul hD).intervalIntegrable _ _)]
        have hE : Continuous (fun x => (f x - f (c i)) * dq g h x) :=
          (hf.sub continuous_const).mul hD
        simp_rw [← sub_mul]
        rw [← Real.norm_eq_abs, ← intervalIntegral.integral_const_mul]
        apply (intervalIntegral.norm_integral_le_integral_norm hstep).trans
        refine integral_mono_on hstep (hE.norm.intervalIntegrable _ _)
          ((continuous_const.mul hD.abs).intervalIntegrable _ _) ?_
        intro x hx
        have hd : dist x (c i) < δ := by
          rw [Real.dist_eq, abs_lt]
          obtain ⟨hcx, hcy⟩ := hci
          obtain ⟨hx₁, hx₂⟩ := hx
          constructor <;> linarith [hm i hi']
        have hf' := hmod x (hs hx) (c i) (hs hci) hd
        rw [Real.dist_eq] at hf'
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right hf'.le (abs_nonneg _)
      _ = η * (∫ x in a..b, |dq g h x|) := by rw [← Finset.mul_sum, hsum]
      _ ≤ η * M := mul_le_mul_of_nonneg_left (hbound h) hη.le
  have heta : η * M ≤ ε / 2 := by
    dsimp [η]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (M+1))]
    nlinarith
  have hnear := (Metric.tendsto_nhds.mp hlim) (ε/2) (by positivity)
  filter_upwards [hnear] with h hh
  rw [Real.dist_eq] at hh
  calc
    _ ≤ |averages f g a b h - appr h| + |appr h - rsSum f g n t c| :=
      abs_sub_le _ _ _
    _ < ε := by linarith [happrox h, heta]

lemma global_result {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hv : BoundedVariationOn g univ) {a b : ℝ} (hab : a ≤ b) :
    ∃ L, HasRSIntegral f g a b L ∧ Tendsto (averages f g a b) (𝓝[≠] 0) (𝓝 L) := by
  let F := averages f g a b
  have hest := estimates hf hg hv hab
  have hC : Cauchy ((𝓝[≠] (0 : ℝ)).map F) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hest (ε / 2) (by positivity)
    obtain ⟨n, t, ht, ha, hb, hm⟩ := fine_partition a b δ hab hδ
    have hh := h n t t ht ha hb (fun i _ => ⟨le_rfl, ht (by omega)⟩) hm
    let S := rsSum f g n t t
    refine ⟨{y | |y-S| < ε/2}, hh, ?_⟩
    intro x hx y hy
    rw [Real.dist_eq]
    calc
      |x-y| ≤ |x-S| + |y-S| := by simpa [abs_sub_comm y S] using abs_sub_le x S y
      _ < ε := by
        change |x-S| < ε/2 at hx
        change |y-S| < ε/2 at hy
        linarith
  obtain ⟨L, hL⟩ := cauchy_map_iff_exists_tendsto.mp hC
  refine ⟨L, ?_, hL⟩
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hest (ε/2) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro n t c ht ha hb hc hm
  have hh := h n t c ht ha hb hc hm
  have hn := (Metric.tendsto_nhds.mp hL) (ε/2) (by positivity)
  obtain ⟨h, hh₁, hh₂⟩ := (hh.and hn).exists
  rw [Real.dist_eq] at hh₂
  calc
    _ ≤ |rsSum f g n t c - F h| + |F h-L| := abs_sub_le _ _ _
    _ < ε := by
      rw [abs_sub_comm (rsSum f g n t c) (F h)]
      change |F h - rsSum f g n t c| < ε/2 at hh₁
      linarith

noncomputable def extend (f : ℝ → ℝ) (a b : ℝ) (x : ℝ) : ℝ := f (max a (min b x))

lemma extend_eq {f : ℝ → ℝ} {a b x : ℝ} (hx : x ∈ Icc a b) : extend f a b x = f x := by
  simp [extend, min_eq_right hx.2, max_eq_right hx.1]

lemma extend_cont {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) : Continuous (extend f a b) := by
  unfold extend
  exact hf.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
    (fun x => ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩)

lemma extend_bv {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : BoundedVariationOn g (Icc a b)) : BoundedVariationOn (extend g a b) univ := by
  apply ne_top_of_le_ne_top hg
  exact eVariationOn.comp_le_of_monotoneOn g (fun x => max a (min b x))
    (fun _ _ _ _ h => max_le_max_left a (min_le_min_left b h))
    (fun x _ => ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩)

lemma clamp_error {A B a b : ℝ} {f g : ℝ → ℝ} (hA : A < a) (hab : a ≤ b) (hB : b < B)
    (hf : ContinuousOn f (Ioo A B)) (hg : ContinuousOn g (Ioo A B)) :
    Tendsto (fun h => averages f g a b h - averages (extend f a b) (extend g a b) a b h)
      (𝓝[≠] 0) (𝓝 0) := by
  rcases eq_or_lt_of_le hab with h | hab'
  · subst b
    simp [averages]
  have hin : Icc a b ⊆ Ioo A B := fun x hx => ⟨hA.trans_le hx.1, hx.2.trans_lt hB⟩
  have hf' := hf.mono hin
  have hg' := hg.mono hin
  let F := extend f a b
  let G := extend g a b
  have hFc : Continuous F := extend_cont hab hf'
  have hGc : Continuous G := extend_cont hab hg'
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf'
  let M := max C 0
  have hM : 0 ≤ M := le_max_right _ _
  have hF (x : ℝ) (hx : x ∈ Icc a b) : ‖f x‖ ≤ M := (hC x hx).trans (le_max_left _ _)
  let η := ε / (4 * (M + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨δa, ha, hag⟩ := Metric.continuousAt_iff.mp
    (hg.continuousAt (Ioo_mem_nhds hA (hab.trans_lt hB))) η hη
  obtain ⟨δb, hb, hbg⟩ := Metric.continuousAt_iff.mp
    (hg.continuousAt (Ioo_mem_nhds (hA.trans_le hab) hB)) η hη
  let δ := min δa (min δb (min (a-A) (min (B-b) ((b-a)/2))))
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min ha (lt_min hb (lt_min (sub_pos.mpr hA) (lt_min (sub_pos.mpr hB)
      (div_pos (sub_pos.mpr hab') (by norm_num)))))
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ),
    self_mem_nhdsWithin (s := ({0}ᶜ : Set ℝ))] with h hh hn
  have hh' : |h| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hh
  have hn' : h ≠ 0 := by simpa using hn
  have hsmall : |h| < δa ∧ |h| < δb ∧ |h| < a - A ∧ |h| < B - b ∧ |h| < (b-a)/2 := by
    simpa [δ, lt_min_iff] using hh'
  obtain ⟨hha, hhb, hhA, hhB, hhab⟩ := hsmall
  have hmap (x : ℝ) (hx : x ∈ Icc a b) : x+h ∈ Ioo A B := by
    have hv' := abs_lt.mp hhA
    have hv'' := abs_lt.mp hhB
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hgShift : ContinuousOn (fun x => g (x+h)) (Icc a b) :=
    hg.comp (continuous_id.add continuous_const).continuousOn hmap
  let err : ℝ → ℝ := fun x => f x * ((g (x+h) - G (x+h)) / h)
  have hErr : ContinuousOn err (Icc a b) :=
    hf'.mul ((hgShift.sub (hGc.comp (continuous_id.add continuous_const)).continuousOn).div_const h)
  have hEq : averages f g a b h - averages F G a b h = ∫ x in a..b, err x := by
    unfold averages
    have hInt : ContinuousOn (fun x => f x * dq g h x) (Icc a b) :=
      hf'.mul ((hgShift.sub hg').div_const h)
    rw [← intervalIntegral.integral_sub (f := fun x => f x * dq g h x)
      (g := fun x => F x * dq G h x) (hInt.intervalIntegrable_of_Icc hab)
      ((hFc.mul (continuous_dq hGc h)).intervalIntegrable _ _)]
    apply integral_congr
    rw [uIcc_of_le hab]
    intro x hx
    have hfEq : F x = f x := extend_eq hx
    have hgEq : G x = g x := extend_eq hx
    change f x * dq g h x - F x * dq G h x = err x
    rw [hfEq]
    unfold dq err
    rw [hgEq]
    ring
  have hErrB (x : ℝ) (hx : x ∈ Icc a b) : ‖err x‖ ≤ M * η / |h| := by
    have hG : |g (x+h)-G (x+h)| ≤ η := by
      by_cases hxA : x+h < a
      · have he : G (x+h) = g a := by
          unfold G extend
          rw [min_eq_right (by linarith), max_eq_left hxA.le]
        rw [he]
        apply le_of_lt
        apply hag
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxA)]
        linarith [neg_le_abs h, hx.1]
      · by_cases hxB : b < x+h
        · have he : G (x+h) = g b := by
            unfold G extend
            rw [min_eq_left hxB.le, max_eq_right hab]
          rw [he]
          apply le_of_lt
          apply hbg
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxB)]
          linarith [le_abs_self h, hx.2]
        · have he : G (x+h) = g (x+h) := extend_eq ⟨le_of_not_gt hxA, le_of_not_gt hxB⟩
          simp [he, hη.le]
    change ‖f x * ((g (x+h) - G (x+h)) / h)‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs (_ / _), abs_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul (hF x hx) hG (abs_nonneg _) hM) (abs_nonneg _)
  let u := a + |h|
  let v := b - |h|
  have hau : a ≤ u := le_add_of_nonneg_right (abs_nonneg h)
  have huv : u ≤ v := by dsimp [u, v]; linarith
  have hvb : v ≤ b := by dsimp [v]; linarith [abs_nonneg h]
  have hmid : (∫ x in u..v, err x) = 0 := by
    rw [← intervalIntegral.integral_zero]
    apply integral_congr
    rw [uIcc_of_le huv]
    intro x hx
    have he : G (x+h) = g (x+h) := extend_eq ⟨
      by linarith [hx.1, neg_le_abs h, show u = a + |h| from rfl],
      by linarith [hx.2, le_abs_self h, show v = b - |h| from rfl]⟩
    simp [err, he]
  have hsplit : (∫ x in a..b, err x) =
      (∫ x in a..u, err x) + (∫ x in v..b, err x) := by
    have hi (x y : ℝ) (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
        IntervalIntegrable err volume x y :=
      (hErr.mono (Icc_subset_Icc hx hy)).intervalIntegrable_of_Icc hxy
    rw [← integral_add_adjacent_intervals (hi a v le_rfl (hau.trans huv) hvb)
      (hi v b (hau.trans huv) hvb le_rfl),
      ← integral_add_adjacent_intervals (hi a u le_rfl hau (huv.trans hvb))
        (hi u v hau huv hvb), hmid, add_zero]
  have hends (x y : ℝ) (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) (hlen : y-x = |h|) :
      ‖∫ z in x..y, err z‖ ≤ M * η := by
    have hbnd := norm_integral_le_of_norm_le_const (a := x) (b := y) (f := err)
      (fun z hz => hErrB z (Icc_subset_Icc hx hy (Ioc_subset_Icc_self ((uIoc_of_le hxy) ▸ hz))))
    rwa [hlen, abs_abs, div_mul_cancel₀ _ (abs_ne_zero.mpr hn')] at hbnd
  have hleft := hends a u le_rfl hau (huv.trans hvb) (by dsimp [u]; ring)
  have hright := hends v b (hau.trans huv) hvb le_rfl (by dsimp [v]; ring)
  change dist (averages f g a b h - averages F G a b h) 0 < ε
  rw [dist_zero_right, hEq, hsplit]
  refine (norm_add_le _ _).trans_lt ?_
  have hsmall' : M * η + M * η < ε := by
    have hK : (0 : ℝ) < 4 * (M+1) := by positivity
    have hLt : (M*ε + M*ε)/(4*(M+1)) < ε := (div_lt_iff₀ hK).mpr (by nlinarith)
    simpa only [η, add_div, mul_div_assoc] using hLt
  linarith

end Mo308679

open OMA.S_mo_308679 Mo308679

theorem OMA.solution : type_of% @OMA.S_mo_308679.main := by
  intro A B a b f g ha hab hb hf hg hv
  have hin : Icc a b ⊆ Ioo A B := fun x hx => ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
  obtain ⟨L, hL, hfLim⟩ := global_result (extend_cont hab (hf.mono hin)) (extend_cont hab (hg.mono hin))
    (extend_bv hab hv) hab
  refine ⟨L, ?_, ?_⟩
  · intro ε hε
    obtain ⟨δ, hδ, hδL⟩ := hL ε hε
    refine ⟨δ, hδ, ?_⟩
    intro n t c ht hta htb hc hm
    specialize hδL n t c ht hta htb hc hm
    have htmem (j : ℕ) (hj : j ≤ n) : t j ∈ Icc a b := by
      exact ⟨hta ▸ ht (Nat.zero_le _), htb ▸ ht hj⟩
    have he : rsSum (extend f a b) (extend g a b) n t c = rsSum f g n t c := by
      unfold rsSum
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hj1 := htmem (j+1) (by omega)
      have hj0 := htmem j hj'.le
      have hcj : c j ∈ Icc a b := ⟨hj0.1.trans (hc j hj').1, (hc j hj').2.trans hj1.2⟩
      rw [extend_eq hcj, extend_eq hj1, extend_eq hj0]
    rwa [he] at hδL
  · change Tendsto (averages f g a b) (𝓝[≠] 0) (𝓝 L)
    simpa only [sub_add_cancel, zero_add] using (clamp_error ha hab hb hf hg).add hfLim
