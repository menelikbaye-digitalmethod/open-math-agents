import OMAStatements.S_mo_413191


namespace OMA.P_mo_413191B

open Finset

private lemma mz_cont_term (x μ l : ℝ) (hx : 0 < x) :
    ContinuousOn (fun t : ℝ => t ^ μ * t ^ (-1 - l)) (Set.uIcc x 1) := by
  have hne : ∀ t ∈ Set.uIcc x 1, t ≠ 0 := by
    intro t ht
    rcases Set.mem_uIcc.mp ht with h | h
    · exact (lt_of_lt_of_le hx h.1).ne'
    · exact (lt_of_lt_of_le one_pos h.1).ne'
  exact (continuousOn_id.rpow_const (fun t ht => Or.inl (hne t ht))).mul
    (continuousOn_id.rpow_const (fun t ht => Or.inl (hne t ht)))

private lemma mz_zero_notin (x : ℝ) (hx : 0 < x) : (0:ℝ) ∉ Set.uIcc x 1 := by
  intro h
  rcases Set.mem_uIcc.mp h with h | h
  · linarith [h.1]
  · linarith [h.1]

private lemma mz_single_int (x μ l : ℝ) (hx : 0 < x) (hne : μ ≠ l) :
    x ^ l * ∫ t in x..1, t ^ μ * t ^ (-1 - l) = (x ^ l - x ^ μ) / (μ - l) := by
  have hcongr : Set.EqOn (fun t : ℝ => t ^ μ * t ^ (-1 - l)) (fun t => t ^ (μ - l - 1))
      (Set.uIcc x 1) := by
    intro t ht
    have ht0 : 0 < t := by
      rcases Set.mem_uIcc.mp ht with h | h
      · linarith [h.1]
      · linarith [h.1]
    simp only
    rw [← Real.rpow_add ht0]
    congr 1
    ring
  have hr : μ - l - 1 ≠ -1 := by
    intro h
    apply hne
    linarith
  rw [intervalIntegral.integral_congr hcongr, integral_rpow (Or.inr ⟨hr, mz_zero_notin x hx⟩)]
  have e : μ - l - 1 + 1 = μ - l := by ring
  have hxμ : x ^ l * x ^ (μ - l) = x ^ μ := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  rw [e, Real.one_rpow, ← mul_div_assoc, mul_sub, mul_one, hxμ]

private lemma mz_bound_int (x l B : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) (f : ℝ → ℝ)
    (hf : ∀ t ∈ Set.Icc x 1, |f t| ≤ B) (hl : 0 < l) :
    |∫ t in x..1, f t * t ^ (-1 - l)| ≤ B * ((x ^ (-l) - 1) / l) := by
  have hB : IntervalIntegrable (fun t : ℝ => B * t ^ (-1 - l)) MeasureTheory.volume x 1 := by
    apply IntervalIntegrable.const_mul
    exact intervalIntegral.intervalIntegrable_rpow (Or.inr (mz_zero_notin x hx))
  have hpt : ∀ t ∈ Set.Ioc x 1, ‖f t * t ^ (-1 - l)‖ ≤ B * t ^ (-1 - l) := by
    intro t ht
    have ht0 : 0 < t := lt_trans hx ht.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
    exact mul_le_mul_of_nonneg_right (hf t ⟨ht.1.le, ht.2⟩) (Real.rpow_pos_of_pos ht0 _).le
  have h1 := intervalIntegral.norm_integral_le_of_norm_le (f := fun t => f t * t ^ (-1 - l)) hx1
    (MeasureTheory.ae_of_all _ hpt) hB
  rw [Real.norm_eq_abs] at h1
  refine h1.trans (le_of_eq ?_)
  have hr : (-1 - l) ≠ -1 := by
    intro h
    linarith
  rw [intervalIntegral.integral_const_mul,
    integral_rpow (Or.inr ⟨hr, mz_zero_notin x hx⟩)]
  have e : -1 - l + 1 = -l := by ring
  rw [e, Real.one_rpow, div_neg, ← neg_div, neg_sub]

private lemma mz_main_ind (p : ℕ → ℝ) (hinj : Function.Injective p) (m : ℝ) (hm : 0 < m)
    (S : Finset ℕ) (hS : ∀ j ∈ S, m < p j) :
    ∃ a : ℕ → ℝ, ∀ x ∈ Set.Icc (0:ℝ) 1,
      |x ^ m - ∑ j ∈ S, a j * x ^ (p j)| ≤ ∏ j ∈ S, (1 - m / p j) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, fun x hx => ?_⟩
    simp only [Finset.sum_empty, Finset.prod_empty, sub_zero]
    rw [abs_of_nonneg (Real.rpow_nonneg hx.1 _)]
    exact Real.rpow_le_one hx.1 hx.2 hm.le
  | insert i S hi ih =>
    have hSi : ∀ j ∈ S, m < p j := fun j hj => hS j (Finset.mem_insert_of_mem hj)
    obtain ⟨a, ha⟩ := ih hSi
    have hml : m < p i := hS i (Finset.mem_insert_self i S)
    have hl : 0 < p i := hm.trans hml
    have hne : ∀ j ∈ S, p j ≠ p i := by
      intro j hj h
      apply hi
      rw [← hinj h]
      exact hj
    have hpos' : ∀ j ∈ insert i S, 0 < p j := fun j hj => hm.trans (hS j hj)
    have hB0 : 0 ≤ ∏ j ∈ S, (1 - m / p j) := by
      apply Finset.prod_nonneg
      intro j hj
      rw [sub_nonneg, div_le_one (hm.trans (hSi j hj))]
      exact (hSi j hj).le
    have hfac : 0 ≤ 1 - m / p i := by
      rw [sub_nonneg, div_le_one hl]
      exact hml.le
    obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, ∀ j, c j = a j * (p i - m) / (p j - p i) :=
      ⟨_, fun j => rfl⟩
    refine ⟨fun j => if j = i then 1 + ∑ j ∈ S, c j else - c j, fun x hx => ?_⟩
    rw [Finset.prod_insert hi]
    rcases eq_or_lt_of_le hx.1 with hx0 | hx0
    · subst hx0
      rw [Real.zero_rpow hm.ne', Finset.sum_eq_zero (fun j hj => by
        rw [Real.zero_rpow (hpos' j hj).ne', mul_zero])]
      simp only [sub_zero, abs_zero]
      exact mul_nonneg hfac hB0
    · -- the integral representation
      have hint : x ^ p i * ∫ t in x..1, (t ^ m - ∑ j ∈ S, a j * t ^ (p j)) * t ^ (-1 - p i)
          = (x ^ p i - x ^ m) / (m - p i)
            - ∑ j ∈ S, a j * ((x ^ p i - x ^ (p j)) / (p j - p i)) := by
        have hfun : (fun t : ℝ => (t ^ m - ∑ j ∈ S, a j * t ^ (p j)) * t ^ (-1 - p i)) =
            fun t => t ^ m * t ^ (-1 - p i) - ∑ j ∈ S, a j * (t ^ (p j) * t ^ (-1 - p i)) := by
          funext t
          rw [sub_mul, Finset.sum_mul]
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          ring
        rw [hfun, intervalIntegral.integral_sub, intervalIntegral.integral_finsetSum]
        · rw [mul_sub, Finset.mul_sum, mz_single_int x m (p i) hx0 hml.ne]
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          rw [intervalIntegral.integral_const_mul, mul_left_comm,
            mz_single_int x (p j) (p i) hx0 (hne j hj)]
        · intro j _
          exact ((mz_cont_term x (p j) (p i) hx0).intervalIntegrable).const_mul _
        · exact (mz_cont_term x m (p i) hx0).intervalIntegrable
        · apply ContinuousOn.intervalIntegrable
          apply continuousOn_finsetSum
          intro j _
          exact continuousOn_const.mul (mz_cont_term x (p j) (p i) hx0)
      have hid : x ^ m - ∑ j ∈ insert i S, (if j = i then 1 + ∑ j ∈ S, c j else - c j) * x ^ (p j)
          = (p i - m) * (x ^ p i * ∫ t in x..1,
              (t ^ m - ∑ j ∈ S, a j * t ^ (p j)) * t ^ (-1 - p i)) := by
        have hS' : ∑ j ∈ S, (if j = i then 1 + ∑ j ∈ S, c j else - c j) * x ^ (p j)
            = ∑ j ∈ S, - c j * x ^ (p j) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [if_neg (fun h : j = i => hi (h ▸ hj))]
        rw [hint, Finset.sum_insert hi, if_pos rfl, hS']
        have hmi : m - p i ≠ 0 := sub_ne_zero.2 hml.ne
        have h1 : (p i - m) * ((x ^ p i - x ^ m) / (m - p i)) = x ^ m - x ^ p i := by
          field_simp
          ring
        have h2 : ∀ j ∈ S, (p i - m) * (a j * ((x ^ p i - x ^ (p j)) / (p j - p i)))
            = c j * x ^ p i - c j * x ^ (p j) := by
          intro j _
          rw [hc j]
          ring
        rw [mul_sub, h1, Finset.mul_sum, Finset.sum_congr rfl h2, Finset.sum_sub_distrib,
          add_mul, one_mul, Finset.sum_mul]
        simp only [neg_mul, Finset.sum_neg_distrib]
        ring
      simp only at hid ⊢
      rw [hid, abs_mul, abs_mul, abs_of_pos (sub_pos.2 hml),
        abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
      have hb := mz_bound_int x (p i) _ hx0 hx.2 _
        (fun t ht => ha t ⟨hx0.le.trans ht.1, ht.2⟩) hl
      have hxle : 0 ≤ x ^ p i := (Real.rpow_pos_of_pos hx0 _).le
      calc (p i - m) * (x ^ p i * |∫ t in x..1,
              (t ^ m - ∑ j ∈ S, a j * t ^ (p j)) * t ^ (-1 - p i)|)
          ≤ (p i - m) * (x ^ p i * ((∏ j ∈ S, (1 - m / p j)) * ((x ^ (-p i) - 1) / p i))) := by
            apply mul_le_mul_of_nonneg_left _ (sub_pos.2 hml).le
            exact mul_le_mul_of_nonneg_left hb hxle
        _ = (1 - m / p i) * (∏ j ∈ S, (1 - m / p j)) * (1 - x ^ p i) := by
            have hy : x ^ p i ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
            rw [Real.rpow_neg hx0.le]
            field_simp
        _ ≤ (1 - m / p i) * ∏ j ∈ S, (1 - m / p j) := by
            apply mul_le_of_le_one_right (mul_nonneg hfac hB0)
            linarith

private lemma mz_choose_S (p : ℕ → ℝ) (hpos : ∀ n, 0 < p n)
    (hdiv : ¬ Summable fun n => (p n)⁻¹)
    (hfin : ∀ M : ℝ, {n | p n ≤ M}.Finite) (m : ℝ) (hm : 0 < m) (ε : ℝ) (hε : 0 < ε) :
    ∃ S : Finset ℕ, (∀ j ∈ S, m < p j) ∧ ∏ j ∈ S, (1 - m / p j) < ε := by
  have htend := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun n => (inv_pos.2 (hpos n)).le)).1 hdiv
  obtain ⟨N, hN⟩ := (htend.eventually (Filter.eventually_gt_atTop
    (∑ j ∈ (hfin m).toFinset, (p j)⁻¹ + (-Real.log ε) / m))).exists
  refine ⟨(Finset.range N).filter (fun j => m < p j),
    fun j hj => (Finset.mem_filter.1 hj).2, ?_⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun j => m < p j)
    (fun j => (p j)⁻¹)
  have hsub : ∑ j ∈ (Finset.range N).filter (fun j => ¬ m < p j), (p j)⁻¹ ≤
      ∑ j ∈ (hfin m).toFinset, (p j)⁻¹ := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      simp only [Finset.mem_filter, not_lt] at hj
      rw [Set.Finite.mem_toFinset]
      exact hj.2
    · intro j _ _
      exact (inv_pos.2 (hpos j)).le
  have hsum : -Real.log ε / m < ∑ j ∈ (Finset.range N).filter (fun j => m < p j), (p j)⁻¹ := by
    linarith
  have hle : ∏ j ∈ (Finset.range N).filter (fun j => m < p j), (1 - m / p j) ≤
      ∏ j ∈ (Finset.range N).filter (fun j => m < p j), Real.exp (-(m * (p j)⁻¹)) := by
    apply Finset.prod_le_prod
    · intro j hj
      have := (Finset.mem_filter.1 hj).2
      rw [sub_nonneg, div_le_one (hpos j)]
      exact this.le
    · intro j _
      have := Real.add_one_le_exp (-(m * (p j)⁻¹))
      rw [div_eq_mul_inv]
      linarith
  rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum] at hle
  refine lt_of_le_of_lt hle ?_
  rw [← Real.exp_log hε]
  apply Real.exp_lt_exp.2
  have := (div_lt_iff₀ hm).1 hsum
  linarith

theorem caseB (p : ℕ → ℝ) (hinj : Function.Injective p) (hpos : ∀ n, 0 < p n)
    (hdiv : ¬ Summable fun n => (p n)⁻¹) (hfin : ∀ M : ℝ, {n | p n ≤ M}.Finite) (k : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (s : Finset ℕ) (c : ℕ → ℝ), ∀ x ∈ Set.Icc (0:ℝ) 1,
      |x ^ (k + 1) - ∑ n ∈ s, c n * x ^ (p n)| < ε := by
  have hm : (0:ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨S, hS, hprod⟩ := mz_choose_S p hpos hdiv hfin _ hm ε hε
  obtain ⟨a, ha⟩ := mz_main_ind p hinj _ hm S hS
  refine ⟨S, a, fun x hx => ?_⟩
  have h := ha x hx
  rw [Real.rpow_natCast] at h
  exact lt_of_le_of_lt h hprod

end OMA.P_mo_413191B

open Set Filter
open scoped Topology

namespace OMA.P_mo_413191

/-- `y ↦ y ^ l` on `[a, b]` as a continuous map (for `0 < a`). -/
noncomputable def E (a b : ℝ) (ha : 0 < a) (l : ℝ) : C(Icc a b, ℝ) :=
  ⟨fun y => (y : ℝ) ^ l,
    continuous_subtype_val.rpow_const fun y => Or.inl (ha.trans_le y.2.1).ne'⟩

lemma E_apply (a b : ℝ) (ha : 0 < a) (l : ℝ) (y : Icc a b) : E a b ha l y = (y : ℝ) ^ l := rfl

/-- `y ↦ log y` on `[a, b]`. -/
noncomputable def Lg (a b : ℝ) (ha : 0 < a) : C(Icc a b, ℝ) :=
  ⟨fun y => Real.log y, continuous_subtype_val.log fun y => (ha.trans_le y.2.1).ne'⟩

lemma E_eq_exp (a b : ℝ) (ha : 0 < a) (l : ℝ) :
    E a b ha l = NormedSpace.exp (l • Lg a b ha) := by
  ext y
  have h := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ ℝ y)
    (continuous_eval_const y) (l • Lg a b ha)
  rw [E_apply, Real.rpow_def_of_pos (ha.trans_le y.2.1)]
  change _ = ContinuousMap.evalAlgHom ℝ ℝ y _
  rw [h, ← Real.exp_eq_exp_ℝ]
  simp [Lg, mul_comm]

lemma analytic_phi (a b : ℝ) (ha : 0 < a) (ℓ : StrongDual ℝ C(Icc a b, ℝ)) :
    AnalyticOnNhd ℝ (fun l : ℝ => ℓ (E a b ha l)) univ := by
  intro l _
  simp only [E_eq_exp]
  have h1 : AnalyticAt ℝ (fun l : ℝ => l • Lg a b ha) l :=
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (Lg a b ha)).analyticAt l
  have h2 : AnalyticAt ℝ (NormedSpace.exp : C(Icc a b, ℝ) → C(Icc a b, ℝ)) (l • Lg a b ha) :=
    NormedSpace.analyticAt_exp_of_mem_ball (𝕂 := ℝ) _
      (by rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)
  have h3 : AnalyticAt ℝ (fun l : ℝ => NormedSpace.exp (l • Lg a b ha)) l :=
    AnalyticAt.comp (g := NormedSpace.exp) (f := fun l : ℝ => l • Lg a b ha) h2 h1
  exact AnalyticAt.comp (g := ℓ) (f := fun l : ℝ => NormedSpace.exp (l • Lg a b ha))
    (ℓ.analyticAt _) h3

lemma mem_closure_of_approx {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (v : ℕ → C(X, ℝ)) (u : C(X, ℝ))
    (h : ∀ ε > 0, ∃ (s : Finset ℕ) (c : ℕ → ℝ), ∀ x, |u x - ∑ n ∈ s, c n * v n x| < ε) :
    u ∈ (Submodule.span ℝ (range v)).topologicalClosure := by
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨s, c, hc⟩ := h (ε / 2) (by linarith)
  refine ⟨∑ n ∈ s, c n • v n,
    Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩), ?_⟩
  refine lt_of_le_of_lt ((ContinuousMap.dist_le (C := ε / 2) (by linarith)).mpr fun x => ?_)
    (by linarith)
  rw [Real.dist_eq]
  simpa [ContinuousMap.coe_sum, Finset.sum_apply] using (hc x).le

lemma approx_of_mem_closure {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (v : ℕ → C(X, ℝ)) (u : C(X, ℝ))
    (hu : u ∈ (Submodule.span ℝ (range v)).topologicalClosure) (ε : ℝ) (hε : 0 < ε) :
    ∃ (s : Finset ℕ) (c : ℕ → ℝ), ∀ x, |u x - ∑ n ∈ s, c n * v n x| < ε := by
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hu
  obtain ⟨w, hw, hd⟩ := hu ε hε
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hw
  refine ⟨c.support, c, fun x => ?_⟩
  have := (ContinuousMap.dist_lt_iff hε).mp hd x
  rw [Real.dist_eq] at this
  simpa [Finsupp.sum, ContinuousMap.coe_sum, Finset.sum_apply] using this

/-- Case of an infinite bounded set of exponents: Hahn–Banach and the identity theorem. -/
theorem caseA (p : ℕ → ℝ) (hinj : Function.Injective p) (hpos : ∀ n, 0 < p n) (M : ℝ)
    (hinf : {n | p n ≤ M}.Infinite) (a b : ℝ) (ha : 0 < a) (l : ℝ) :
    E a b ha l ∈ (Submodule.span ℝ (range fun n => E a b ha (p n))).topologicalClosure := by
  set S := Submodule.span ℝ (range fun n => E a b ha (p n)) with hS
  set W := S.topologicalClosure with hW
  by_contra hnot
  obtain ⟨ℓ, u, hℓ, hu⟩ :=
    geometric_hahn_banach_closed_point (Submodule.convex W) S.isClosed_topologicalClosure hnot
  have hu0 : 0 < u := by simpa using hℓ 0 W.zero_mem
  have hvan : ∀ w ∈ W, ℓ w = 0 := by
    intro w hw
    by_contra hne
    have := hℓ (((|u| + 1) / ℓ w) • w) (W.smul_mem _ hw)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at this
    linarith [le_abs_self u]
  have hzero : ∀ n, ℓ (E a b ha (p n)) = 0 := fun n =>
    hvan _ (S.le_topologicalClosure (Submodule.subset_span ⟨n, rfl⟩))
  obtain ⟨z0, -, hz0⟩ := (hinf.image hinj.injOn).exists_accPt_of_subset_isCompact
    (isCompact_Icc (a := 0) (b := M)) (by
      rintro _ ⟨n, hn, rfl⟩
      exact ⟨(hpos n).le, hn⟩)
  have hfreq : ∃ᶠ z in 𝓝[≠] z0, (fun l : ℝ => ℓ (E a b ha l)) z = 0 := by
    refine (accPt_iff_frequently_nhdsNE.mp hz0).mono ?_
    rintro _ ⟨n, -, rfl⟩
    exact hzero n
  have := (analytic_phi a b ha ℓ).eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (mem_univ z0) hfreq (mem_univ l)
  simp only [Pi.zero_apply] at this
  linarith

end OMA.P_mo_413191

namespace OMA.P_mo_413191

lemma caseB_W (p : ℕ → ℝ) (hinj : Function.Injective p) (hpos : ∀ n, 0 < p n)
    (hdiv : ¬ Summable fun n => (p n)⁻¹) (hfin : ∀ M : ℝ, {n | p n ≤ M}.Finite)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (k : ℕ) :
    E a b ha ((k + 1 : ℕ) : ℝ) ∈
      (Submodule.span ℝ (range fun n => E a b ha (p n))).topologicalClosure := by
  apply mem_closure_of_approx
  intro ε hε
  have hb : 0 < b := ha.trans_le hab
  obtain ⟨s, c, hc⟩ := OMA.P_mo_413191B.caseB p hinj hpos hdiv hfin k (ε / b ^ (k + 1))
    (by positivity)
  refine ⟨s, fun n => c n * b ^ (k + 1) / b ^ (p n), fun y => ?_⟩
  have hy : 0 < (y : ℝ) := ha.trans_le y.2.1
  have hy1 : (y : ℝ) / b ≤ 1 := (div_le_one hb).mpr y.2.2
  have h1 := hc ((y : ℝ) / b) ⟨by positivity, hy1⟩
  have key : (y : ℝ) ^ ((k + 1 : ℕ) : ℝ) -
      ∑ n ∈ s, c n * b ^ (k + 1) / b ^ (p n) * (y : ℝ) ^ (p n) =
      b ^ (k + 1) * (((y : ℝ) / b) ^ (k + 1) - ∑ n ∈ s, c n * ((y : ℝ) / b) ^ (p n)) := by
    rw [Real.rpow_natCast, mul_sub, Finset.mul_sum, div_pow,
      mul_div_cancel₀ _ (pow_ne_zero _ hb.ne')]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Real.div_rpow hy.le hb.le]
    have : b ^ (p n) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
    field_simp
  simp only [E_apply]
  rw [key, abs_mul, abs_of_pos (by positivity)]
  calc b ^ (k + 1) * |((y : ℝ) / b) ^ (k + 1) - ∑ n ∈ s, c n * ((y : ℝ) / b) ^ (p n)|
      < b ^ (k + 1) * (ε / b ^ (k + 1)) := mul_lt_mul_of_pos_left h1 (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

lemma one_mem {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (W : Submodule ℝ C(Icc a b, ℝ))
    (hWc : IsClosed (W : Set C(Icc a b, ℝ)))
    (h : ∀ k : ℕ, E a b ha ((k + 1 : ℕ) : ℝ) ∈ W) : E a b ha ((0 : ℕ) : ℝ) ∈ W := by
  have hb : 0 < b := ha.trans_le hab
  rw [← SetLike.mem_coe, ← hWc.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn a b (fun y => y⁻¹)
    (continuousOn_inv₀.mono fun y hy => (ha.trans_le hy.1).ne') (ε / (2 * b)) (by positivity)
  refine ⟨∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j • E a b ha ((j + 1 : ℕ) : ℝ),
    W.sum_mem fun j _ => W.smul_mem _ (h j), ?_⟩
  refine lt_of_le_of_lt ((ContinuousMap.dist_le (by positivity)).mpr fun y => ?_)
    (half_lt_self hε)
  have hy := hP y y.2
  have hy0 : 0 < (y : ℝ) := ha.trans_le y.2.1
  rw [Real.dist_eq]
  have e : (∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j • E a b ha ((j + 1 : ℕ) : ℝ)) y =
      (y : ℝ) * P.eval (y : ℝ) := by
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply,
      E_apply, Real.rpow_natCast, smul_eq_mul, Polynomial.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e, E_apply, Nat.cast_zero, Real.rpow_zero]
  have e2 : 1 - (y : ℝ) * P.eval (y : ℝ) = -(y : ℝ) * (P.eval (y : ℝ) - (y : ℝ)⁻¹) := by
    field_simp
    ring
  rw [e2, abs_mul, abs_neg, abs_of_pos hy0]
  calc (y : ℝ) * |P.eval (y : ℝ) - (y : ℝ)⁻¹| ≤ b * (ε / (2 * b)) :=
        mul_le_mul y.2.2 hy.le (abs_nonneg _) hb.le
    _ = ε / 2 := by field_simp

end OMA.P_mo_413191

open OMA.P_mo_413191 in
theorem OMA.solution : type_of% @OMA.S_mo_413191.main := by
  intro p hinj hpos hdiv f hf hfpos hmono g hg ε hε
  have : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨x0, hx0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hf
  obtain ⟨x1, hx1, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hf
  have ha : 0 < f x0 := hfpos x0 hx0
  have hab : f x0 ≤ f x1 := hmin hx1
  have hmem : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (f x0) (f x1) := fun x hx => ⟨hmin hx, hmax hx⟩
  have hW : ∀ i : ℕ, E (f x0) (f x1) ha (i : ℝ) ∈
      (Submodule.span ℝ (range fun n => E (f x0) (f x1) ha (p n))).topologicalClosure := by
    by_cases hc : ∃ M : ℝ, {n | p n ≤ M}.Infinite
    · obtain ⟨M, hM⟩ := hc
      exact fun i => caseA p hinj hpos M hM _ _ ha i
    · have hfin : ∀ M : ℝ, {n | p n ≤ M}.Finite := fun M => Set.not_infinite.mp fun h => hc ⟨M, h⟩
      have hsucc := fun k => caseB_W p hinj hpos hdiv hfin _ _ ha hab k
      intro i
      cases i with
      | zero => exact one_mem ha hab _ (Submodule.isClosed_topologicalClosure _) hsucc
      | succ k => exact hsucc k
  let F : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun x => f x, continuousOn_iff_continuous_domRestrict.mp hf⟩
  let Fp : ℕ → C(Icc (0 : ℝ) 1, ℝ) := fun n =>
    ⟨fun x => f x ^ p n, (continuousOn_iff_continuous_domRestrict.mp hf).rpow_const fun x => Or.inr (hpos n).le⟩
  have hFx : ∀ x, F x = f x := fun _ => rfl
  have hFp : ∀ n x, Fp n x = f x ^ p n := fun _ _ => rfl
  have hV : ∀ i : ℕ, F ^ i ∈ (Submodule.span ℝ (range Fp)).topologicalClosure := by
    intro i
    apply mem_closure_of_approx
    intro δ hδ
    obtain ⟨s, c, hc⟩ := approx_of_mem_closure _ _ (hW i) δ hδ
    refine ⟨s, c, fun x => ?_⟩
    have := hc ⟨f x, hmem x x.2⟩
    simp only [E_apply, Real.rpow_natCast] at this
    simpa only [ContinuousMap.pow_apply, hFx, hFp] using this
  have hsep : (Algebra.adjoin ℝ {F}).SeparatesPoints := by
    intro x y hxy
    refine ⟨F, ⟨F, Algebra.subset_adjoin rfl, rfl⟩, ?_⟩
    have hinjf : InjOn f (Icc (0 : ℝ) 1) := hmono.elim (·.injOn) (·.injOn)
    exact fun h => hxy (Subtype.ext (hinjf x.2 y.2 h))
  have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ hsep
  have hAV : ((Algebra.adjoin ℝ {F}) : Set C(Icc (0 : ℝ) 1, ℝ)) ⊆
      (Submodule.span ℝ (range Fp)).topologicalClosure := by
    intro h hh
    rw [SetLike.mem_coe, Algebra.adjoin_singleton_eq_range_aeval] at hh
    obtain ⟨P, rfl⟩ := hh
    change Polynomial.aeval F P ∈ _
    rw [Polynomial.aeval_eq_sum_range]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hV j)
  let G : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun x => g x, continuousOn_iff_continuous_domRestrict.mp hg⟩
  have hG : G ∈ (Submodule.span ℝ (range Fp)).topologicalClosure := by
    have : G ∈ (Algebra.adjoin ℝ {F}).topologicalClosure := htop ▸ Algebra.mem_top
    rw [← SetLike.mem_coe, Subalgebra.topologicalClosure_coe] at this
    exact closure_minimal hAV (Submodule.isClosed_topologicalClosure _) this
  obtain ⟨s, c, hc⟩ := approx_of_mem_closure _ _ hG ε hε
  have hGx : ∀ x, G x = g x := fun _ => rfl
  exact ⟨s, c, fun x hx => by simpa only [hGx, hFp] using hc ⟨x, hx⟩⟩
