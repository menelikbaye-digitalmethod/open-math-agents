import OMAStatements.S_mo_117837

open Filter Topology

namespace Mo117837

private abbrev l1 := lp (fun _ : ℕ => ℝ) 1

private lemma l1_summable (c : l1) : Summable (fun n => |c n|) := by
  have h := Memℓp.summable (by norm_num : 0 < (1 : ENNReal).toReal) (lp.memℓp c)
  simpa [Real.norm_eq_abs] using h

private lemma l1_norm_eq_tsum (c : l1) : ‖c‖ = ∑' n, |c n| := by
  have h := lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ENNReal).toReal) c
  simpa [Real.norm_eq_abs] using h

private lemma continuous_eval_at (t : unitInterval) :
    Continuous (fun f : C(unitInterval, ℝ) => f t) :=
  Metric.continuous_iff.mpr fun f ε hε =>
    ⟨ε, hε, fun g hfg =>
      lt_of_le_of_lt (by simpa [dist_eq_norm] using ContinuousMap.norm_coe_le_norm (g - f) t) hfg⟩

private lemma tsum_eq_sum_range_add_tsum_tail {f : ℕ → ℝ} (hf : Summable f) (N : ℕ) :
    ∑' n, f n = (∑ n ∈ Finset.range N, f n) + ∑' n, if n < N then 0 else f n := by
  let g₁ : ℕ → ℝ := fun n => if n < N then f n else 0
  let g₂ : ℕ → ℝ := fun n => if n < N then 0 else f n
  have hg₁_supp : ∀ n ∉ Finset.range N, g₁ n = 0 := by
    intro n hn
    have hnot : ¬ n < N := Finset.mem_range.not.mp hn
    simp [g₁, hnot]
  have hg₁ : Summable g₁ := summable_of_ne_finset_zero hg₁_supp
  have hg₂_eq : g₂ = fun n => f n - g₁ n := by
    ext n
    by_cases h : n < N <;> simp [g₁, g₂, h]
  have hg₂ : Summable g₂ := by
    rw [hg₂_eq]
    exact hf.sub hg₁
  have hsum : (fun n => f n) = fun n => g₁ n + g₂ n := by
    ext n
    by_cases h : n < N <;> simp [g₁, g₂, h]
  have h1 : ∑' n, g₁ n = ∑ n ∈ Finset.range N, f n := by
    rw [tsum_eq_sum hg₁_supp]
    apply Finset.sum_congr rfl
    intro n hn
    simp [g₁, Finset.mem_range.mp hn]
  conv_lhs => rw [hsum]
  rw [hg₁.tsum_add hg₂, h1]

private lemma tendsto_tsum_tail_zero {f : ℕ → ℝ} (hf : Summable f) :
    Tendsto (fun N => ∑' n, if n < N then 0 else f n) atTop (𝓝 0) := by
  have hsub : (fun N => ∑' n, if n < N then 0 else f n) =
      fun N => (∑' n, f n) - ∑ n ∈ Finset.range N, f n := by
    ext N
    linarith [tsum_eq_sum_range_add_tsum_tail hf N]
  rw [hsub]
  have h := tendsto_const_nhds (x := ∑' n, f n) |>.sub hf.hasSum.tendsto_sum_nat
  simpa using h

private lemma l1_single_apply (n m : ℕ) (a : ℝ) :
    (lp.single (E := fun _ : ℕ => ℝ) (1 : ENNReal) n a) m = if m = n then a else 0 := by
  rw [lp.coeFn_single]
  by_cases h : m = n
  · subst h
    simp
  · simp [h]

private lemma l1_sum_single_apply (a : ℕ → ℝ) (N m : ℕ) :
    (∑ n ∈ Finset.range N, (a n) • lp.single (E := fun _ : ℕ => ℝ) (1 : ENNReal) n (1 : ℝ)) m =
      if m < N then a m else 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, lp.coeFn_add, Pi.add_apply, ih, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, l1_single_apply]
    by_cases hm : m < N
    · have hne : m ≠ N := ne_of_lt hm
      have hlt : m < N + 1 := Nat.lt_succ_of_lt hm
      simp [hm, hne, hlt]
    · by_cases heq : m = N
      · subst heq
        simp
      · have hnot : ¬ m < N + 1 := by omega
        simp [hm, heq, hnot]

private lemma eval_T_sum_single {A : Submodule ℝ C(unitInterval, ℝ)}
    (T : l1 ≃ₗᵢ[ℝ] A) (a : ℕ → ℝ) (N : ℕ) (t : unitInterval) :
    (T (∑ n ∈ Finset.range N,
      (a n) • lp.single (E := fun _ : ℕ => ℝ) (1 : ENNReal) n (1 : ℝ))).val t =
      ∑ n ∈ Finset.range N,
        a n * (T (lp.single (E := fun _ : ℕ => ℝ) (1 : ENNReal) n (1 : ℝ))).val t := by
  induction N with
  | zero => simp [T.map_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, map_add, map_smul,
      AddSubmonoid.coe_add, SetLike.val_smul, ContinuousMap.coe_add, ContinuousMap.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih]

private lemma l1_tendsto_partial_sum (c : l1) :
    Tendsto (fun N => ∑ n ∈ Finset.range N,
        (c n) • lp.single (E := fun _ : ℕ => ℝ) (1 : ENNReal) n (1 : ℝ))
      atTop (𝓝 c) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm : ∀ N,
      ‖(∑ n ∈ Finset.range N,
          (c n) • lp.single (E := fun _ : ℕ => ℝ) (1 : ENNReal) n (1 : ℝ)) - c‖ =
        ∑' n, if n < N then 0 else |c n| := by
    intro N
    rw [norm_sub_rev, l1_norm_eq_tsum]
    congr 1
    ext m
    rw [lp.coeFn_sub, Pi.sub_apply, l1_sum_single_apply]
    by_cases h : m < N <;> simp [h]
  simp_rw [hnorm]
  exact tendsto_tsum_tail_zero (l1_summable c)

private lemma l1_eval_eq_tsum {A : Submodule ℝ C(unitInterval, ℝ)}
    (T : l1 ≃ₗᵢ[ℝ] A) (c : l1) (t : unitInterval) :
    (T c).val t =
      ∑' n, c n * (T (lp.single (E := fun _ : ℕ => ℝ) (1 : ENNReal) n (1 : ℝ))).val t := by
  let e : ℕ → C(unitInterval, ℝ) :=
    fun n => (T (lp.single (E := fun _ : ℕ => ℝ) (1 : ENNReal) n (1 : ℝ))).val
  have he_le : ∀ n, |e n t| ≤ 1 := by
    intro n
    have h1 : ‖e n t‖ ≤ ‖e n‖ := ContinuousMap.norm_coe_le_norm (e n) t
    have h2 : ‖e n‖ = 1 := by
      change ‖(T (lp.single (E := fun _ : ℕ => ℝ) (1 : ENNReal) n (1 : ℝ))).val‖ = 1
      have h3 : ‖(T (lp.single (E := fun _ : ℕ => ℝ) (1 : ENNReal) n (1 : ℝ))).val‖ =
          ‖T (lp.single (E := fun _ : ℕ => ℝ) (1 : ENNReal) n (1 : ℝ))‖ := rfl
      rw [h3, T.norm_map, lp.norm_single (by norm_num)]
      norm_num
    simpa [Real.norm_eq_abs, h2] using h1
  have hsumm : Summable (fun n => c n * e n t) := by
    refine Summable.of_norm_bounded (l1_summable c) ?_
    intro n
    rw [Real.norm_eq_abs, abs_mul]
    calc |c n| * |e n t| ≤ |c n| * 1 :=
          mul_le_mul_of_nonneg_left (he_le n) (abs_nonneg _)
      _ = |c n| := mul_one _
  have hcont : Continuous (fun x : l1 => (T x).val t) :=
    (continuous_eval_at t).comp (continuous_subtype_val.comp T.continuous)
  have hlim1 : Tendsto (fun N => (T (∑ n ∈ Finset.range N,
      (c n) • lp.single (E := fun _ : ℕ => ℝ) (1 : ENNReal) n (1 : ℝ))).val t)
      atTop (𝓝 ((T c).val t)) :=
    (hcont.tendsto c).comp (l1_tendsto_partial_sum c)
  have hlim2 : (fun N => (T (∑ n ∈ Finset.range N,
      (c n) • lp.single (E := fun _ : ℕ => ℝ) (1 : ENNReal) n (1 : ℝ))).val t) =
      fun N => ∑ n ∈ Finset.range N, c n * e n t := by
    ext N
    exact eval_T_sum_single T (fun n => c n) N t
  rw [hlim2] at hlim1
  exact tendsto_nhds_unique hlim1 hsumm.hasSum.tendsto_sum_nat

private lemma abs_sum_eq_card_imp_const {N : ℕ} {a : ℕ → ℝ}
    (ha : ∀ n < N, |a n| ≤ 1)
    (hsum : |∑ n ∈ Finset.range N, a n| = (N : ℝ)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ n < N, a n = σ := by
  rcases abs_eq (Nat.cast_nonneg (α := ℝ) N) |>.mp hsum with hpos | hneg
  · refine ⟨1, Or.inl rfl, fun n hn => ?_⟩
    have hzero : ∑ k ∈ Finset.range N, (1 - a k) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, hpos,
        sub_self]
    have hnn : ∀ k ∈ Finset.range N, 0 ≤ 1 - a k := by
      intro k hk
      have := (abs_le.mp (ha k (Finset.mem_range.mp hk))).2
      linarith
    have h := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero n (Finset.mem_range.mpr hn)
    linarith
  · refine ⟨-1, Or.inr rfl, fun n hn => ?_⟩
    have hzero : ∑ k ∈ Finset.range N, (1 + a k) = 0 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, hneg,
        add_neg_cancel]
    have hnn : ∀ k ∈ Finset.range N, 0 ≤ 1 + a k := by
      intro k hk
      have := (abs_le.mp (ha k (Finset.mem_range.mp hk))).1
      linarith
    have h := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero n (Finset.mem_range.mpr hn)
    linarith

private lemma exists_sign_realizing_point {A : Submodule ℝ C(unitInterval, ℝ)}
    (T : l1 ≃ₗᵢ[ℝ] A) (ε : ℕ → ℝ) (hε : ∀ n, ε n = 1 ∨ ε n = -1) :
    ∃ (t : unitInterval) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
      ∀ c : l1, (T c).val t = σ * ∑' n, c n * ε n := by
  let e : ℕ → C(unitInterval, ℝ) :=
    fun n => (T (lp.single (E := fun _ : ℕ => ℝ) (1 : ENNReal) n (1 : ℝ))).val
  have hε_abs : ∀ n, |ε n| = 1 := fun n => by rcases hε n with h | h <;> simp [h]
  have hε_sq : ∀ n, ε n * ε n = 1 := fun n => by rcases hε n with h | h <;> simp [h]
  have he_le : ∀ n (t : unitInterval), |e n t| ≤ 1 := by
    intro n t
    have h1 : ‖e n t‖ ≤ ‖e n‖ := ContinuousMap.norm_coe_le_norm (e n) t
    have h2 : ‖e n‖ = 1 := by
      change ‖(T (lp.single (E := fun _ : ℕ => ℝ) (1 : ENNReal) n (1 : ℝ))).val‖ = 1
      have h3 : ‖(T (lp.single (E := fun _ : ℕ => ℝ) (1 : ENNReal) n (1 : ℝ))).val‖ =
          ‖T (lp.single (E := fun _ : ℕ => ℝ) (1 : ENNReal) n (1 : ℝ))‖ := rfl
      rw [h3, T.norm_map, lp.norm_single (by norm_num)]
      norm_num
    simpa [Real.norm_eq_abs, h2] using h1
  have hstep : ∀ N : ℕ, ∃ (tN : unitInterval) (σN : ℝ),
      (σN = 1 ∨ σN = -1) ∧ ∀ n < N, e n tN = σN * ε n := by
    intro N
    let xN : l1 :=
      ∑ n ∈ Finset.range N, (ε n) • lp.single (E := fun _ : ℕ => ℝ) (1 : ENNReal) n (1 : ℝ)
    have hxN_norm : ‖(T xN).val‖ = (N : ℝ) := by
      have h1 : ‖(T xN).val‖ = ‖T xN‖ := rfl
      rw [h1, T.norm_map, l1_norm_eq_tsum]
      have hcoord : (fun m => |xN m|) = fun m => if m < N then (1 : ℝ) else 0 := by
        ext m
        rw [l1_sum_single_apply]
        by_cases h : m < N
        · simp [h, hε_abs m]
        · simp [h]
      rw [hcoord, tsum_eq_sum (s := Finset.range N)]
      · rw [Finset.sum_congr rfl (fun m hm => if_pos (Finset.mem_range.mp hm))]
        simp
      · intro m hm
        exact if_neg (Finset.mem_range.not.mp hm)
    have hnonempty : (Set.univ : Set unitInterval).Nonempty :=
      ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, Set.mem_univ _⟩
    have hcont : ContinuousOn (fun t : unitInterval => |(T xN).val t|) Set.univ :=
      ((T xN).val.continuous.abs).continuousOn
    obtain ⟨tN, _, htN_max⟩ := isCompact_univ.exists_isMaxOn hnonempty hcont
    have htN_abs : |(T xN).val tN| = (N : ℝ) := by
      apply le_antisymm
      · rw [← hxN_norm]
        simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (T xN).val tN
      · rw [← hxN_norm]
        refine ContinuousMap.norm_le _ (abs_nonneg _) |>.mpr (fun t => ?_)
        simpa [Real.norm_eq_abs] using htN_max (Set.mem_univ t)
    have hval : (T xN).val tN = ∑ n ∈ Finset.range N, ε n * e n tN :=
      eval_T_sum_single T ε N tN
    rw [hval] at htN_abs
    have ha : ∀ n < N, |ε n * e n tN| ≤ 1 := by
      intro n _
      rw [abs_mul, hε_abs n, one_mul]
      exact he_le n tN
    obtain ⟨σN, hσN, hprod⟩ := abs_sum_eq_card_imp_const ha htN_abs
    refine ⟨tN, σN, hσN, fun n hn => ?_⟩
    have hmul := congrArg (fun z => ε n * z) (hprod n hn)
    rw [← mul_assoc, hε_sq n, one_mul, mul_comm] at hmul
    exact hmul
  choose tSeq σSeq hσSeq hSeq using hstep
  have hunion : {N : ℕ | σSeq N = 1} ∪ {N : ℕ | σSeq N = -1} = Set.univ := by
    ext N
    simp [hσSeq N]
  have hinf : ({N : ℕ | σSeq N = 1} ∪ {N : ℕ | σSeq N = -1}).Infinite := by
    rw [hunion]
    exact Set.infinite_univ
  obtain ⟨σ, hσ, hS_inf⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ {N : ℕ | σSeq N = σ}.Infinite := by
    rcases Set.infinite_union.mp hinf with h1 | h2
    · exact ⟨1, Or.inl rfl, h1⟩
    · exact ⟨-1, Or.inr rfl, h2⟩
  let S : Set ℕ := {N : ℕ | σSeq N = σ}
  let φ : ℕ → ℕ := Nat.nth (· ∈ S)
  have hφ_mono : StrictMono φ := Nat.nth_strictMono hS_inf
  have hφ_mem : ∀ k, σSeq (φ k) = σ := fun k => Nat.nth_mem_of_infinite hS_inf k
  obtain ⟨tStar, _, ψ, hψ_mono, htStar⟩ :=
    isCompact_univ.tendsto_subseq (x := fun k => tSeq (φ k)) (fun _ => Set.mem_univ _)
  have he_star : ∀ n, e n tStar = σ * ε n := by
    intro n
    have h1 : Tendsto (fun k => e n (tSeq (φ (ψ k)))) atTop (𝓝 (e n tStar)) :=
      ((e n).continuous.tendsto tStar).comp htStar
    have h2 : Tendsto (fun k => e n (tSeq (φ (ψ k)))) atTop (𝓝 (σ * ε n)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (n + 1)] with k hk
      have hlt : n < φ (ψ k) :=
        lt_of_lt_of_le (Nat.lt_of_succ_le hk) (le_trans (hψ_mono.id_le k) (hφ_mono.id_le (ψ k)))
      rw [hSeq (φ (ψ k)) n hlt, hφ_mem (ψ k)]
    exact tendsto_nhds_unique h1 h2
  refine ⟨tStar, σ, hσ, fun c => ?_⟩
  rw [l1_eval_eq_tsum T c tStar]
  have heq : (fun n => c n * e n tStar) = fun n => σ * (c n * ε n) := by
    ext n
    rw [he_star n]
    ring
  rw [heq, tsum_mul_left]

private lemma l1_cauchySeq_of_sign_tendsto (c : ℕ → l1)
    (hconv : ∀ ε : ℕ → ℝ, (∀ n, ε n = 1 ∨ ε n = -1) →
      ∃ L : ℝ, Tendsto (fun k => ∑' n, c k n * ε n) atTop (𝓝 L)) :
    CauchySeq c := by
  have hsumm_mul : ∀ (x : l1) (ε : ℕ → ℝ), (∀ n, ε n = 1 ∨ ε n = -1) →
      Summable (fun n => x n * ε n) := by
    intro x ε hε
    refine Summable.of_norm_bounded (l1_summable x) (fun n => ?_)
    have hε_abs : |ε n| = 1 := by rcases hε n with h | h <;> simp [h]
    rw [Real.norm_eq_abs, abs_mul, hε_abs, mul_one]
  have hcoord : ∀ m : ℕ, ∃ L : ℝ, Tendsto (fun k => c k m) atTop (𝓝 L) := by
    intro m
    let ε₁ : ℕ → ℝ := fun _ => 1
    let ε₂ : ℕ → ℝ := Function.update (fun _ => (1 : ℝ)) m (-1)
    have hε₁ : ∀ n, ε₁ n = 1 ∨ ε₁ n = -1 := fun _ => Or.inl rfl
    have hε₂ : ∀ n, ε₂ n = 1 ∨ ε₂ n = -1 := by
      intro n
      by_cases h : n = m
      · subst h; simp [ε₂]
      · simp [ε₂, h]
    obtain ⟨L₁, hL₁⟩ := hconv ε₁ hε₁
    obtain ⟨L₂, hL₂⟩ := hconv ε₂ hε₂
    refine ⟨(L₁ - L₂) / 2, ?_⟩
    have hdiff : ∀ k, c k m = ((∑' n, c k n * ε₁ n) - (∑' n, c k n * ε₂ n)) / 2 := by
      intro k
      rw [← (hsumm_mul (c k) ε₁ hε₁).tsum_sub (hsumm_mul (c k) ε₂ hε₂)]
      have hpt : (fun n => c k n * ε₁ n - c k n * ε₂ n) =
          fun n => if n = m then 2 * c k m else 0 := by
        ext n
        by_cases h : n = m
        · subst h; simp [ε₁, ε₂]; ring
        · simp [ε₁, ε₂, h]
      rw [hpt, tsum_ite_eq]
      ring
    simp_rw [hdiff]
    exact (hL₁.sub hL₂).div_const 2
  by_contra hnot
  rw [Metric.cauchySeq_iff] at hnot
  push Not at hnot
  obtain ⟨δ, hδ, hnot⟩ := hnot
  choose p hp q hq hdist using hnot
  let d : ℕ → l1 := fun j => c (p j) - c (q j)
  have hp_top : Tendsto p atTop atTop := tendsto_atTop_mono hp tendsto_id
  have hq_top : Tendsto q atTop atTop := tendsto_atTop_mono hq tendsto_id
  have hd_norm : ∀ j, δ ≤ ∑' n, |d j n| := by
    intro j
    rw [← l1_norm_eq_tsum (d j)]
    simpa [d, dist_eq_norm] using hdist j
  have hd_coord : ∀ m, Tendsto (fun j => d j m) atTop (𝓝 0) := by
    intro m
    obtain ⟨L, hL⟩ := hcoord m
    have h := (hL.comp hp_top).sub (hL.comp hq_top)
    simpa [d] using h
  have hd_sign : ∀ ε : ℕ → ℝ, (∀ n, ε n = 1 ∨ ε n = -1) →
      Tendsto (fun j => ∑' n, d j n * ε n) atTop (𝓝 0) := by
    intro ε hε
    obtain ⟨L, hL⟩ := hconv ε hε
    have heq : (fun j => ∑' n, d j n * ε n) =
        fun j => (∑' n, c (p j) n * ε n) - (∑' n, c (q j) n * ε n) := by
      ext j
      rw [← (hsumm_mul (c (p j)) ε hε).tsum_sub (hsumm_mul (c (q j)) ε hε)]
      congr 1
      ext n
      simp [d, sub_mul]
    rw [heq]
    simpa using (hL.comp hp_top).sub (hL.comp hq_top)
  have hstep : ∀ r M : ℕ, ∃ k M' : ℕ,
      r ≤ k ∧ M < M' ∧
      (∑ m ∈ Finset.range M, |d k m|) < δ / 5 ∧
      (∑' n, if n < M' then 0 else |d k n|) < δ / 5 := by
    intro r M
    have hfin : Tendsto (fun k => ∑ m ∈ Finset.range M, |d k m|) atTop (𝓝 0) := by
      have h : Tendsto (fun k => ∑ m ∈ Finset.range M, |d k m|) atTop
          (𝓝 (∑ m ∈ Finset.range M, |(0 : ℝ)|)) :=
        tendsto_finsetSum _ (fun m _ => (continuous_abs.tendsto 0).comp (hd_coord m))
      simpa using h
    have hev1 : ∀ᶠ k in atTop, (∑ m ∈ Finset.range M, |d k m|) < δ / 5 :=
      hfin.eventually (gt_mem_nhds (by linarith))
    obtain ⟨k, hk_lt, hk_ge⟩ := (hev1.and (eventually_ge_atTop r)).exists
    have htail : Tendsto (fun M' => ∑' n, if n < M' then 0 else |d k n|) atTop (𝓝 0) :=
      tendsto_tsum_tail_zero (l1_summable (d k))
    have hev2 : ∀ᶠ M' in atTop, (∑' n, if n < M' then 0 else |d k n|) < δ / 5 :=
      htail.eventually (gt_mem_nhds (by linarith))
    obtain ⟨M', hM'_lt, hM'_ge⟩ := (hev2.and (eventually_ge_atTop (M + 1))).exists
    exact ⟨k, M', hk_ge, Nat.lt_of_succ_le hM'_ge, hk_lt, hM'_lt⟩
  let stepK : ℕ → ℕ → ℕ := fun r M => Classical.choose (hstep r M)
  let stepM : ℕ → ℕ → ℕ := fun r M => Classical.choose (Classical.choose_spec (hstep r M))
  have hstep_spec : ∀ r M,
      r ≤ stepK r M ∧ M < stepM r M ∧
      (∑ m ∈ Finset.range M, |d (stepK r M) m|) < δ / 5 ∧
      (∑' n, if n < stepM r M then 0 else |d (stepK r M) n|) < δ / 5 :=
    fun r M => Classical.choose_spec (Classical.choose_spec (hstep r M))
  let N : ℕ → ℕ := Nat.rec 0 (fun r m => stepM r m)
  let j : ℕ → ℕ := fun r => stepK r (N r)
  have hN_lt : ∀ r, N r < N (r + 1) := fun r => (hstep_spec r (N r)).2.1
  have hN_mono : StrictMono N := strictMono_nat_of_lt_succ hN_lt
  have hj_ge : ∀ r, r ≤ j r := fun r => (hstep_spec r (N r)).1
  have hhead : ∀ r, (∑ m ∈ Finset.range (N r), |d (j r) m|) < δ / 5 :=
    fun r => (hstep_spec r (N r)).2.2.1
  have htail : ∀ r, (∑' n, if n < N (r + 1) then 0 else |d (j r) n|) < δ / 5 :=
    fun r => (hstep_spec r (N r)).2.2.2
  have hex_block : ∀ n : ℕ, ∃ r, n < N (r + 1) := fun n =>
    ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (hN_mono.id_le (n + 1))⟩
  let block : ℕ → ℕ := fun n => Nat.find (hex_block n)
  have hblock_eq : ∀ r n, N r ≤ n → n < N (r + 1) → block n = r := by
    intro r n hlo hhi
    have hle : block n ≤ r := Nat.find_min' (hex_block n) hhi
    by_contra hne
    have hlt : block n < r := lt_of_le_of_ne hle hne
    have h1 : N (block n + 1) ≤ N r := hN_mono.monotone (Nat.succ_le_of_lt hlt)
    have h2 : n < N (block n + 1) := Nat.find_spec (hex_block n)
    omega
  let ε : ℕ → ℝ := fun n => if 0 ≤ d (j (block n)) n then 1 else -1
  have hε : ∀ n, ε n = 1 ∨ ε n = -1 := fun n => by
    dsimp [ε]
    split_ifs <;> simp
  have hε_abs : ∀ n, |ε n| = 1 := fun n => by rcases hε n with h | h <;> simp [h]
  have hlower : ∀ r, δ / 5 ≤ ∑' n, d (j r) n * ε n := by
    intro r
    have hs_prod : Summable (fun n => d (j r) n * ε n) := hsumm_mul (d (j r)) ε hε
    have hsplit1 := tsum_eq_sum_range_add_tsum_tail hs_prod (N (r + 1))
    rw [← Finset.sum_range_add_sum_Ico _ (le_of_lt (hN_lt r))] at hsplit1
    have hsplit2 := tsum_eq_sum_range_add_tsum_tail (l1_summable (d (j r))) (N (r + 1))
    rw [← Finset.sum_range_add_sum_Ico _ (le_of_lt (hN_lt r))] at hsplit2
    have hS1 : -(δ / 5) < ∑ n ∈ Finset.range (N r), d (j r) n * ε n := by
      have h1 : |∑ n ∈ Finset.range (N r), d (j r) n * ε n| ≤
          ∑ n ∈ Finset.range (N r), |d (j r) n * ε n| := Finset.abs_sum_le_sum_abs _ _
      have h2 : ∑ n ∈ Finset.range (N r), |d (j r) n * ε n| =
          ∑ n ∈ Finset.range (N r), |d (j r) n| := by
        apply Finset.sum_congr rfl
        intro n _
        rw [abs_mul, hε_abs n, mul_one]
      have h3 : |∑ n ∈ Finset.range (N r), d (j r) n * ε n| < δ / 5 :=
        lt_of_le_of_lt (h2 ▸ h1) (hhead r)
      linarith [(abs_lt.mp h3).1]
    have hS3 : -(δ / 5) < ∑' n, if n < N (r + 1) then 0 else d (j r) n * ε n := by
      have htail_abs_summ :
          Summable (fun n => ‖if n < N (r + 1) then (0 : ℝ) else d (j r) n * ε n‖) := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
          (l1_summable (d (j r)))
        by_cases hn : n < N (r + 1)
        · simp [hn]
        · simp [hn, Real.norm_eq_abs, hε_abs n]
      have h1 : |∑' n, if n < N (r + 1) then 0 else d (j r) n * ε n| ≤
          ∑' n, if n < N (r + 1) then 0 else |d (j r) n| := by
        have hle := norm_tsum_le_tsum_norm htail_abs_summ
        rw [Real.norm_eq_abs] at hle
        refine le_trans hle (le_of_eq ?_)
        congr 1
        ext n
        by_cases hn : n < N (r + 1)
        · simp [hn]
        · simp [hn, Real.norm_eq_abs, hε_abs n]
      have h2 : |∑' n, if n < N (r + 1) then 0 else d (j r) n * ε n| < δ / 5 :=
        lt_of_le_of_lt h1 (htail r)
      linarith [(abs_lt.mp h2).1]
    have hmid_eq : ∑ n ∈ Finset.Ico (N r) (N (r + 1)), d (j r) n * ε n =
        ∑ n ∈ Finset.Ico (N r) (N (r + 1)), |d (j r) n| := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.mem_Ico] at hn
      have hb : block n = r := hblock_eq r n hn.1 hn.2
      dsimp [ε]
      rw [hb]
      split_ifs with hnn
      · rw [mul_one, abs_of_nonneg hnn]
      · push Not at hnn
        rw [mul_neg_one, abs_of_neg hnn]
    have hmid_gt : 3 * δ / 5 < ∑ n ∈ Finset.Ico (N r) (N (r + 1)), |d (j r) n| := by
      linarith [hd_norm (j r), hhead r, htail r, hsplit2]
    linarith [hsplit1, hS1, hS3, hmid_eq, hmid_gt]
  have hj_top : Tendsto j atTop atTop := tendsto_atTop_mono hj_ge tendsto_id
  have hlim0 : Tendsto (fun r => ∑' n, d (j r) n * ε n) atTop (𝓝 0) :=
    (hd_sign ε hε).comp hj_top
  have hle0 : δ / 5 ≤ 0 :=
    ge_of_tendsto' hlim0 hlower
  linarith

private lemma mem_of_mem_B1 {A : Submodule ℝ C(unitInterval, ℝ)}
    (T : l1 ≃ₗᵢ[ℝ] A) {h : unitInterval → ℝ} (hh : h ∈ OMA.S_mo_117837.B1 A) :
    ∃ a : A, (a.val : unitInterval → ℝ) = h := by
  obtain ⟨_, g, hgA, hglim⟩ := hh
  let c : ℕ → l1 := fun k => T.symm ⟨g k, hgA k⟩
  have hc_eval : ∀ k, (T (c k)).val = g k := fun k => by
    simp [c]
  have hconv : ∀ ε : ℕ → ℝ, (∀ n, ε n = 1 ∨ ε n = -1) →
      ∃ L : ℝ, Tendsto (fun k => ∑' n, c k n * ε n) atTop (𝓝 L) := by
    intro ε hε
    obtain ⟨tStar, σ, hσ, htStar⟩ := exists_sign_realizing_point T ε hε
    have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    refine ⟨σ * h tStar, ?_⟩
    have heq : (fun k => ∑' n, c k n * ε n) = fun k => σ * g k tStar := by
      ext k
      have h1 := htStar (c k)
      rw [hc_eval k] at h1
      have h2 := congrArg (fun z => σ * z) h1
      rw [← mul_assoc, hσ_sq, one_mul] at h2
      exact h2.symm
    rw [heq]
    exact (hglim tStar).const_mul σ
  have hcauchy : CauchySeq c := l1_cauchySeq_of_sign_tendsto c hconv
  obtain ⟨cStar, hcStar⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨T cStar, ?_⟩
  ext t
  have hcont : Continuous (fun x : l1 => (T x).val t) :=
    (continuous_eval_at t).comp (continuous_subtype_val.comp T.continuous)
  have hlim1 : Tendsto (fun k => g k t) atTop (𝓝 ((T cStar).val t)) := by
    simpa [Function.comp_def, hc_eval] using (hcont.tendsto cStar).comp hcStar
  exact tendsto_nhds_unique hlim1 (hglim t)

end Mo117837

theorem OMA.solution : type_of% @OMA.S_mo_117837.main := by
  intro A hT g f hg hunif
  obtain ⟨T⟩ := hT
  choose a ha using fun k => Mo117837.mem_of_mem_B1 T (hg k)
  let c : ℕ → Mo117837.l1 := fun k => T.symm (a k)
  have hcauchy : CauchySeq c := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rw [Metric.tendstoUniformly_iff] at hunif
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hunif (ε / 3) (by linarith))
    refine ⟨K, fun m hm n hn => ?_⟩
    have hdist : dist (c m) (c n) = ‖(a m).val - (a n).val‖ := by
      dsimp only [c]
      rw [dist_eq_norm, ← T.symm.map_sub, T.symm.norm_map]
      rfl
    rw [hdist]
    have hle : ‖(a m).val - (a n).val‖ ≤ 2 * ε / 3 := by
      refine (ContinuousMap.norm_le _ (by linarith)).mpr (fun t => ?_)
      have hmt : dist (f t) (g m t) < ε / 3 := hK m hm t
      have hnt : dist (f t) (g n t) < ε / 3 := hK n hn t
      have htri : dist (g m t) (g n t) ≤ dist (g m t) (f t) + dist (f t) (g n t) :=
        dist_triangle _ _ _
      rw [dist_comm (g m t) (f t)] at htri
      have hpt : ‖((a m).val - (a n).val) t‖ = dist (g m t) (g n t) := by
        simp [ha m, ha n, dist_eq_norm]
      linarith
    linarith
  obtain ⟨cStar, hcStar⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hf_eq : ∀ t : unitInterval, f t = (T cStar).val t := by
    intro t
    have hcont : Continuous (fun x : Mo117837.l1 => (T x).val t) :=
      (Mo117837.continuous_eval_at t).comp (continuous_subtype_val.comp T.continuous)
    have hlim1 : Tendsto (fun k => g k t) atTop (𝓝 ((T cStar).val t)) := by
      have h := (hcont.tendsto cStar).comp hcStar
      simpa [Function.comp_def, c, ha] using h
    have hlim2 : Tendsto (fun k => g k t) atTop (𝓝 (f t)) := hunif.tendsto_at t
    exact tendsto_nhds_unique hlim2 hlim1
  refine ⟨⟨‖(T cStar).val‖, fun t => ?_⟩, fun _ => (T cStar).val, fun _ => (T cStar).property,
    fun t => ?_⟩
  · rw [hf_eq t]
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (T cStar).val t
  · rw [hf_eq t]
    exact tendsto_const_nhds
