import OMAStatements.S_mo_235570
-- Problem: MathOverflow 235570. Classical answer (Chung-Fuchs): a mean zero integer walk is recurrent.
-- Proof: strong law gives P(|S_n| < eps n) >= 1/2 eventually; a second moment bound gives
-- sum_{n<N} P(S_n = x) <= 2 sum_{n<N} P(S_n = 0) for every x; counting sites contradicts a finite Green sum.
namespace OMA.P_mo_235570

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ : ℕ → Ω → ℤ}

/-- Block sum `σ m + ... + σ (m + k - 1)`. -/
def B (σ : ℕ → Ω → ℤ) (m k : ℕ) (ω : Ω) : ℤ := ∑ i ∈ Finset.Ico m (m + k), σ i ω

/-- `P(S_n = x)` as a real number. -/
noncomputable def a (P : Measure Ω) (σ : ℕ → Ω → ℤ) (x : ℤ) (n : ℕ) : ℝ :=
  P.real {ω | B σ 0 n ω = x}

lemma B_fun (σ : ℕ → Ω → ℤ) (m k : ℕ) : B σ m k = ∑ i ∈ Finset.Ico m (m + k), σ i := by
  ext ω
  simp [B, Finset.sum_apply]

lemma meas_B (hm : ∀ i, Measurable (σ i)) (m k : ℕ) : Measurable (B σ m k) :=
  Finset.measurable_sum _ (fun i _ => hm i)

lemma B_succ (σ : ℕ → Ω → ℤ) (m k : ℕ) : B σ m (k + 1) = B σ m k + σ (m + k) := by
  ext ω
  simp only [B, Pi.add_apply]
  rw [← add_assoc, Finset.sum_Ico_succ_top (by omega)]

lemma law_B (hm : ∀ i, Measurable (σ i)) (hi : iIndepFun σ P)
    (hd : ∀ i, IdentDistrib (σ i) (σ 0) P P) (m k : ℕ) :
    P.map (B σ m k) = P.map (B σ 0 k) := by
  induction k with
  | zero =>
    have : B σ m 0 = B σ 0 0 := by
      ext ω
      simp [B]
    rw [this]
  | succ k ih =>
    have ind : ∀ m, IndepFun (B σ m k) (σ (m + k)) P := by
      intro m
      rw [B_fun]
      exact hi.indepFun_finsetSum_of_notMem hm (by simp)
    rw [B_succ σ m k, B_succ σ 0 k,
      (ind m).map_add_eq_map_conv_map (meas_B hm m k) (hm _),
      (ind 0).map_add_eq_map_conv_map (meas_B hm 0 k) (hm _), ih,
      (hd (m + k)).map_eq, (hd (0 + k)).map_eq]

lemma indep_B (hm : ∀ i, Measurable (σ i)) (hi : iIndepFun σ P) (m k : ℕ) :
    IndepFun (B σ 0 m) (B σ m k) P := by
  have h := hi.indepFun_finset (Finset.Ico 0 (0 + m)) (Finset.Ico m (m + k))
    (by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_Ico] at h1 h2
      omega) hm
  have hφ : Measurable (fun v : (Finset.Ico 0 (0 + m)) → ℤ => ∑ i, v i) :=
    Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
  have hψ : Measurable (fun v : (Finset.Ico m (m + k)) → ℤ => ∑ i, v i) :=
    Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
  have h2 := h.comp hφ hψ
  have e1 : B σ 0 m = (fun v : (Finset.Ico 0 (0 + m)) → ℤ => ∑ i, v i) ∘
      (fun a (i : (Finset.Ico 0 (0 + m))) => σ i a) := by
    ext ω
    simp only [B, Function.comp]
    exact (Finset.sum_coe_sort (Finset.Ico 0 (0 + m)) (fun i => σ i ω)).symm
  have e2 : B σ m k = (fun v : (Finset.Ico m (m + k)) → ℤ => ∑ i, v i) ∘
      (fun a (i : (Finset.Ico m (m + k))) => σ i a) := by
    ext ω
    simp only [B, Function.comp]
    exact (Finset.sum_coe_sort (Finset.Ico m (m + k)) (fun i => σ i ω)).symm
  rw [e1, e2]
  exact h2

lemma key (hm : ∀ i, Measurable (σ i)) (hi : iIndepFun σ P)
    (hd : ∀ i, IdentDistrib (σ i) (σ 0) P P) (x : ℤ) (m n : ℕ) (hmn : m ≤ n) :
    P.real {ω | B σ 0 m ω = x ∧ B σ 0 n ω = x} = a P σ x m * a P σ 0 (n - m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hsplit : ∀ ω, B σ 0 (m + k) ω = B σ 0 m ω + B σ m k ω := by
    intro ω
    simp only [B, zero_add]
    exact (Finset.sum_Ico_consecutive (fun i => σ i ω) (Nat.zero_le m) (Nat.le_add_right m k)).symm
  have hset : {ω | B σ 0 m ω = x ∧ B σ 0 (m + k) ω = x} =
      (B σ 0 m) ⁻¹' {x} ∩ (B σ m k) ⁻¹' {0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      hsplit]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by omega⟩
  have hlaw : P ((B σ m k) ⁻¹' {0}) = P ((B σ 0 k) ⁻¹' {0}) := by
    rw [← Measure.map_apply (meas_B hm m k) (measurableSet_singleton 0), law_B hm hi hd,
      Measure.map_apply (meas_B hm 0 k) (measurableSet_singleton 0)]
  have hk : m + k - m = k := by omega
  rw [hset, hk]
  unfold a Measure.real
  rw [(indep_B hm hi m k).measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _)
    (measurableSet_singleton _), hlaw, ENNReal.toReal_mul]
  rfl

lemma a_nonneg (x : ℤ) (n : ℕ) : 0 ≤ a P σ x n := measureReal_nonneg

lemma sum_shift (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) (N m : ℕ) :
    ∑ n ∈ Finset.range N, (if m ≤ n then g (n - m) else 0) ≤ ∑ n ∈ Finset.range N, g n := by
  rw [← Finset.sum_filter]
  have hf : (Finset.range N).filter (fun n => m ≤ n) = Finset.Ico m N := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hf, Finset.sum_Ico_eq_sum_range]
  have : ∑ k ∈ Finset.range (N - m), g (m + k - m) = ∑ k ∈ Finset.range (N - m), g k :=
    Finset.sum_congr rfl (fun k _ => by rw [Nat.add_sub_cancel_left])
  rw [this]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.2 (Nat.sub_le N m)) (fun n _ _ => hg n)

/-- Second moment bound: the expected number of visits to `x` before time `N` is at most twice
the expected number of visits to `0`. -/
lemma visits_le (hm : ∀ i, Measurable (σ i)) (hi : iIndepFun σ P)
    (hd : ∀ i, IdentDistrib (σ i) (σ 0) P P) (x : ℤ) (N : ℕ) :
    ∑ n ∈ Finset.range N, a P σ x n ≤ 2 * ∑ n ∈ Finset.range N, a P σ 0 n := by
  set A := ∑ n ∈ Finset.range N, a P σ x n with hA
  set G := ∑ n ∈ Finset.range N, a P σ 0 n with hG
  have hA0 : 0 ≤ A := Finset.sum_nonneg (fun n _ => a_nonneg x n)
  have hG0 : 0 ≤ G := Finset.sum_nonneg (fun n _ => a_nonneg 0 n)
  let E : ℕ → Set Ω := fun n => {ω | B σ 0 n ω = x}
  have hE : ∀ n, MeasurableSet (E n) := fun n =>
    (meas_B hm 0 n) (measurableSet_singleton x)
  let V : Ω → ℝ := fun ω => ∑ n ∈ Finset.range N, (E n).indicator (fun _ => (1 : ℝ)) ω
  have hVint : Integrable V P :=
    integrable_finsetSum _ (fun n _ => (integrable_const (1 : ℝ)).indicator (hE n))
  have hEV : ∫ ω, V ω ∂P = A := by
    simp only [V]
    rw [integral_finsetSum _ (fun n _ => (integrable_const (1 : ℝ)).indicator (hE n))]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [integral_indicator_const _ (hE n)]
    simp [a, E]
  have hVV : ∀ ω, V ω * V ω = ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
      (E m ∩ E n).indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    simp only [V]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ => ?_))
    simp only [Set.indicator_apply, Set.mem_inter_iff]
    split_ifs <;> simp_all
  have hWint : Integrable (fun ω => V ω * V ω) P := by
    have : (fun ω => V ω * V ω) = fun ω => ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        (E m ∩ E n).indicator (fun _ => (1 : ℝ)) ω := funext hVV
    rw [this]
    exact integrable_finsetSum _ (fun m _ => integrable_finsetSum _
      (fun n _ => (integrable_const (1 : ℝ)).indicator ((hE m).inter (hE n))))
  have hEVV : ∫ ω, V ω * V ω ∂P = ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
      P.real (E m ∩ E n) := by
    have : (fun ω => V ω * V ω) = fun ω => ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        (E m ∩ E n).indicator (fun _ => (1 : ℝ)) ω := funext hVV
    rw [this, integral_finsetSum _ (fun m _ => integrable_finsetSum _
      (fun n _ => (integrable_const (1 : ℝ)).indicator ((hE m).inter (hE n))))]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [integral_finsetSum _
      (fun n _ => (integrable_const (1 : ℝ)).indicator ((hE m).inter (hE n)))]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [integral_indicator_const _ ((hE m).inter (hE n))]
    simp
  -- Jensen: A^2 ≤ E V^2
  have hJ : A ^ 2 ≤ ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, P.real (E m ∩ E n) := by
    rw [← hEVV]
    have hmono : ∫ ω, (2 * A * V ω - A ^ 2) ∂P ≤ ∫ ω, V ω * V ω ∂P := by
      refine integral_mono ((hVint.const_mul (2 * A)).sub (integrable_const _)) hWint ?_
      intro ω
      show 2 * A * V ω - A ^ 2 ≤ V ω * V ω
      nlinarith [sq_nonneg (V ω - A)]
    have hl : ∫ ω, (2 * A * V ω - A ^ 2) ∂P = 2 * A * A - A ^ 2 := by
      rw [integral_sub (hVint.const_mul (2 * A)) (integrable_const _), integral_const_mul, hEV]
      simp
    rw [hl] at hmono
    nlinarith
  -- bound of the pair probabilities
  let b : ℕ → ℕ → ℝ := fun m n => if m ≤ n then a P σ 0 (n - m) else 0
  have hb0 : ∀ m n, 0 ≤ b m n := by
    intro m n
    simp only [b]
    split_ifs
    · exact a_nonneg 0 _
    · exact le_refl _
  have hc : ∀ m n, P.real (E m ∩ E n) ≤ a P σ x m * b m n + a P σ x n * b n m := by
    intro m n
    rcases le_total m n with h | h
    · have h1 : P.real (E m ∩ E n) = a P σ x m * b m n := by
        simp only [b, if_pos h]
        exact key hm hi hd x m n h
      have h2 : 0 ≤ a P σ x n * b n m := mul_nonneg (a_nonneg x n) (hb0 n m)
      linarith
    · have h1 : P.real (E m ∩ E n) = a P σ x n * b n m := by
        simp only [b, if_pos h]
        rw [Set.inter_comm]
        exact key hm hi hd x n m h
      have h2 : 0 ≤ a P σ x m * b m n := mul_nonneg (a_nonneg x m) (hb0 m n)
      linarith
  have hb : ∀ m, ∑ n ∈ Finset.range N, b m n ≤ G := fun m =>
    sum_shift (fun n => a P σ 0 n) (fun n => a_nonneg 0 n) N m
  have h1 : ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, a P σ x m * b m n ≤ A * G := by
    rw [hA, Finset.sum_mul]
    refine Finset.sum_le_sum (fun m _ => ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hb m) (a_nonneg x m)
  have h2 : ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, a P σ x n * b n m ≤ A * G := by
    rw [Finset.sum_comm]
    exact h1
  have h3 : A ^ 2 ≤ A * G + A * G := by
    refine hJ.trans ?_
    refine le_trans (Finset.sum_le_sum (fun m _ => Finset.sum_le_sum (fun n _ => hc m n))) ?_
    simp only [Finset.sum_add_distrib]
    linarith
  by_contra hcon
  rw [not_le] at hcon
  nlinarith

/-- Weak law of large numbers in the form needed. -/
lemma wlln (hm : ∀ i, Measurable (σ i)) (hi : iIndepFun σ P)
    (hd : ∀ i, IdentDistrib (σ i) (σ 0) P P)
    (hint : Integrable (fun ω => (σ 0 ω : ℝ)) P) (h0 : (∫ ω, (σ 0 ω : ℝ) ∂P) = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ n0 : ℕ, ∀ n, n0 ≤ n → 1 / 2 ≤ P.real {ω | |(B σ 0 n ω : ℝ)| < ε * n} := by
  let X : ℕ → Ω → ℝ := fun i ω => (σ i ω : ℝ)
  have hcast : Measurable (fun z : ℤ => (z : ℝ)) := measurable_from_top
  have hXm : ∀ i, Measurable (X i) := fun i => hcast.comp (hm i)
  have hXi : iIndepFun X P := hi.comp (fun _ z => (z : ℝ)) (fun _ => hcast)
  have hpair : Pairwise (Function.onFun (fun x y => IndepFun x y P) X) := fun i j hij => hXi.indepFun hij
  have hXd : ∀ i, IdentDistrib (X i) (X 0) P P := fun i => (hd i).comp hcast
  have hslln := strong_law_ae_real X hint hpair hXd
  have hX0 : (∫ ω, X 0 ω ∂P) = 0 := h0
  rw [hX0] at hslln
  let f : ℕ → Ω → ℝ := fun n ω => (∑ i ∈ Finset.range n, X i ω) / n
  have hfm : ∀ n, AEStronglyMeasurable (f n) P := fun n =>
    ((Finset.measurable_sum _ (fun i _ => hXm i)).div_const _).aestronglyMeasurable
  have htim : TendstoInMeasure P f atTop (fun _ => (0 : ℝ)) :=
    tendstoInMeasure_of_tendsto_ae hfm hslln
  have ht := htim (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  have hev : ∀ᶠ n in atTop, P {ω | ENNReal.ofReal ε ≤ edist (f n ω) 0} < 1 / 2 :=
    (tendsto_order.1 ht).2 (1 / 2) (by norm_num)
  obtain ⟨n1, hn1⟩ := eventually_atTop.1 hev
  refine ⟨max n1 1, fun n hn => ?_⟩
  have hn1' : n1 ≤ n := le_trans (le_max_left _ _) hn
  have hnpos : (0 : ℝ) < n := by
    have : 1 ≤ n := le_trans (le_max_right _ _) hn
    exact_mod_cast this
  set T : Set Ω := {ω | |(B σ 0 n ω : ℝ)| < ε * n} with hT
  have hsub : Tᶜ ⊆ {ω | ENNReal.ofReal ε ≤ edist (f n ω) 0} := by
    intro ω hω
    simp only [hT, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω
    simp only [Set.mem_ofPred_eq]
    rw [edist_dist, Real.dist_eq, sub_zero]
    apply ENNReal.ofReal_le_ofReal
    have hfe : f n ω = (B σ 0 n ω : ℝ) / n := by
      simp [f, X, B]
    rw [hfe, abs_div, abs_of_pos hnpos, le_div_iff₀ hnpos]
    exact hω
  have hbad : P.real Tᶜ ≤ 1 / 2 := by
    have h1 : P.real Tᶜ ≤ P.real {ω | ENNReal.ofReal ε ≤ edist (f n ω) 0} := measureReal_mono hsub
    have h2 : P.real {ω | ENNReal.ofReal ε ≤ edist (f n ω) 0} ≤ 1 / 2 := by
      have := ENNReal.toReal_mono (by norm_num) (hn1 n hn1').le
      simpa [Measure.real] using this
    linarith
  have huniv : (1 : ℝ) ≤ P.real T + P.real Tᶜ := by
    have := measureReal_union_le (μ := P) T Tᶜ
    rw [Set.union_compl_self] at this
    simpa using this
  linarith

end OMA.P_mo_235570

open MeasureTheory ProbabilityTheory OMA.P_mo_235570 in
theorem OMA.solution : type_of% @OMA.S_mo_235570.main := by
  intro Ω _ P _ σ hm hi hd hint h0
  by_contra hne
  set T := ∑' n : ℕ, P {ω | (∑ i ∈ Finset.range (n + 1), σ i ω) = 0} with hTdef
  set G : ℝ := 1 + T.toReal with hGdef
  have hG1 : 1 ≤ G := by
    have : 0 ≤ T.toReal := ENNReal.toReal_nonneg
    linarith
  have hG : ∀ N, ∑ n ∈ Finset.range N, a P σ 0 n ≤ G := by
    intro N
    have h1 : ∑ n ∈ Finset.range N, a P σ 0 n ≤ ∑ n ∈ Finset.range (N + 1), a P σ 0 n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (Nat.le_succ N))
        (fun n _ _ => a_nonneg 0 n)
    rw [Finset.sum_range_succ'] at h1
    have h2 : a P σ 0 0 ≤ 1 := measureReal_le_one
    have h3 : ∑ n ∈ Finset.range N, a P σ 0 (n + 1) ≤ T.toReal := by
      have e : ∑ n ∈ Finset.range N, a P σ 0 (n + 1) =
          (∑ n ∈ Finset.range N, P {ω | (∑ i ∈ Finset.range (n + 1), σ i ω) = 0}).toReal := by
        rw [ENNReal.toReal_sum (fun n _ => measure_ne_top P _)]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        simp [a, B, Measure.real]
      rw [e]
      exact ENNReal.toReal_mono hne (ENNReal.sum_le_tsum _)
    linarith
  have hGpos : 0 < G := by linarith
  set ε : ℝ := 1 / (16 * G) with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨n0, hn0⟩ := wlln hm hi hd hint h0 ε hε
  set N : ℕ := 2 * n0 + ⌈24 * G⌉₊ + 1 with hNdef
  set M : ℕ := ⌈ε * N⌉₊ with hMdef
  have hMle : (M : ℝ) ≤ ε * N + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hMge : ε * N ≤ M := Nat.le_ceil _
  let q : ℕ → ℝ := fun n => P.real {ω | |(B σ 0 n ω : ℝ)| < ε * n}
  have hq0 : ∀ n, 0 ≤ q n := fun n => measureReal_nonneg
  have h1 : ∀ n ∈ Finset.range N, q n ≤ ∑ x ∈ Finset.Icc (-(M : ℤ)) M, a P σ x n := by
    intro n hn
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.1 hn).le
    have hsub : {ω | |(B σ 0 n ω : ℝ)| < ε * n} ⊆
        ⋃ x ∈ Finset.Icc (-(M : ℤ)) M, {ω | B σ 0 n ω = x} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, exists_eq_right', Finset.mem_Icc]
      have hlt : |(B σ 0 n ω : ℝ)| < (M : ℝ) + 1 := by
        have : ε * n ≤ ε * N := mul_le_mul_of_nonneg_left hnN hε.le
        linarith
      rw [abs_lt] at hlt
      constructor
      · have : (-(M : ℤ) - 1 : ℝ) < (B σ 0 n ω : ℝ) := by push_cast; linarith [hlt.1]
        have h' : (-(M : ℤ) - 1 : ℤ) < B σ 0 n ω := by exact_mod_cast this
        omega
      · have h' : B σ 0 n ω < (M : ℤ) + 1 := by exact_mod_cast hlt.2
        omega
    exact (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_biUnion_finset_le _ _)
  have h2 : ∑ n ∈ Finset.range N, q n ≤ (2 * M + 1) * (2 * G) := by
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_comm]
    have hx : ∀ x ∈ Finset.Icc (-(M : ℤ)) M, ∑ n ∈ Finset.range N, a P σ x n ≤ 2 * G :=
      fun x _ => (visits_le hm hi hd x N).trans (by linarith [hG N])
    refine (Finset.sum_le_sum hx).trans ?_
    rw [Finset.sum_const, Int.card_Icc]
    have hc : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
    rw [hc]
    simp
  have hn0N : n0 ≤ N := by omega
  have h3 : ((N : ℝ) - n0) / 2 ≤ ∑ n ∈ Finset.range N, q n := by
    have hsub : Finset.Ico n0 N ⊆ Finset.range N := by
      intro n hn
      simp only [Finset.mem_Ico] at hn
      exact Finset.mem_range.2 hn.2
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hq0 n))
    have hle : ∑ n ∈ Finset.Ico n0 N, (1 / 2 : ℝ) ≤ ∑ n ∈ Finset.Ico n0 N, q n :=
      Finset.sum_le_sum (fun n hn => hn0 n (Finset.mem_Ico.1 hn).1)
    refine le_trans (le_of_eq ?_) hle
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hn0N]
    ring
  have hNbig : 2 * (n0 : ℝ) + 24 * G + 1 ≤ N := by
    have : 24 * G ≤ (⌈24 * G⌉₊ : ℝ) := Nat.le_ceil _
    rw [hNdef]
    push_cast
    linarith
  have hεG : ε * G = 1 / 16 := by
    rw [hεdef]
    field_simp
  have hfin : ((N : ℝ) - n0) / 2 ≤ (2 * (ε * N + 1) + 1) * (2 * G) := by
    refine (h3.trans h2).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    linarith
  have hexp : (2 * (ε * N + 1) + 1) * (2 * G) = 4 * (ε * G) * N + 6 * G := by ring
  rw [hexp, hεG] at hfin
  linarith
