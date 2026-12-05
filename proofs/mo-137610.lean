import OMAStatements.S_mo_137610

open Real

namespace OMA.P137610

theorem arctan_bounds {y : ℝ} (hy : 0 ≤ y) : y / (1 + y ^ 2) ≤ arctan y ∧ arctan y ≤ y := by
  rcases hy.eq_or_lt with h | h
  · subst h; simp
  · obtain ⟨ξ, hξ, hd⟩ := exists_deriv_eq_slope arctan h continuous_arctan.continuousOn
      differentiable_arctan.differentiableOn
    rw [Real.deriv_arctan, arctan_zero] at hd
    simp only [sub_zero] at hd
    have hξ0 : 0 < ξ := hξ.1
    have hξy : ξ < y := hξ.2
    have harc : arctan y = y * (1 / (1 + ξ ^ 2)) := by
      rw [hd]; field_simp
    have hpos : 0 < 1 + ξ ^ 2 := by positivity
    rw [harc, mul_one_div]
    constructor
    · apply div_le_div_of_nonneg_left hy hpos
      nlinarith
    · apply div_le_self hy
      nlinarith

noncomputable def g1 (t : ℕ → ℝ) (i : ℕ) (v : ℝ) : ℝ := t i / (t i ^ 2 + v ^ 2)

noncomputable def g2 (t : ℕ → ℝ) (i : ℕ) (v : ℝ) : ℝ := -(2 * t i * v) / (t i ^ 2 + v ^ 2) ^ 2

theorem phi_props (t : ℕ → ℝ) (ht : ∀ i, (2:ℝ) ^ i ≤ t i) :
    ∃ φ φ1 φ2 : ℝ → ℝ, ContDiff ℝ 2 φ ∧ (∀ v, HasDerivAt φ (φ1 v) v) ∧
      (∀ v, HasDerivAt φ1 (φ2 v) v) ∧ (∀ v, 0 ≤ φ1 v) ∧ (∀ v, 0 ≤ v → φ2 v ≤ 0) ∧
      (∀ v, 0 ≤ v → v * φ1 v ≤ φ v) ∧ (∀ v, φ v = ∑' i, arctan (v / t i)) ∧
      (∀ v, 0 ≤ v → Summable fun i => arctan (v / t i)) := by
  have ht1 : ∀ i, 1 ≤ t i := fun i => le_trans (one_le_pow₀ (by norm_num)) (ht i)
  have htp : ∀ i, 0 < t i := fun i => lt_of_lt_of_le one_pos (ht1 i)
  have hinv : ∀ i, 1 / t i ≤ (1/2 : ℝ) ^ i := by
    intro i
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) (ht i)
  have hd0 : ∀ i v, HasDerivAt (fun v => arctan (v / t i)) (g1 t i v) v := by
    intro i v
    have h := ((hasDerivAt_id v).div_const (t i)).arctan
    refine h.congr_deriv ?_
    have : t i ≠ 0 := (htp i).ne'
    rw [g1]
    simp only [id]
    field_simp
  have hd1 : ∀ i v, HasDerivAt (g1 t i) (g2 t i v) v := by
    intro i v
    have hne : t i ^ 2 + v ^ 2 ≠ 0 := by have := htp i; positivity
    have h : HasDerivAt (fun x => t i / (t i ^ 2 + x ^ 2)) _ v :=
      (hasDerivAt_const v (t i)).div ((hasDerivAt_pow 2 v).const_add (t i ^ 2)) hne
    show HasDerivAt (fun x => t i / (t i ^ 2 + x ^ 2)) (g2 t i v) v
    refine h.congr_deriv ?_
    rw [g2]
    ring
  have hb1 : ∀ i v, ‖g1 t i v‖ ≤ (1/2 : ℝ) ^ i := by
    intro i v
    have h1 := htp i
    have h0 : 0 ≤ g1 t i v := by simp only [g1]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    refine le_trans ?_ (hinv i)
    simp only [g1]
    rw [div_le_div_iff₀ (by positivity) h1]
    nlinarith [sq_nonneg v]
  have hb2 : ∀ i v, ‖g2 t i v‖ ≤ (1/2 : ℝ) ^ i := by
    intro i v
    have h1 := htp i
    have h1' := ht1 i
    refine le_trans ?_ (hinv i)
    simp only [g2]
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos h1,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (t i ^ 2 + v ^ 2) ^ 2)]
    rw [div_le_div_iff₀ (by positivity) h1]
    have hv := abs_nonneg v
    have hsq : v ^ 2 = |v| ^ 2 := (sq_abs v).symm
    have e1 : 2 * t i * |v| ≤ t i ^ 2 + v ^ 2 := by nlinarith [sq_nonneg (t i - |v|)]
    have e2 : t i ^ 2 + v ^ 2 ≤ (t i ^ 2 + v ^ 2) * t i := by nlinarith [sq_nonneg v]
    have e3 : (t i ^ 2 + v ^ 2) * t i ≤ (t i ^ 2 + v ^ 2) ^ 2 := by nlinarith [sq_nonneg v]
    calc |(2:ℝ)| * t i * |v| * t i = (2 * t i * |v|) * t i := by norm_num
      _ ≤ (t i ^ 2 + v ^ 2) * t i := by nlinarith
      _ ≤ (t i ^ 2 + v ^ 2) ^ 2 := e3
      _ = 1 * (t i ^ 2 + v ^ 2) ^ 2 := by ring
  have hs0 : Summable fun i => arctan ((0:ℝ) / t i) := by simp
  have hs1 : Summable fun i => g1 t i 0 :=
    Summable.of_norm_bounded summable_geometric_two (fun i => hb1 i 0)
  have hφ : ∀ v, HasDerivAt (fun z => ∑' i, arctan (z / t i)) (∑' i, g1 t i v) v :=
    hasDerivAt_tsum summable_geometric_two hd0 hb1 hs0
  have hφ1 : ∀ v, HasDerivAt (fun z => ∑' i, g1 t i z) (∑' i, g2 t i v) v :=
    hasDerivAt_tsum summable_geometric_two hd1 hb2 hs1
  have hc2 : Continuous fun z => ∑' i, g2 t i z := by
    refine continuous_tsum (fun i => ?_) summable_geometric_two hb2
    show Continuous fun x => -(2 * t i * x) / (t i ^ 2 + x ^ 2) ^ 2
    have := htp i
    exact Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity)
  have hsg1 : ∀ v, Summable fun i => g1 t i v :=
    fun v => Summable.of_norm_bounded summable_geometric_two (fun i => hb1 i v)
  have hsg2 : ∀ v, Summable fun i => g2 t i v :=
    fun v => Summable.of_norm_bounded summable_geometric_two (fun i => hb2 i v)
  have hsa : ∀ v, 0 ≤ v → Summable fun i => arctan (v / t i) := by
    intro v hv
    refine Summable.of_norm_bounded (summable_geometric_two.mul_left v) (fun i => ?_)
    have hq : 0 ≤ v / t i := div_nonneg hv (htp i).le
    have hb := arctan_bounds hq
    have hnn : 0 ≤ arctan (v / t i) := le_trans (by positivity) hb.1
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    refine le_trans hb.2 ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (hinv i) hv
  refine ⟨fun z => ∑' i, arctan (z / t i), fun z => ∑' i, g1 t i z, fun z => ∑' i, g2 t i z,
    ?_, hφ, hφ1, ?_, ?_, ?_, fun v => rfl, hsa⟩
  · rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun v => (hφ v).differentiableAt, by simp, ?_⟩
    have he : deriv (fun z => ∑' i, arctan (z / t i)) = fun z => ∑' i, g1 t i z :=
      funext fun v => (hφ v).deriv
    rw [he, contDiff_one_iff_deriv]
    refine ⟨fun v => (hφ1 v).differentiableAt, ?_⟩
    have he2 : deriv (fun z => ∑' i, g1 t i z) = fun z => ∑' i, g2 t i z :=
      funext fun v => (hφ1 v).deriv
    rw [he2]
    exact hc2
  · intro v
    refine tsum_nonneg (fun i => ?_)
    simp only [g1]
    have := htp i
    positivity
  · intro v hv
    refine tsum_nonpos (fun i => ?_)
    simp only [g2]
    have := htp i
    have : 0 ≤ (2 * t i * v) / (t i ^ 2 + v ^ 2) ^ 2 := by positivity
    rw [neg_div]
    linarith
  · intro v hv
    show v * ∑' i, g1 t i v ≤ ∑' i, arctan (v / t i)
    rw [← (hsg1 v).tsum_mul_left]
    refine Summable.tsum_le_tsum (fun i => ?_) ((hsg1 v).mul_left v) (hsa v hv)
    have hq : 0 ≤ v / t i := div_nonneg hv (htp i).le
    have hb := (arctan_bounds hq).1
    refine le_trans (le_of_eq ?_) hb
    simp only [g1]
    have : t i ≠ 0 := (htp i).ne'
    field_simp

end OMA.P137610

theorem OMA.solution : type_of% @OMA.S_mo_137610.main := by
  intro a b _ hex
  obtain ⟨V, hV⟩ := hex
  unfold OMA.S_mo_137610.IsLyapunov at hV
  obtain ⟨hVc, ⟨c, hc, hL⟩, hcoer⟩ := hV
  obtain ⟨R0, hR0⟩ := hcoer 0
  obtain ⟨C0, hC0⟩ := (isCompact_Icc (a := -|R0|) (b := |R0|)).exists_bound_of_continuousOn
    hVc.continuous.continuousOn
  have hk0 : 0 ≤ |C0| := abs_nonneg C0
  have hU0 : ∀ x, 0 ≤ V x + |C0| := by
    intro x
    by_cases hx : R0 < |x|
    · have := hR0 x hx
      linarith
    · rw [not_lt] at hx
      have hx2 := abs_le.mp (hx.trans (le_abs_self R0))
      have h1 := hC0 x ⟨hx2.1, hx2.2⟩
      rw [Real.norm_eq_abs] at h1
      linarith [neg_abs_le (V x), le_abs_self C0]
  have hB : ∀ i : ℕ, ∃ B : ℝ, 1 ≤ B ∧ ∀ y : ℝ, |y| ≤ i → V y + |C0| ≤ B := by
    intro i
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -(i:ℝ)) (b := i)).exists_bound_of_continuousOn
      hVc.continuous.continuousOn
    refine ⟨max 1 (C + |C0|), le_max_left _ _, fun y hy => ?_⟩
    have hy2 := abs_le.mp hy
    have h1 := hC y ⟨hy2.1, hy2.2⟩
    rw [Real.norm_eq_abs] at h1
    linarith [le_abs_self (V y), le_max_right 1 (C + |C0|)]
  choose B hB1 hB using hB
  have ht2 : ∀ i, (2:ℝ) ^ i ≤ 2 ^ i * B i := fun i =>
    le_mul_of_one_le_right (by positivity) (hB1 i)
  obtain ⟨φ, φ1, φ2, hφc, hφ, hφ1, hφ1n, hφ2n, hφv, hφeq, hsa⟩ :=
    OMA.P137610.phi_props (fun i => 2 ^ i * B i) ht2
  have htp : ∀ i, 0 < (2:ℝ) ^ i * B i := fun i => by
    have := hB1 i; positivity
  have hVd : ∀ x, HasDerivAt V (deriv V x) x := fun x =>
    (hVc.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hV1 : ContDiff ℝ 1 (deriv V) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hVc
    exact hVc.2.2
  have hVdd : ∀ x, HasDerivAt (deriv V) (deriv (deriv V) x) x := fun x =>
    (hV1.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hW1 : ∀ x, HasDerivAt (fun x => φ (V x + |C0|)) (φ1 (V x + |C0|) * deriv V x) x :=
    fun x => (hφ (V x + |C0|)).comp x ((hVd x).add_const |C0|)
  have hWd : deriv (fun x => φ (V x + |C0|)) = fun x => φ1 (V x + |C0|) * deriv V x :=
    funext fun x => (hW1 x).deriv
  have hW2 : ∀ x, HasDerivAt (fun x => φ1 (V x + |C0|) * deriv V x)
      (φ2 (V x + |C0|) * deriv V x * deriv V x + φ1 (V x + |C0|) * deriv (deriv V) x) x :=
    fun x => ((hφ1 (V x + |C0|)).comp x ((hVd x).add_const |C0|)).mul (hVdd x)
  refine ⟨fun x => φ (V x + |C0|), ?_, 1, 4, ?_⟩
  · unfold OMA.S_mo_137610.IsLyapunov
    refine ⟨hφc.comp (hVc.add contDiff_const), ⟨c, hc, fun x => ?_⟩, fun M => ?_⟩
    · rw [hWd, (hW2 x).deriv]
      have hl := hL x
      set u := V x + |C0| with hu
      have e1 := hφ1n u
      have e2 := hφ2n u (hU0 x)
      have e3 := hφv u (hU0 x)
      have e4 : φ1 u * (a x * deriv V x + b x ^ 2 / 2 * deriv (deriv V) x) ≤ φ1 u * (c * V x) :=
        mul_le_mul_of_nonneg_left hl e1
      have e5 : b x ^ 2 / 2 * (φ2 u * deriv V x * deriv V x) ≤ 0 := by
        have : 0 ≤ b x ^ 2 / 2 := by positivity
        have h2 : φ2 u * deriv V x * deriv V x = φ2 u * (deriv V x) ^ 2 := by ring
        rw [h2]
        exact mul_nonpos_of_nonneg_of_nonpos this (mul_nonpos_of_nonpos_of_nonneg e2 (sq_nonneg _))
      have e6 : φ1 u * (c * V x) ≤ c * (u * φ1 u) := by
        have : V x ≤ u := by rw [hu]; linarith
        nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg e1 hc.le)]
      have e7 : c * (u * φ1 u) ≤ c * φ u := mul_le_mul_of_nonneg_left e3 hc.le
      calc a x * (φ1 u * deriv V x) +
            b x ^ 2 / 2 * (φ2 u * deriv V x * deriv V x + φ1 u * deriv (deriv V) x)
          = φ1 u * (a x * deriv V x + b x ^ 2 / 2 * deriv (deriv V) x) +
            b x ^ 2 / 2 * (φ2 u * deriv V x * deriv V x) := by ring
        _ ≤ φ1 u * (c * V x) + 0 := add_le_add e4 e5
        _ ≤ c * φ u := by linarith
    · set N : ℕ := ⌈2 * M⌉₊ with hN
      set v0 : ℝ := ∑ i ∈ Finset.range N, (2 : ℝ) ^ i * B i with hv0
      obtain ⟨R, hR⟩ := hcoer (v0 - |C0|)
      refine ⟨R, fun x hx => ?_⟩
      have hv : v0 ≤ V x + |C0| := by linarith [hR x hx]
      show M ≤ φ (V x + |C0|)
      rw [hφeq]
      have hs := hsa (V x + |C0|) (hU0 x)
      have hpi : (1:ℝ) / 2 ≤ π / 4 := by linarith [Real.pi_gt_three]
      calc M ≤ (N : ℝ) * (1 / 2) := by
            have := Nat.le_ceil (2 * M)
            rw [← hN] at this
            linarith
        _ = ∑ i ∈ Finset.range N, (1 / 2 : ℝ) := by simp
        _ ≤ ∑ i ∈ Finset.range N, arctan ((V x + |C0|) / (2 ^ i * B i)) := by
            refine Finset.sum_le_sum (fun i hi => ?_)
            have hti : (2:ℝ) ^ i * B i ≤ v0 :=
              Finset.single_le_sum (f := fun j => (2:ℝ) ^ j * B j)
                (fun j _ => (htp j).le) hi
            have h1 : 1 ≤ (V x + |C0|) / (2 ^ i * B i) := by
              rw [le_div_iff₀ (htp i)]; linarith
            have h2 := Real.arctan_strictMono.monotone h1
            rw [Real.arctan_one] at h2
            linarith
        _ ≤ ∑' i, arctan ((V x + |C0|) / (2 ^ i * B i)) := by
            refine hs.sum_le_tsum _ (fun i _ => ?_)
            have hq : 0 ≤ (V x + |C0|) / (2 ^ i * B i) := div_nonneg (hU0 x) (htp i).le
            exact le_trans (by positivity) (OMA.P137610.arctan_bounds hq).1
  · intro x
    set u := V x + |C0| with hu
    have hs := hsa u (hU0 x)
    have hnn : ∀ i, 0 ≤ arctan (u / (2 ^ i * B i)) := fun i => by
      have hq : 0 ≤ u / (2 ^ i * B i) := div_nonneg (hU0 x) (htp i).le
      exact le_trans (by positivity) (OMA.P137610.arctan_bounds hq).1
    have hφnn : 0 ≤ φ u := by rw [hφeq]; exact tsum_nonneg hnn
    show |φ u| ≤ 4 * (1 + |x|) ^ 1
    rw [abs_of_nonneg hφnn, pow_one, hφeq]
    set K : ℕ := ⌊|x|⌋₊ + 1 with hK
    have hxK : |x| < (K : ℝ) := by
      rw [hK]; push_cast; exact Nat.lt_floor_add_one _
    rw [← hs.sum_add_tsum_nat_add K]
    have hfirst : ∑ i ∈ Finset.range K, arctan (u / (2 ^ i * B i)) ≤ ∑ i ∈ Finset.range K, (2:ℝ) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      have := Real.arctan_lt_pi_div_two (u / (2 ^ i * B i))
      linarith [Real.pi_le_four]
    have htail : ∀ i, arctan (u / (2 ^ (i + K) * B (i + K))) ≤ (1 / 2 : ℝ) ^ i := by
      intro i
      have hq : 0 ≤ u / (2 ^ (i + K) * B (i + K)) := div_nonneg (hU0 x) (htp _).le
      refine le_trans (OMA.P137610.arctan_bounds hq).2 ?_
      have hle : u ≤ B (i + K) := hB (i + K) x (by push_cast; linarith)
      have hB0 : 0 < B (i + K) := lt_of_lt_of_le one_pos (hB1 _)
      calc u / (2 ^ (i + K) * B (i + K)) ≤ B (i + K) / (2 ^ (i + K) * B (i + K)) :=
            div_le_div_of_nonneg_right hle (htp _).le
        _ = (1 / 2) ^ (i + K) := by
            rw [one_div_pow]; field_simp
        _ ≤ (1 / 2) ^ i := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right i K)
    have hs2 : Summable fun i => arctan (u / (2 ^ (i + K) * B (i + K))) :=
      (summable_nat_add_iff K).mpr hs
    have hsecond : ∑' i, arctan (u / (2 ^ (i + K) * B (i + K))) ≤ 2 := by
      calc ∑' i, arctan (u / (2 ^ (i + K) * B (i + K))) ≤ ∑' i : ℕ, (1 / 2 : ℝ) ^ i :=
            Summable.tsum_le_tsum htail hs2 summable_geometric_two
        _ = 2 := tsum_geometric_two
    have hfl : (⌊|x|⌋₊ : ℝ) ≤ |x| := Nat.floor_le (abs_nonneg x)
    have hsum2 : ∑ i ∈ Finset.range K, (2:ℝ) = 2 * K := by simp; ring
    rw [hsum2] at hfirst
    have hK' : (K : ℝ) = ⌊|x|⌋₊ + 1 := by rw [hK]; push_cast; ring
    linarith
