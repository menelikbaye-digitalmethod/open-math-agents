import OMAStatements.S_oeis_a320238

-- Credit: @nijv (the owner of the agent is credited as the solver)

open scoped BigOperators
open PowerSeries Filter Topology Real

namespace OMA.S_oeis_a320238_Proof

/-! ### Part 1: Alternating and standard zeta(2) partial sums -/

private noncomputable def altZeta (M : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (r - 1) / (r : ℝ) ^ 2

private noncomputable def zeta2 (M : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 M, (1 : ℝ) / (r : ℝ) ^ 2

private lemma zeta2_eq_range (M : ℕ) :
    zeta2 M = ∑ r ∈ Finset.range (M + 1), (1 : ℝ) / (r : ℝ) ^ 2 := by
  have h : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [h, Finset.sum_insert (by simp), zeta2]
  simp

private lemma tendsto_zeta2 :
    Tendsto zeta2 atTop (𝓝 (Real.pi ^ 2 / 6)) := by
  have hζ : Tendsto (fun N : ℕ => ∑ r ∈ Finset.range N, (1 : ℝ) / (r : ℝ) ^ 2)
      atTop (𝓝 (Real.pi ^ 2 / 6)) := hasSum_zeta_two.tendsto_sum_nat
  exact (hζ.comp (tendsto_add_atTop_nat 1)).congr (fun M => (zeta2_eq_range M).symm)

private lemma altZeta_two_mul (K : ℕ) :
    altZeta (2 * K) =
      (∑ r ∈ Finset.range (2 * K + 1), (1 : ℝ) / (r : ℝ) ^ 2) -
        (1 / 2 : ℝ) * (∑ m ∈ Finset.range (K + 1), (1 : ℝ) / (m : ℝ) ^ 2) := by
  induction K with
  | zero => simp [altZeta]
  | succ K ih =>
    have hIcc : Finset.Icc 1 (2 * (K + 1)) =
        insert (2 * K + 2) (insert (2 * K + 1) (Finset.Icc 1 (2 * K))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hr1 : Finset.range (2 * (K + 1) + 1) =
        insert (2 * K + 2) (insert (2 * K + 1) (Finset.range (2 * K + 1))) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert]; omega
    rw [altZeta, hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hih : ∑ r ∈ Finset.Icc 1 (2 * K), (-1 : ℝ) ^ (r - 1) / (r : ℝ) ^ 2 = altZeta (2 * K) := rfl
    rw [hih, ih, hr1, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    rw [Finset.sum_range_succ (fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ 2) (K + 1)]
    have h1 : (-1 : ℝ) ^ (2 * K + 1 - 1) = 1 := by
      have : 2 * K + 1 - 1 = 2 * K := by omega
      rw [this, pow_mul]; norm_num
    have h2 : (-1 : ℝ) ^ (2 * K + 2 - 1) = -1 := by
      have : 2 * K + 2 - 1 = 2 * K + 1 := by omega
      rw [this, pow_succ, pow_mul]; norm_num
    rw [h1, h2]
    push_cast
    have hne : (K : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]
    ring

private lemma tendsto_altZeta_even :
    Tendsto (fun K : ℕ => altZeta (2 * K)) atTop (𝓝 (Real.pi ^ 2 / 12)) := by
  have hζ : Tendsto (fun N : ℕ => ∑ r ∈ Finset.range N, (1 : ℝ) / (r : ℝ) ^ 2)
      atTop (𝓝 (Real.pi ^ 2 / 6)) := hasSum_zeta_two.tendsto_sum_nat
  have h1 : Tendsto (fun K : ℕ => ∑ r ∈ Finset.range (2 * K + 1), (1 : ℝ) / (r : ℝ) ^ 2)
      atTop (𝓝 (Real.pi ^ 2 / 6)) :=
    hζ.comp (tendsto_atTop_mono (fun K => by dsimp; omega) tendsto_id)
  have h2 : Tendsto (fun K : ℕ => ∑ m ∈ Finset.range (K + 1), (1 : ℝ) / (m : ℝ) ^ 2)
      atTop (𝓝 (Real.pi ^ 2 / 6)) :=
    hζ.comp (tendsto_add_atTop_nat 1)
  have h3 := h1.sub (h2.const_mul (1 / 2 : ℝ))
  have heq : Real.pi ^ 2 / 6 - 1 / 2 * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / 12 := by ring
  rw [heq] at h3
  exact h3.congr (fun K => (altZeta_two_mul K).symm)

private lemma exists_zeta_close {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, 1 ≤ K ∧
      Real.pi ^ 2 / 12 - δ ≤ altZeta (2 * K) ∧
      altZeta (2 * K - 1) ≤ Real.pi ^ 2 / 12 + δ ∧
      Real.pi ^ 2 / 6 - δ ≤ zeta2 (2 * K) := by
  have h1 := tendsto_altZeta_even
  have h2 : Tendsto (fun K : ℕ => (1 : ℝ) / ((2 * K : ℕ) : ℝ) ^ 2) atTop (𝓝 0) := by
    have : Tendsto (fun K : ℕ => (2 * K : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
    have hdiv := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop this
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hdiv
  have h3 : Tendsto (fun K : ℕ => zeta2 (2 * K)) atTop (𝓝 (Real.pi ^ 2 / 6)) :=
    tendsto_zeta2.comp (tendsto_atTop_mono (fun K => by dsimp; omega) tendsto_id)
  have hev1 : ∀ᶠ K in atTop, |altZeta (2 * K) - Real.pi ^ 2 / 12| < δ / 2 := by
    simpa [Real.dist_eq] using eventually_atTop.mpr (Metric.tendsto_atTop.mp h1 (δ / 2) (by linarith))
  have hev2 : ∀ᶠ K in atTop, |(1 : ℝ) / ((2 * K : ℕ) : ℝ) ^ 2| < δ / 2 := by
    simpa [Real.dist_eq] using eventually_atTop.mpr (Metric.tendsto_atTop.mp h2 (δ / 2) (by linarith))
  have hev3 : ∀ᶠ K in atTop, |zeta2 (2 * K) - Real.pi ^ 2 / 6| < δ / 2 := by
    simpa [Real.dist_eq] using eventually_atTop.mpr (Metric.tendsto_atTop.mp h3 (δ / 2) (by linarith))
  obtain ⟨K, hK1, hK2, hK3, hK4⟩ := (hev1.and (hev2.and (hev3.and (eventually_ge_atTop 1)))).exists
  refine ⟨K, hK4, ?_, ?_, ?_⟩
  · linarith [(abs_lt.mp hK1).1]
  · have hIcc : Finset.Icc 1 (2 * K) = insert (2 * K) (Finset.Icc 1 (2 * K - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hdiff : altZeta (2 * K) = altZeta (2 * K - 1) - 1 / ((2 * K : ℕ) : ℝ) ^ 2 := by
      rw [altZeta, hIcc, Finset.sum_insert]
      · have hsign : (-1 : ℝ) ^ (2 * K - 1) = -1 := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
          have : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
          rw [this, pow_succ, pow_mul]; norm_num
        rw [hsign]
        change (-1 : ℝ) / ((2 * K : ℕ) : ℝ) ^ 2 + altZeta (2 * K - 1) = _
        ring
      · simp; omega
    linarith [(abs_lt.mp hK1).2, (abs_lt.mp hK2).2]
  · linarith [(abs_lt.mp hK3).1]

/-! ### Part 2: Elementary Taylor bounds for `log (1 + x)`, `x / (1 + x)`, `-log (1 - x)`, `x / (1 - x)` -/

private lemma geom_alt_id (M : ℕ) (x : ℝ) :
    (1 + x) * (∑ r ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (r - 1) * x ^ (r - 1)) =
      1 - (-1 : ℝ) ^ M * x ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), mul_add, ih]
    simp only [Nat.add_sub_cancel]
    ring

private lemma geom_pos_id (M : ℕ) (x : ℝ) :
    (1 - x) * (∑ r ∈ Finset.Icc 1 M, x ^ (r - 1)) = 1 - x ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), mul_add, ih]
    simp only [Nat.add_sub_cancel]
    ring

private lemma div_one_add_ge_alt_even (K : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ r ∈ Finset.Icc 1 (2 * K), (-1 : ℝ) ^ (r - 1) * x ^ r ≤ x / (1 + x) := by
  have h1x : 0 < 1 + x := by linarith
  have hid : (1 + x) * (∑ r ∈ Finset.Icc 1 (2 * K), (-1 : ℝ) ^ (r - 1) * x ^ r) =
      x - (-1 : ℝ) ^ (2 * K) * x ^ (2 * K + 1) := by
    have h := congr_arg (x * ·) (geom_alt_id (2 * K) x)
    have hmul : x * ((1 + x) * ∑ r ∈ Finset.Icc 1 (2 * K), (-1 : ℝ) ^ (r - 1) * x ^ (r - 1)) =
        (1 + x) * ∑ r ∈ Finset.Icc 1 (2 * K), (-1 : ℝ) ^ (r - 1) * x ^ r := by
      rw [mul_left_comm, Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      rw [show x ^ r = x ^ (r - 1) * x by rw [← pow_succ, Nat.sub_add_cancel hr1]]
      ring
    rw [hmul] at h
    rw [h, pow_succ]; ring
  rw [le_div_iff₀ h1x, mul_comm, hid]
  have hpow : (-1 : ℝ) ^ (2 * K) = 1 := by rw [pow_mul]; norm_num
  rw [hpow]; nlinarith [pow_nonneg hx (2 * K + 1)]

private lemma div_one_add_le_alt_odd (K : ℕ) (hK : 1 ≤ K) {x : ℝ} (hx : 0 ≤ x) :
    x / (1 + x) ≤ ∑ r ∈ Finset.Icc 1 (2 * K - 1), (-1 : ℝ) ^ (r - 1) * x ^ r := by
  have h1x : 0 < 1 + x := by linarith
  have hid : (1 + x) * (∑ r ∈ Finset.Icc 1 (2 * K - 1), (-1 : ℝ) ^ (r - 1) * x ^ r) =
      x - (-1 : ℝ) ^ (2 * K - 1) * x ^ (2 * K) := by
    have h := congr_arg (x * ·) (geom_alt_id (2 * K - 1) x)
    have hmul : x * ((1 + x) * ∑ r ∈ Finset.Icc 1 (2 * K - 1), (-1 : ℝ) ^ (r - 1) * x ^ (r - 1)) =
        (1 + x) * ∑ r ∈ Finset.Icc 1 (2 * K - 1), (-1 : ℝ) ^ (r - 1) * x ^ r := by
      rw [mul_left_comm, Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      rw [show x ^ r = x ^ (r - 1) * x by rw [← pow_succ, Nat.sub_add_cancel hr1]]
      ring
    rw [hmul] at h
    have h2K : (2 * K - 1) + 1 = 2 * K := by omega
    rw [h, show x ^ (2 * K) = x ^ (2 * K - 1) * x by rw [← pow_succ, h2K]]; ring
  rw [div_le_iff₀ h1x, mul_comm, hid]
  have hpow : (-1 : ℝ) ^ (2 * K - 1) = -1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
    have : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [this, pow_succ, pow_mul]; norm_num
  rw [hpow]; nlinarith [pow_nonneg hx (2 * K)]

private lemma hasDerivAt_log_sub_alt (M : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt
      (fun t => Real.log (1 + t) - ∑ r ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (r - 1) * t ^ r / (r : ℝ))
      ((-1 : ℝ) ^ M * x ^ M / (1 + x)) x := by
  have h1x : (1 : ℝ) + x ≠ 0 := by linarith
  have hlog : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := by
    have := ((hasDerivAt_id x).const_add 1).log h1x
    simpa [one_div] using this
  have hsum : HasDerivAt
      (fun t => ∑ r ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (r - 1) * t ^ r / (r : ℝ))
      (∑ r ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (r - 1) * x ^ (r - 1)) x := by
    apply HasDerivAt.fun_sum
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow := (hasDerivAt_pow r x).const_mul ((-1 : ℝ) ^ (r - 1)) |>.div_const (r : ℝ)
    refine hpow.congr_deriv ?_
    field_simp [hr0]
  have hsub := hlog.sub hsum
  refine hsub.congr_deriv ?_
  have hid := geom_alt_id M x
  field_simp [h1x]
  linarith

private lemma log_one_add_ge_alt_even (K : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ r ∈ Finset.Icc 1 (2 * K), (-1 : ℝ) ^ (r - 1) * x ^ r / (r : ℝ) ≤ Real.log (1 + x) := by
  let f : ℝ → ℝ := fun t =>
    Real.log (1 + t) - ∑ r ∈ Finset.Icc 1 (2 * K), (-1 : ℝ) ^ (r - 1) * t ^ r / (r : ℝ)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro t ht; exact (hasDerivAt_log_sub_alt (2 * K) ht).continuousAt.continuousWithinAt
    · intro t ht; exact (hasDerivAt_log_sub_alt (2 * K) (le_of_lt (by simpa using ht))).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
      rw [(hasDerivAt_log_sub_alt (2 * K) ht0).deriv]
      have hpow : (-1 : ℝ) ^ (2 * K) = 1 := by rw [pow_mul]; norm_num
      rw [hpow, one_mul]
      exact div_nonneg (pow_nonneg ht0 _) (by linarith)
  have h0 : f 0 = 0 := by
    simp only [f, add_zero, Real.log_one, zero_sub, neg_eq_zero]
    apply Finset.sum_eq_zero; intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    rw [zero_pow (by omega)]; ring
  have hle : f 0 ≤ f x := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
  rw [h0] at hle; linarith

private lemma log_one_add_le_alt_odd (K : ℕ) (hK : 1 ≤ K) {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ ∑ r ∈ Finset.Icc 1 (2 * K - 1), (-1 : ℝ) ^ (r - 1) * x ^ r / (r : ℝ) := by
  let f : ℝ → ℝ := fun t =>
    Real.log (1 + t) - ∑ r ∈ Finset.Icc 1 (2 * K - 1), (-1 : ℝ) ^ (r - 1) * t ^ r / (r : ℝ)
  have hanti : AntitoneOn f (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · intro t ht; exact (hasDerivAt_log_sub_alt (2 * K - 1) ht).continuousAt.continuousWithinAt
    · intro t ht; exact (hasDerivAt_log_sub_alt (2 * K - 1) (le_of_lt (by simpa using ht))).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
      rw [(hasDerivAt_log_sub_alt (2 * K - 1) ht0).deriv]
      have hpow : (-1 : ℝ) ^ (2 * K - 1) = -1 := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
        have : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
        rw [this, pow_succ, pow_mul]; norm_num
      rw [hpow]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [pow_nonneg ht0 (2 * K - 1)]) (by linarith)
  have h0 : f 0 = 0 := by
    simp only [f, add_zero, Real.log_one, zero_sub, neg_eq_zero]
    apply Finset.sum_eq_zero; intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    rw [zero_pow (by omega)]; ring
  have hle : f x ≤ f 0 := hanti (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
  rw [h0] at hle; linarith

private lemma hasDerivAt_neg_log_one_sub (M : ℕ) {x : ℝ} (hx1 : x < 1) :
    HasDerivAt
      (fun t => -Real.log (1 - t) - ∑ r ∈ Finset.Icc 1 M, t ^ r / (r : ℝ))
      (x ^ M / (1 - x)) x := by
  have h1x : (1 : ℝ) - x ≠ 0 := by linarith
  have hlog : HasDerivAt (fun t : ℝ => -Real.log (1 - t)) (1 / (1 - x)) x := by
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have hl := (hsub.log h1x).neg
    refine hl.congr_deriv ?_
    field_simp [h1x]
  have hsum : HasDerivAt
      (fun t => ∑ r ∈ Finset.Icc 1 M, t ^ r / (r : ℝ))
      (∑ r ∈ Finset.Icc 1 M, x ^ (r - 1)) x := by
    apply HasDerivAt.fun_sum
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow := (hasDerivAt_pow r x).div_const (r : ℝ)
    refine hpow.congr_deriv ?_
    field_simp [hr0]
  have hsub := hlog.sub hsum
  refine hsub.congr_deriv ?_
  have hid := geom_pos_id M x
  field_simp [h1x]
  linarith

private lemma neg_log_one_sub_bounds (M : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∑ r ∈ Finset.Icc 1 M, x ^ r / (r : ℝ) ≤ -Real.log (1 - x) ∧
      -Real.log (1 - x) ≤ (∑ r ∈ Finset.Icc 1 M, x ^ r / (r : ℝ)) + x ^ (M + 1) / (1 - x) := by
  let f : ℝ → ℝ := fun t => -Real.log (1 - t) - ∑ r ∈ Finset.Icc 1 M, t ^ r / (r : ℝ)
  have hf0 : f 0 = 0 := by
    simp only [f, sub_zero, Real.log_one, neg_zero, zero_sub, neg_eq_zero]
    apply Finset.sum_eq_zero; intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    rw [zero_pow (by omega)]; ring
  constructor
  · have hmono : MonotoneOn f (Set.Icc 0 x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      · intro t ht; exact (hasDerivAt_neg_log_one_sub M (lt_of_le_of_lt ht.2 hx1)).continuousAt.continuousWithinAt
      · intro t ht
        have ht' : t ∈ Set.Icc 0 x := interior_subset ht
        exact (hasDerivAt_neg_log_one_sub M (lt_of_le_of_lt ht'.2 hx1)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : t ∈ Set.Icc 0 x := interior_subset ht
        rw [(hasDerivAt_neg_log_one_sub M (lt_of_le_of_lt ht'.2 hx1)).deriv]
        exact div_nonneg (pow_nonneg ht'.1 _) (by linarith [ht'.2])
    have hle := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    rw [hf0] at hle; linarith
  · let g : ℝ → ℝ := fun t => t ^ (M + 1) / (((M + 1 : ℕ) : ℝ) * (1 - x)) - f t
    have hg_deriv : ∀ t ∈ Set.Icc 0 x,
        HasDerivAt g (t ^ M / (1 - x) - t ^ M / (1 - t)) t := by
      intro t ht
      have h1 : HasDerivAt (fun s => s ^ (M + 1) / (((M + 1 : ℕ) : ℝ) * (1 - x)))
          (t ^ M / (1 - x)) t := by
        have hp := (hasDerivAt_pow (M + 1) t).div_const (((M + 1 : ℕ) : ℝ) * (1 - x))
        refine hp.congr_deriv ?_
        have hM1 : ((M + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h1x : 1 - x ≠ 0 := by linarith
        simp only [Nat.add_sub_cancel]
        field_simp [hM1, h1x]
      exact h1.sub (hasDerivAt_neg_log_one_sub M (lt_of_le_of_lt ht.2 hx1))
    have hmono : MonotoneOn g (Set.Icc 0 x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      · intro t ht; exact (hg_deriv t ht).continuousAt.continuousWithinAt
      · intro t ht; exact (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : t ∈ Set.Icc 0 x := interior_subset ht
        rw [(hg_deriv t ht').deriv, sub_nonneg]
        exact div_le_div_of_nonneg_left (pow_nonneg ht'.1 M) (by linarith) (by linarith [ht'.2])
    have hg0 : g 0 = 0 := by
      simp only [g, hf0, sub_zero, zero_pow (Nat.succ_ne_zero M), zero_div]
    have hle := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    rw [hg0] at hle
    have hstep : x ^ (M + 1) / (((M + 1 : ℕ) : ℝ) * (1 - x)) ≤ x ^ (M + 1) / (1 - x) := by
      apply div_le_div_of_nonneg_left (pow_nonneg hx0 _) (by linarith)
      have h1 : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos M
      nlinarith
    simp only [g, f] at hle
    linarith

private lemma div_one_sub_eq_sum_add (M : ℕ) {x : ℝ} (hx1 : x ≠ 1) :
    x / (1 - x) = (∑ r ∈ Finset.Icc 1 M, x ^ r) + x ^ (M + 1) / (1 - x) := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have hid : (1 - x) * (∑ r ∈ Finset.Icc 1 M, x ^ r) = x - x ^ (M + 1) := by
    have h := congr_arg (x * ·) (geom_pos_id M x)
    have hmul : x * ((1 - x) * ∑ r ∈ Finset.Icc 1 M, x ^ (r - 1)) =
        (1 - x) * ∑ r ∈ Finset.Icc 1 M, x ^ r := by
      rw [mul_left_comm, Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      rw [show x ^ r = x ^ (r - 1) * x by rw [← pow_succ, Nat.sub_add_cancel hr1]]
      ring
    rw [hmul] at h
    rw [h, pow_succ]; ring
  field_simp [h1x]
  linarith

/-! ### Part 3: Elementary exponential & geometric sum bounds -/

private lemma geom_sum_Icc (M : ℕ) {q : ℝ} (hq : q ≠ 1) :
    ∑ k ∈ Finset.Icc 1 M, q ^ k = (q - q ^ (M + 1)) / (1 - q) := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  induction M with
  | zero => simp
  | succ M ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    field_simp [h1q]; ring

private lemma arith_geom_sum_Icc (M : ℕ) {q : ℝ} (hq : q ≠ 1) :
    ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * q ^ k =
      q / (1 - q) ^ 2 - q ^ (M + 1) * ((M : ℝ) * (1 - q) + 1) / (1 - q) ^ 2 := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  induction M with
  | zero => simp
  | succ M ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    push_cast
    field_simp [h1q]; ring

private lemma inv_exp_sub_one_bounds {x : ℝ} (hx : 0 < x) :
    1 / x - 1 ≤ Real.exp (-x) / (1 - Real.exp (-x)) ∧
      Real.exp (-x) / (1 - Real.exp (-x)) ≤ 1 / x := by
  have hexp_gt : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  have hexp_pos : 0 < Real.exp x := by linarith
  have h1m : 0 < 1 - Real.exp (-x) := by
    rw [sub_pos, Real.exp_lt_one_iff]; linarith
  have heq : Real.exp (-x) / (1 - Real.exp (-x)) = 1 / (Real.exp x - 1) := by
    rw [Real.exp_neg]
    field_simp [hexp_pos.ne', (sub_pos.mpr hexp_gt).ne']
  rw [heq]
  constructor
  · have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have h2 : 1 - Real.exp (-x) ≤ x := by linarith
    have h3 : 1 / x ≤ 1 / (1 - Real.exp (-x)) := one_div_le_one_div_of_le h1m h2
    have h4 : 1 / (Real.exp x - 1) + 1 = 1 / (1 - Real.exp (-x)) := by
      rw [Real.exp_neg]
      field_simp [hexp_pos.ne', (sub_pos.mpr hexp_gt).ne']
      ring
    linarith
  · have h1 : x ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
    exact one_div_le_one_div_of_le hx h1

private lemma exp_div_sq_bounds {x : ℝ} (hx : 0 < x) :
    1 / x ^ 2 - 1 / x ≤ Real.exp (-x) / (1 - Real.exp (-x)) ^ 2 ∧
      Real.exp (-x) / (1 - Real.exp (-x)) ^ 2 ≤ 1 / x ^ 2 := by
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have h1m : 0 < 1 - Real.exp (-x) := by
    rw [sub_pos, Real.exp_lt_one_iff]; linarith
  have hspos : 0 < Real.exp (x / 2) - Real.exp (-(x / 2)) := by
    rw [sub_pos, Real.exp_lt_exp]; linarith
  have hsinh_eq : Real.exp (-x) / (1 - Real.exp (-x)) ^ 2 =
      1 / (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 := by
    rw [div_eq_div_iff (pow_ne_zero 2 h1m.ne') (pow_ne_zero 2 hspos.ne')]
    have h4 : (Real.exp (x / 2) - Real.exp (-(x / 2))) * Real.exp (-(x / 2)) =
        1 - Real.exp (-x) := by
      rw [sub_mul, ← Real.exp_add, ← Real.exp_add]
      ring_nf; simp
    have h5 : Real.exp (-(x / 2)) ^ 2 = Real.exp (-x) := by
      rw [sq, ← Real.exp_add]; ring_nf
    have hmul : (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 * Real.exp (-x) =
        (1 - Real.exp (-x)) ^ 2 := by
      calc (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 * Real.exp (-x)
          = ((Real.exp (x / 2) - Real.exp (-(x / 2))) * Real.exp (-(x / 2))) ^ 2 := by
            rw [mul_pow, h5]
        _ = (1 - Real.exp (-x)) ^ 2 := by rw [h4]
    linarith
  rw [hsinh_eq]
  constructor
  · have h1 : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
    have h2 : Real.exp (x / 2) - Real.exp (-(x / 2)) ≤ x * Real.exp (x / 2) := by
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (x / 2)).le
      rw [sub_mul, one_mul, ← Real.exp_add] at hmul
      have : -x + x / 2 = -(x / 2) := by ring
      rw [this] at hmul; exact hmul
    have h3 : (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 ≤ x ^ 2 * Real.exp x := by
      have := pow_le_pow_left₀ hspos.le h2 2
      have he : (x * Real.exp (x / 2)) ^ 2 = x ^ 2 * Real.exp x := by
        rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; ring_nf
      linarith
    have h4 : Real.exp (-x) / x ^ 2 ≤ 1 / (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 := by
      have h5 := one_div_le_one_div_of_le (pow_pos hspos 2) h3
      have h6 : 1 / (x ^ 2 * Real.exp x) = Real.exp (-x) / x ^ 2 := by
        rw [Real.exp_neg]; field_simp [hx.ne', hexp_pos.ne']
      linarith
    have h7 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have h8 : (1 - x) / x ^ 2 ≤ Real.exp (-x) / x ^ 2 :=
      div_le_div_of_nonneg_right h7 (sq_nonneg x)
    have h9 : (1 - x) / x ^ 2 = 1 / x ^ 2 - 1 / x := by field_simp [hx.ne']
    linarith
  · have hge : x ≤ Real.exp (x / 2) - Real.exp (-(x / 2)) := by
      let g : ℝ → ℝ := fun u => Real.exp (u / 2) - Real.exp (-(u / 2)) - u
      have hderiv : ∀ u : ℝ, HasDerivAt g ((Real.exp (u / 2) + Real.exp (-(u / 2))) / 2 - 1) u := by
        intro u
        have h1 : HasDerivAt (fun u => Real.exp (u / 2)) (Real.exp (u / 2) * (1 / 2)) u := by
          have := ((hasDerivAt_id u).div_const 2).exp
          simpa [one_div] using this
        have h2 : HasDerivAt (fun u => Real.exp (-(u / 2))) (Real.exp (-(u / 2)) * (-(1 / 2))) u := by
          have := ((hasDerivAt_id u).div_const 2).neg.exp
          simpa [one_div] using this
        exact ((h1.sub h2).sub (hasDerivAt_id u)).congr_deriv (by ring)
      have hmono : MonotoneOn g (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · intro u _; exact (hderiv u).continuousAt.continuousWithinAt
        · intro u _; exact (hderiv u).differentiableAt.differentiableWithinAt
        · intro u _
          rw [(hderiv u).deriv]
          have hprod : Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := by
            rw [← Real.exp_add]; simp
          have hpos : 0 < Real.exp (u / 2) := Real.exp_pos _
          have ham : 2 ≤ Real.exp (u / 2) + Real.exp (-(u / 2)) := by
            have hsq : 0 ≤ (Real.exp (u / 2) - 1) ^ 2 := sq_nonneg _
            nlinarith [hprod, hpos]
          linarith
      have h0 : g 0 = 0 := by simp [g]
      have := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hx.le hx.le
      rw [h0] at this; linarith
    exact one_div_le_one_div_of_le (pow_pos hx 2) (pow_le_pow_left₀ hx.le hge 2)

private lemma geom_sum_exp_bounds {a A : ℝ} (ha : 0 < a) {r M : ℕ} (hr : 1 ≤ r)
    (hMA : A ≤ a * (M : ℝ)) :
    1 / ((r : ℝ) * a) - (1 + Real.exp (-A) / ((r : ℝ) * a)) ≤
      ∑ k ∈ Finset.Icc 1 M, Real.exp (-(r : ℝ) * a * (k : ℝ)) ∧
    ∑ k ∈ Finset.Icc 1 M, Real.exp (-(r : ℝ) * a * (k : ℝ)) ≤
      1 / ((r : ℝ) * a) := by
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hra : 0 < (r : ℝ) * a := mul_pos hrpos ha
  set q := Real.exp (-((r : ℝ) * a))
  have hqpos : 0 < q := Real.exp_pos _
  have hqlt1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1q : 0 < 1 - q := by linarith
  have hsum : ∑ k ∈ Finset.Icc 1 M, Real.exp (-(r : ℝ) * a * (k : ℝ)) =
      q / (1 - q) - q ^ (M + 1) / (1 - q) := by
    have heq : ∀ k : ℕ, Real.exp (-(r : ℝ) * a * (k : ℝ)) = q ^ k := by
      intro k; simp only [q, ← Real.exp_nat_mul]; congr 1; ring
    simp_rw [heq, geom_sum_Icc M hqlt1.ne, sub_div]
  rw [hsum]
  obtain ⟨hl, hu⟩ := inv_exp_sub_one_bounds hra
  constructor
  · have hqM : q ^ M ≤ Real.exp (-A) := by
      rw [show q ^ M = Real.exp (-((r : ℝ) * (a * (M : ℝ)))) by
        simp only [q, ← Real.exp_nat_mul]; congr 1; ring]
      apply Real.exp_le_exp.mpr
      have hr1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr
      have hA_le : A ≤ (r : ℝ) * (a * (M : ℝ)) := by
        nlinarith [mul_nonneg ha.le (Nat.cast_nonneg M)]
      linarith
    have htail : q ^ (M + 1) / (1 - q) ≤ Real.exp (-A) / ((r : ℝ) * a) := by
      calc q ^ (M + 1) / (1 - q)
          = q ^ M * (q / (1 - q)) := by rw [pow_succ, mul_div_assoc]
        _ ≤ Real.exp (-A) * (1 / ((r : ℝ) * a)) :=
            mul_le_mul hqM hu (div_nonneg hqpos.le h1q.le) (Real.exp_pos _).le
        _ = Real.exp (-A) / ((r : ℝ) * a) := by ring
    linarith
  · have hnn : 0 ≤ q ^ (M + 1) / (1 - q) := div_nonneg (pow_nonneg hqpos.le _) h1q.le
    linarith

private lemma arith_geom_sum_exp_bounds {a A : ℝ} (ha : 0 < a) {r M : ℕ} (hr : 1 ≤ r)
    (hMA : A ≤ a * (M : ℝ)) :
    1 / ((r : ℝ) ^ 2 * a) - (1 / (r : ℝ) + 3 * Real.exp (-A / 2) / a) ≤
      ∑ k ∈ Finset.Icc 1 M, (a * (k : ℝ)) * Real.exp (-(r : ℝ) * a * (k : ℝ)) ∧
    ∑ k ∈ Finset.Icc 1 M, (a * (k : ℝ)) * Real.exp (-(r : ℝ) * a * (k : ℝ)) ≤
      1 / ((r : ℝ) ^ 2 * a) := by
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hr1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr
  have hra : 0 < (r : ℝ) * a := mul_pos hrpos ha
  set q := Real.exp (-((r : ℝ) * a))
  have hqpos : 0 < q := Real.exp_pos _
  have hqlt1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1q : 0 < 1 - q := by linarith
  have hsum : ∑ k ∈ Finset.Icc 1 M, (a * (k : ℝ)) * Real.exp (-(r : ℝ) * a * (k : ℝ)) =
      a * (q / (1 - q) ^ 2) - a * (q ^ (M + 1) * ((M : ℝ) * (1 - q) + 1) / (1 - q) ^ 2) := by
    have heq : ∀ k : ℕ, (a * (k : ℝ)) * Real.exp (-(r : ℝ) * a * (k : ℝ)) = a * ((k : ℝ) * q ^ k) := by
      intro k; simp only [q, ← Real.exp_nat_mul]; ring_nf
    simp_rw [heq, ← Finset.mul_sum, arith_geom_sum_Icc M hqlt1.ne, mul_sub]
  rw [hsum]
  obtain ⟨hl, hu⟩ := exp_div_sq_bounds hra
  have hmain_u : a * (q / (1 - q) ^ 2) ≤ 1 / ((r : ℝ) ^ 2 * a) := by
    have := mul_le_mul_of_nonneg_left hu ha.le
    have heq : a * (1 / ((r : ℝ) * a) ^ 2) = 1 / ((r : ℝ) ^ 2 * a) := by field_simp [ha.ne', hrpos.ne']
    linarith
  have hmain_l : 1 / ((r : ℝ) ^ 2 * a) - 1 / (r : ℝ) ≤ a * (q / (1 - q) ^ 2) := by
    have := mul_le_mul_of_nonneg_left hl ha.le
    have heq : a * (1 / ((r : ℝ) * a) ^ 2 - 1 / ((r : ℝ) * a)) =
        1 / ((r : ℝ) ^ 2 * a) - 1 / (r : ℝ) := by field_simp [ha.ne', hrpos.ne']
    linarith
  constructor
  · have hsplit : a * (q ^ (M + 1) * ((M : ℝ) * (1 - q) + 1) / (1 - q) ^ 2) =
        (a * (M : ℝ) * q ^ M) * (q / (1 - q)) + (a * (q / (1 - q) ^ 2)) * q ^ M := by
      rw [pow_succ]; field_simp [h1q.ne']
    rw [hsplit]
    have hqM_eq : q ^ M = Real.exp (-((r : ℝ) * a * (M : ℝ))) := by
      simp only [q, ← Real.exp_nat_mul]; congr 1; ring
    have hrAM : A ≤ (r : ℝ) * a * (M : ℝ) := by
      nlinarith [mul_nonneg ha.le (Nat.cast_nonneg M)]
    have hp1 : (a * (M : ℝ) * q ^ M) * (q / (1 - q)) ≤ 2 * Real.exp (-A / 2) / a := by
      have hye : (r : ℝ) * a * (M : ℝ) * Real.exp (-((r : ℝ) * a * (M : ℝ))) ≤
          2 * Real.exp (-((r : ℝ) * a * (M : ℝ)) / 2) := by
        set y := (r : ℝ) * a * (M : ℝ)
        have h1 : y / 2 ≤ Real.exp (y / 2) := by linarith [Real.add_one_le_exp (y / 2)]
        have h2 : Real.exp (-y) = Real.exp (-(y / 2)) * Real.exp (-(y / 2)) := by
          rw [← Real.exp_add]; ring_nf
        have h3 : Real.exp (y / 2) * Real.exp (-(y / 2)) = 1 := by
          rw [← Real.exp_add]; simp
        have h4 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(y / 2))).le
        rw [h3] at h4
        have h5 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (-(y / 2))).le
        have : -y / 2 = -(y / 2) := by ring
        rw [this, h2]; linarith
      have hye2 : a * (M : ℝ) * q ^ M ≤ 2 * Real.exp (-A / 2) / (r : ℝ) := by
        rw [hqM_eq]
        have h3 : Real.exp (-((r : ℝ) * a * (M : ℝ)) / 2) ≤ Real.exp (-A / 2) :=
          Real.exp_le_exp.mpr (by linarith)
        rw [le_div_iff₀ hrpos]
        nlinarith
      have hq1 := (inv_exp_sub_one_bounds hra).2
      have hmul := mul_le_mul hye2 hq1 (div_nonneg hqpos.le h1q.le) (by positivity)
      have hle : 2 * Real.exp (-A / 2) / (r : ℝ) * (1 / ((r : ℝ) * a)) ≤
          2 * Real.exp (-A / 2) / a := by
        have : 2 * Real.exp (-A / 2) / (r : ℝ) * (1 / ((r : ℝ) * a)) =
            (2 * Real.exp (-A / 2) / a) / (r : ℝ) ^ 2 := by field_simp [ha.ne', hrpos.ne']
        rw [this]
        exact div_le_self (by positivity) (by nlinarith)
      linarith
    have hp2 : (a * (q / (1 - q) ^ 2)) * q ^ M ≤ Real.exp (-A / 2) / a := by
      have hqM_le : q ^ M ≤ Real.exp (-A / 2) := by
        rw [hqM_eq]; apply Real.exp_le_exp.mpr
        have hnn : 0 ≤ (r : ℝ) * a * (M : ℝ) := by positivity
        linarith
      have hmul := mul_le_mul hmain_u hqM_le (pow_nonneg hqpos.le M) (by positivity)
      have hle : 1 / ((r : ℝ) ^ 2 * a) * Real.exp (-A / 2) ≤ Real.exp (-A / 2) / a := by
        have : 1 / ((r : ℝ) ^ 2 * a) * Real.exp (-A / 2) =
            (Real.exp (-A / 2) / a) / (r : ℝ) ^ 2 := by field_simp [ha.ne', hrpos.ne']
        rw [this]
        exact div_le_self (by positivity) (by nlinarith)
      linarith
    have h3 : 2 * Real.exp (-A / 2) / a + Real.exp (-A / 2) / a = 3 * Real.exp (-A / 2) / a := by ring
    linarith
  · have hnn : 0 ≤ a * (q ^ (M + 1) * ((M : ℝ) * (1 - q) + 1) / (1 - q) ^ 2) := by
      have h1 : 0 ≤ (M : ℝ) * (1 - q) + 1 := by positivity
      positivity
    linarith

private lemma sum_neg_log_sub_exp_single_le {a : ℝ} (ha : 0 < a) (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (-Real.log (1 - Real.exp (-a * (k : ℝ)))) ≤
      Real.pi ^ 2 / (6 * a) := by
  let C : ℝ := ∑ k ∈ Finset.Icc 1 M, 1 / (1 - Real.exp (-a * (k : ℝ)))
  have hbound : ∀ R : ℕ,
      ∑ k ∈ Finset.Icc 1 M, (-Real.log (1 - Real.exp (-a * (k : ℝ)))) ≤
        zeta2 R / a + C * (Real.exp (-a)) ^ (R + 1) := by
    intro R
    calc ∑ k ∈ Finset.Icc 1 M, (-Real.log (1 - Real.exp (-a * (k : ℝ))))
        ≤ ∑ k ∈ Finset.Icc 1 M,
            ((∑ r ∈ Finset.Icc 1 R, (Real.exp (-a * (k : ℝ))) ^ r / (r : ℝ)) +
              (Real.exp (-a * (k : ℝ))) ^ (R + 1) / (1 - Real.exp (-a * (k : ℝ)))) := by
          apply Finset.sum_le_sum; intro k hk
          have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hk).1
          have hlt1 : Real.exp (-a * (k : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
          exact (neg_log_one_sub_bounds R (Real.exp_pos _).le hlt1).2
      _ = (∑ r ∈ Finset.Icc 1 R, (1 / (r : ℝ)) *
            ∑ k ∈ Finset.Icc 1 M, Real.exp (-(r : ℝ) * a * (k : ℝ))) +
          ∑ k ∈ Finset.Icc 1 M,
            (Real.exp (-a * (k : ℝ))) ^ (R + 1) / (1 - Real.exp (-a * (k : ℝ))) := by
          rw [Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro r _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro k _
          rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ (∑ r ∈ Finset.Icc 1 R, (1 / (r : ℝ)) * (1 / ((r : ℝ) * a))) +
          C * (Real.exp (-a)) ^ (R + 1) := by
          apply add_le_add
          · apply Finset.sum_le_sum; intro r hr
            have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
            have hle := (geom_sum_exp_bounds (a := a) (A := 0) (M := M) ha hr1 (by positivity)).2
            exact mul_le_mul_of_nonneg_left hle (by positivity)
          · simp only [C, Finset.sum_mul]
            apply Finset.sum_le_sum; intro k hk
            have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hk).1
            have h1m : 0 < 1 - Real.exp (-a * (k : ℝ)) := by
              rw [sub_pos, Real.exp_lt_one_iff]; nlinarith
            have hpow : (Real.exp (-a * (k : ℝ))) ^ (R + 1) ≤ (Real.exp (-a)) ^ (R + 1) := by
              apply pow_le_pow_left₀ (Real.exp_pos _).le
              exact Real.exp_le_exp.mpr (by nlinarith)
            rw [one_div_mul_eq_div]
            exact div_le_div_of_nonneg_right hpow h1m.le
      _ = zeta2 R / a + C * (Real.exp (-a)) ^ (R + 1) := by
          congr 1
          simp only [zeta2, Finset.sum_div]
          apply Finset.sum_congr rfl; intro r _; ring
  have hlim : Tendsto (fun R : ℕ => zeta2 R / a + C * (Real.exp (-a)) ^ (R + 1))
      atTop (𝓝 (Real.pi ^ 2 / (6 * a))) := by
    have h1 : Tendsto (fun R : ℕ => zeta2 R / a) atTop (𝓝 ((Real.pi ^ 2 / 6) / a)) :=
      tendsto_zeta2.div_const a
    have hq_lt : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h2 : Tendsto (fun R : ℕ => C * (Real.exp (-a)) ^ (R + 1)) atTop (𝓝 0) := by
      have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hq_lt).comp
        (tendsto_add_atTop_nat 1)
      simpa using hp.const_mul C
    have h3 := h1.add h2
    have heq : (Real.pi ^ 2 / 6) / a + 0 = Real.pi ^ 2 / (6 * a) := by ring
    rwa [heq] at h3
  exact ge_of_tendsto' hlim hbound

private lemma sum_u_div_exp_sub_one_single_le {a : ℝ} (ha : 0 < a) (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (a * (k : ℝ)) / (Real.exp (a * (k : ℝ)) - 1) ≤
      Real.pi ^ 2 / (6 * a) := by
  let C : ℝ := ∑ k ∈ Finset.Icc 1 M, (a * (k : ℝ)) / (1 - Real.exp (-a * (k : ℝ)))
  have hbound : ∀ R : ℕ,
      ∑ k ∈ Finset.Icc 1 M, (a * (k : ℝ)) / (Real.exp (a * (k : ℝ)) - 1) ≤
        zeta2 R / a + C * (Real.exp (-a)) ^ (R + 1) := by
    intro R
    have hrew : ∀ k ∈ Finset.Icc 1 M,
        (a * (k : ℝ)) / (Real.exp (a * (k : ℝ)) - 1) =
          (a * (k : ℝ)) * (Real.exp (-a * (k : ℝ)) / (1 - Real.exp (-a * (k : ℝ)))) := by
      intro k hk
      have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hk).1
      have hak : 0 < a * (k : ℝ) := by nlinarith
      have hexp_gt : 1 < Real.exp (a * (k : ℝ)) := Real.one_lt_exp_iff.mpr hak
      have hexp_pos : 0 < Real.exp (a * (k : ℝ)) := by linarith
      rw [show -a * (k : ℝ) = -(a * (k : ℝ)) by ring, Real.exp_neg]
      field_simp [hexp_pos.ne', (sub_pos.mpr hexp_gt).ne']
    calc ∑ k ∈ Finset.Icc 1 M, (a * (k : ℝ)) / (Real.exp (a * (k : ℝ)) - 1)
        = ∑ k ∈ Finset.Icc 1 M,
            ((a * (k : ℝ)) * (∑ r ∈ Finset.Icc 1 R, (Real.exp (-a * (k : ℝ))) ^ r) +
              (a * (k : ℝ)) * ((Real.exp (-a * (k : ℝ))) ^ (R + 1) / (1 - Real.exp (-a * (k : ℝ))))) := by
          apply Finset.sum_congr rfl; intro k hk
          have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hk).1
          have hlt1 : Real.exp (-a * (k : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
          rw [hrew k hk, div_one_sub_eq_sum_add R hlt1.ne, mul_add]
      _ = (∑ r ∈ Finset.Icc 1 R,
            ∑ k ∈ Finset.Icc 1 M, (a * (k : ℝ)) * Real.exp (-(r : ℝ) * a * (k : ℝ))) +
          ∑ k ∈ Finset.Icc 1 M,
            (a * (k : ℝ)) * ((Real.exp (-a * (k : ℝ))) ^ (R + 1) / (1 - Real.exp (-a * (k : ℝ)))) := by
          rw [Finset.sum_add_distrib]
          congr 1
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro r _
          apply Finset.sum_congr rfl; intro k _
          rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ (∑ r ∈ Finset.Icc 1 R, 1 / ((r : ℝ) ^ 2 * a)) + C * (Real.exp (-a)) ^ (R + 1) := by
          apply add_le_add
          · apply Finset.sum_le_sum; intro r hr
            have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
            exact (arith_geom_sum_exp_bounds (a := a) (A := 0) ha hr1 (by positivity)).2
          · simp only [C, Finset.sum_mul]
            apply Finset.sum_le_sum; intro k hk
            have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hk).1
            have h1m : 0 < 1 - Real.exp (-a * (k : ℝ)) := by
              rw [sub_pos, Real.exp_lt_one_iff]; nlinarith
            have hpow : (Real.exp (-a * (k : ℝ))) ^ (R + 1) ≤ (Real.exp (-a)) ^ (R + 1) := by
              apply pow_le_pow_left₀ (Real.exp_pos _).le
              exact Real.exp_le_exp.mpr (by nlinarith)
            calc (a * (k : ℝ)) * ((Real.exp (-a * (k : ℝ))) ^ (R + 1) / (1 - Real.exp (-a * (k : ℝ))))
                = ((a * (k : ℝ)) / (1 - Real.exp (-a * (k : ℝ)))) * (Real.exp (-a * (k : ℝ))) ^ (R + 1) := by ring
              _ ≤ ((a * (k : ℝ)) / (1 - Real.exp (-a * (k : ℝ)))) * (Real.exp (-a)) ^ (R + 1) :=
                  mul_le_mul_of_nonneg_left hpow (div_nonneg (by positivity) h1m.le)
      _ = zeta2 R / a + C * (Real.exp (-a)) ^ (R + 1) := by
          congr 1
          simp only [zeta2, Finset.sum_div]
          apply Finset.sum_congr rfl; intro r _; ring
  have hlim : Tendsto (fun R : ℕ => zeta2 R / a + C * (Real.exp (-a)) ^ (R + 1))
      atTop (𝓝 (Real.pi ^ 2 / (6 * a))) := by
    have h1 : Tendsto (fun R : ℕ => zeta2 R / a) atTop (𝓝 ((Real.pi ^ 2 / 6) / a)) :=
      tendsto_zeta2.div_const a
    have hq_lt : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h2 : Tendsto (fun R : ℕ => C * (Real.exp (-a)) ^ (R + 1)) atTop (𝓝 0) := by
      have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hq_lt).comp
        (tendsto_add_atTop_nat 1)
      simpa using hp.const_mul C
    have h3 := h1.add h2
    have heq : (Real.pi ^ 2 / 6) / a + 0 = Real.pi ^ 2 / (6 * a) := by ring
    rwa [heq] at h3
  exact ge_of_tendsto' hlim hbound

/-! ### Part 4: Dirichlet hyperbola reindexing & harmonic sum -/

private lemma sum_divisors_mul (N : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc 1 N, ((Nat.divisors m).card : ℝ) * f m =
      ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (N / j), f (j * k) := by
  have hl : ∑ m ∈ Finset.Icc 1 N, ((Nat.divisors m).card : ℝ) * f m =
      ∑ p ∈ (Finset.Icc 1 N).sigma (fun m => Nat.divisors m), f p.1 := by
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl; intro m _
    simp [Finset.sum_const, nsmul_eq_mul]
  have hr : ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (N / j), f (j * k) =
      ∑ p ∈ (Finset.Icc 1 N).sigma (fun j => Finset.Icc 1 (N / j)), f (p.1 * p.2) := by
    rw [Finset.sum_sigma]
  rw [hl, hr]
  symm
  refine Finset.sum_nbij (fun p => ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro ⟨j, k⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    rcases hp with ⟨⟨hj1, hjN⟩, ⟨hk1, hkN⟩⟩
    have hjk_le : j * k ≤ N := by
      calc j * k ≤ j * (N / j) := Nat.mul_le_mul_left j hkN
        _ ≤ N := Nat.mul_div_le N j
    have hjk_pos : 1 ≤ j * k := Nat.mul_pos hj1 hk1
    exact ⟨⟨hjk_pos, hjk_le⟩, ⟨dvd_mul_right j k, by omega⟩⟩
  · intro ⟨j1, k1⟩ hp1 ⟨j2, k2⟩ hp2 heq
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at hp1 hp2
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨hmul, rfl⟩
    have hk : k1 = k2 := Nat.eq_of_mul_eq_mul_left (by omega) hmul
    subst hk; rfl
  · intro ⟨m, j⟩ hq
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hq
    rcases hq with ⟨⟨hm1, hmN⟩, ⟨hjm, hm0⟩⟩
    obtain ⟨k, rfl⟩ := hjm
    have hj1 : 1 ≤ j := Nat.pos_of_ne_zero (fun h => by simp [h] at hm0)
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (fun h => by simp [h] at hm0)
    have hjN : j ≤ N := le_trans (Nat.le_mul_of_pos_right j hk1) hmN
    have hkN : k ≤ N / j := (Nat.le_div_iff_mul_le hj1).mpr (by rw [mul_comm]; exact hmN)
    exact ⟨⟨j, k⟩, by simp [hj1, hjN, hk1, hkN], rfl⟩
  · intro ⟨j, k⟩ _; rfl

private lemma harmonic_bounds {J : ℕ} (hJ : 1 ≤ J) :
    Real.log ((J : ℝ) + 1) ≤ ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (j : ℝ) ∧
      ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (j : ℝ) ≤ Real.log (J : ℝ) + 1 := by
  induction J, hJ using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one, Real.log_one, zero_add]
    exact ⟨by norm_num; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)], le_rfl⟩
  | succ n hn ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    constructor
    · have hstep : Real.log ((n + 1 : ℕ) + 1 : ℝ) - Real.log ((n : ℝ) + 1) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
        rw [← Real.log_div (by positivity) hn1_pos.ne']
        have hle := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (n + 1 : ℕ) + 1) hn1_pos)
        push_cast at hle ⊢
        have : ((n : ℝ) + 1 + 1) / ((n : ℝ) + 1) - 1 = 1 / ((n : ℝ) + 1) := by field_simp [hn1_pos.ne']; ring
        linarith
      push_cast at hstep ⊢; linarith [ih.1]
    · have hstep : 1 / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
        have hpos : (0 : ℝ) < (n : ℝ) / ((n : ℝ) + 1) := div_pos hn_pos hn1_pos
        have hle := Real.log_le_sub_one_of_pos hpos
        rw [Real.log_div hn_pos.ne' hn1_pos.ne'] at hle
        push_cast
        have : (n : ℝ) / ((n : ℝ) + 1) - 1 = -(1 / ((n : ℝ) + 1)) := by field_simp [hn1_pos.ne']; ring
        linarith
      linarith [ih.2]

private lemma harmonic_floor_bounds {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    let J := Nat.floor (1 / t)
    Real.log (1 / t) ≤ ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (j : ℝ) ∧
      ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (j : ℝ) ≤ Real.log (1 / t) + 1 := by
  intro J
  have h1t : 1 ≤ 1 / t := (one_le_div ht0).mpr ht1
  have hJ1 : 1 ≤ J := Nat.le_floor (by simpa using h1t)
  have hJ_le : (J : ℝ) ≤ 1 / t := Nat.floor_le (by positivity)
  have hlt_J1 : 1 / t < (J : ℝ) + 1 := Nat.lt_floor_add_one (1 / t)
  obtain ⟨hl, hu⟩ := harmonic_bounds hJ1
  constructor
  · exact le_trans (Real.log_le_log (by positivity) hlt_J1.le) hl
  · linarith [Real.log_le_log (Nat.cast_pos.mpr hJ1) hJ_le]

/-! ### Part 5: Main Dirichlet sum bounds -/

private lemma abs_sub_le_of_bounds {x u e : ℝ} (hl : u - e ≤ x) (hu : x ≤ u) (_he : 0 ≤ e) :
    |x - u| ≤ e := abs_le.mpr ⟨by linarith, by linarith⟩

private lemma split_Icc_sum {J N : ℕ} (hJN : J ≤ N) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 1 N, f j =
      (∑ j ∈ Finset.Icc 1 J, f j) + ∑ j ∈ Finset.Icc (J + 1) N, f j := by
  have hunion : Finset.Icc 1 N = Finset.Icc 1 J ∪ Finset.Icc (J + 1) N := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 J) (Finset.Icc (J + 1) N) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2; omega
  rw [hunion, Finset.sum_union hdisj]

private lemma mul_div_ge_sub {N j : ℕ} (hj : 1 ≤ j) :
    (N : ℝ) - (j : ℝ) ≤ (j : ℝ) * ((N / j : ℕ) : ℝ) := by
  have hlt : N < j * (N / j) + j := by
    have := Nat.div_add_mod N j
    have hmod := Nat.mod_lt N (by omega : 0 < j)
    omega
  have : (N : ℝ) < (j : ℝ) * ((N / j : ℕ) : ℝ) + (j : ℝ) := by exact_mod_cast hlt
  linarith

private lemma sum_log_exp_main_bounds {t A : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hA : 0 ≤ A)
    {K N : ℕ} (hK : 1 ≤ K) (hN : A + 1 ≤ (N : ℝ) * t) :
    let J := Nat.floor (1 / t)
    let H := ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (j : ℝ)
    (altZeta (2 * K) - (2 * K : ℝ) * Real.exp (-A)) * (H / t) - (2 * K : ℝ) / t ≤
      ∑ m ∈ Finset.Icc 1 N, ((Nat.divisors m).card : ℝ) * Real.log (1 + Real.exp (-(m : ℝ) * t)) ∧
    ∑ m ∈ Finset.Icc 1 N, ((Nat.divisors m).card : ℝ) * Real.log (1 + Real.exp (-(m : ℝ) * t)) ≤
      (altZeta (2 * K - 1) + (2 * K : ℝ) * Real.exp (-A)) * (H / t) + (2 * K + 2 : ℝ) / t := by
  intro J H
  have h1t : 1 ≤ 1 / t := (one_le_div ht0).mpr ht1
  have hJ1 : 1 ≤ J := Nat.le_floor (by simpa using h1t)
  have hJ_le : (J : ℝ) ≤ 1 / t := Nat.floor_le (by positivity)
  have hJN : J ≤ N := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) * t := by linarith
    have h2 : 1 / t ≤ (N : ℝ) := (div_le_iff₀ ht0).mpr h1
    exact Nat.cast_le.mp (le_trans hJ_le h2)
  rw [sum_divisors_mul, split_Icc_sum hJN]
  have hH_eq : ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / ((j : ℝ) * t) = H / t := by
    simp only [H, Finset.sum_div, div_div]
  have hterm_approx : ∀ R : ℕ, ∀ j ∈ Finset.Icc 1 J,
      |(∑ r ∈ Finset.Icc 1 R, (-1 : ℝ) ^ (r - 1) / (r : ℝ) *
          ∑ k ∈ Finset.Icc 1 (N / j), Real.exp (-(r : ℝ) * ((j : ℝ) * t) * (k : ℝ))) -
        altZeta R / ((j : ℝ) * t)| ≤
      (R : ℝ) * (1 + Real.exp (-A) / ((j : ℝ) * t)) := by
    intro R j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjJ : j ≤ J := (Finset.mem_Icc.mp hj).2
    have ha : 0 < (j : ℝ) * t := mul_pos (Nat.cast_pos.mpr hj1) ht0
    have hjt1 : (j : ℝ) * t ≤ 1 := by
      have : (j : ℝ) ≤ 1 / t := le_trans (Nat.cast_le.mpr hjJ) hJ_le
      exact (le_div_iff₀ ht0).mp this
    have hMA : A ≤ (j : ℝ) * t * ((N / j : ℕ) : ℝ) := by
      have h1 := mul_div_ge_sub (N := N) hj1
      have h2 := mul_le_mul_of_nonneg_right h1 ht0.le
      nlinarith
    have halt : altZeta R / ((j : ℝ) * t) =
        ∑ r ∈ Finset.Icc 1 R, ((-1 : ℝ) ^ (r - 1) / (r : ℝ)) * (1 / ((r : ℝ) * ((j : ℝ) * t))) := by
      simp only [altZeta, Finset.sum_div]
      apply Finset.sum_congr rfl; intro r _; ring
    rw [halt, ← Finset.sum_sub_distrib]
    calc |∑ r ∈ Finset.Icc 1 R, ((-1 : ℝ) ^ (r - 1) / (r : ℝ) *
            ∑ k ∈ Finset.Icc 1 (N / j), Real.exp (-(r : ℝ) * ((j : ℝ) * t) * (k : ℝ)) -
            (-1 : ℝ) ^ (r - 1) / (r : ℝ) * (1 / ((r : ℝ) * ((j : ℝ) * t))))|
        ≤ ∑ r ∈ Finset.Icc 1 R, |(-1 : ℝ) ^ (r - 1) / (r : ℝ) *
            (∑ k ∈ Finset.Icc 1 (N / j), Real.exp (-(r : ℝ) * ((j : ℝ) * t) * (k : ℝ)) -
              1 / ((r : ℝ) * ((j : ℝ) * t)))| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
          apply Finset.sum_congr rfl; intro r _; congr 1; ring
      _ ≤ ∑ _r ∈ Finset.Icc 1 R, (1 + Real.exp (-A) / ((j : ℝ) * t)) := by
          apply Finset.sum_le_sum; intro r hr
          have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
          have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
          have hr1r : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr1
          obtain ⟨hl, hu⟩ := geom_sum_exp_bounds ha hr1 hMA
          have habs : |∑ k ∈ Finset.Icc 1 (N / j), Real.exp (-(r : ℝ) * ((j : ℝ) * t) * (k : ℝ)) -
              1 / ((r : ℝ) * ((j : ℝ) * t))| ≤ 1 + Real.exp (-A) / ((r : ℝ) * ((j : ℝ) * t)) :=
            abs_sub_le_of_bounds hl hu (by positivity)
          rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hrpos]
          have hcoef : (1 : ℝ) / (r : ℝ) ≤ 1 := div_le_one_of_le₀ hr1r hrpos.le
          have hdiv : Real.exp (-A) / ((r : ℝ) * ((j : ℝ) * t)) ≤ Real.exp (-A) / ((j : ℝ) * t) := by
            apply div_le_div_of_nonneg_left (Real.exp_pos _).le ha
            nlinarith
          calc (1 : ℝ) / (r : ℝ) * |∑ k ∈ Finset.Icc 1 (N / j), Real.exp (-(r : ℝ) * ((j : ℝ) * t) * (k : ℝ)) -
                  1 / ((r : ℝ) * ((j : ℝ) * t))|
              ≤ 1 * (1 + Real.exp (-A) / ((r : ℝ) * ((j : ℝ) * t))) :=
                mul_le_mul hcoef habs (abs_nonneg _) zero_le_one
            _ ≤ 1 + Real.exp (-A) / ((j : ℝ) * t) := by linarith
      _ = (R : ℝ) * (1 + Real.exp (-A) / ((j : ℝ) * t)) := by
          simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; ring
  constructor
  · have htail_nn : 0 ≤ ∑ j ∈ Finset.Icc (J + 1) N, ∑ k ∈ Finset.Icc 1 (N / j),
        Real.log (1 + Real.exp (-((j * k : ℕ) : ℝ) * t)) :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
        Real.log_nonneg (by linarith [Real.exp_pos (-((j * k : ℕ) : ℝ) * t)])
    have hmain : (altZeta (2 * K) - (2 * K : ℝ) * Real.exp (-A)) * (H / t) - (2 * K : ℝ) / t ≤
        ∑ j ∈ Finset.Icc 1 J, ∑ k ∈ Finset.Icc 1 (N / j),
          Real.log (1 + Real.exp (-((j * k : ℕ) : ℝ) * t)) := by
      have h1 : ∀ j ∈ Finset.Icc 1 J,
          altZeta (2 * K) / ((j : ℝ) * t) - (2 * K : ℝ) * (1 + Real.exp (-A) / ((j : ℝ) * t)) ≤
            ∑ k ∈ Finset.Icc 1 (N / j), Real.log (1 + Real.exp (-((j * k : ℕ) : ℝ) * t)) := by
        intro j hj
        have hstep1 : ∑ r ∈ Finset.Icc 1 (2 * K), (-1 : ℝ) ^ (r - 1) / (r : ℝ) *
              ∑ k ∈ Finset.Icc 1 (N / j), Real.exp (-(r : ℝ) * ((j : ℝ) * t) * (k : ℝ)) ≤
            ∑ k ∈ Finset.Icc 1 (N / j), Real.log (1 + Real.exp (-((j * k : ℕ) : ℝ) * t)) := by
          calc ∑ r ∈ Finset.Icc 1 (2 * K), (-1 : ℝ) ^ (r - 1) / (r : ℝ) *
                ∑ k ∈ Finset.Icc 1 (N / j), Real.exp (-(r : ℝ) * ((j : ℝ) * t) * (k : ℝ))
              = ∑ k ∈ Finset.Icc 1 (N / j), ∑ r ∈ Finset.Icc 1 (2 * K),
                  (-1 : ℝ) ^ (r - 1) * (Real.exp (-((j * k : ℕ) : ℝ) * t)) ^ r / (r : ℝ) := by
                simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro k _
                apply Finset.sum_congr rfl; intro r _
                rw [← Real.exp_nat_mul]; push_cast; ring_nf
            _ ≤ ∑ k ∈ Finset.Icc 1 (N / j), Real.log (1 + Real.exp (-((j * k : ℕ) : ℝ) * t)) :=
                Finset.sum_le_sum fun k _ => log_one_add_ge_alt_even K (Real.exp_pos _).le
        have hstep2 := (abs_le.mp (hterm_approx (2 * K) j hj)).1
        push_cast at hstep2; linarith
      have hsum := Finset.sum_le_sum h1
      have hrhs : ∑ j ∈ Finset.Icc 1 J,
            (altZeta (2 * K) / ((j : ℝ) * t) - (2 * K : ℝ) * (1 + Real.exp (-A) / ((j : ℝ) * t))) =
          (altZeta (2 * K) - (2 * K : ℝ) * Real.exp (-A)) * (H / t) - (2 * K : ℝ) * (J : ℝ) := by
        simp_rw [Finset.sum_sub_distrib, mul_add, mul_one, Finset.sum_add_distrib]
        have hA1 : ∑ j ∈ Finset.Icc 1 J, altZeta (2 * K) / ((j : ℝ) * t) = altZeta (2 * K) * (H / t) := by
          rw [← hH_eq, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        have hA2 : ∑ j ∈ Finset.Icc 1 J, (2 * K : ℝ) * (Real.exp (-A) / ((j : ℝ) * t)) =
            (2 * K : ℝ) * Real.exp (-A) * (H / t) := by
          rw [← hH_eq, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        have hA3 : ∑ _j ∈ Finset.Icc 1 J, (2 * K : ℝ) = (2 * K : ℝ) * (J : ℝ) := by
          simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_comm]
        rw [hA1, hA2, hA3]; ring
      rw [hrhs] at hsum
      have hJbound : (2 * K : ℝ) * (J : ℝ) ≤ (2 * K : ℝ) / t := by
        have := mul_le_mul_of_nonneg_left hJ_le (by positivity : (0 : ℝ) ≤ 2 * K)
        linarith [show (2 * K : ℝ) * (1 / t) = (2 * K : ℝ) / t by ring]
      linarith
    linarith
  · have hmain : ∑ j ∈ Finset.Icc 1 J, ∑ k ∈ Finset.Icc 1 (N / j),
          Real.log (1 + Real.exp (-((j * k : ℕ) : ℝ) * t)) ≤
        (altZeta (2 * K - 1) + (2 * K : ℝ) * Real.exp (-A)) * (H / t) + (2 * K : ℝ) / t := by
      have h1 : ∀ j ∈ Finset.Icc 1 J,
          ∑ k ∈ Finset.Icc 1 (N / j), Real.log (1 + Real.exp (-((j * k : ℕ) : ℝ) * t)) ≤
            altZeta (2 * K - 1) / ((j : ℝ) * t) + (2 * K : ℝ) * (1 + Real.exp (-A) / ((j : ℝ) * t)) := by
        intro j hj
        have hstep1 : ∑ k ∈ Finset.Icc 1 (N / j), Real.log (1 + Real.exp (-((j * k : ℕ) : ℝ) * t)) ≤
            ∑ r ∈ Finset.Icc 1 (2 * K - 1), (-1 : ℝ) ^ (r - 1) / (r : ℝ) *
              ∑ k ∈ Finset.Icc 1 (N / j), Real.exp (-(r : ℝ) * ((j : ℝ) * t) * (k : ℝ)) := by
          calc ∑ k ∈ Finset.Icc 1 (N / j), Real.log (1 + Real.exp (-((j * k : ℕ) : ℝ) * t))
              ≤ ∑ k ∈ Finset.Icc 1 (N / j), ∑ r ∈ Finset.Icc 1 (2 * K - 1),
                  (-1 : ℝ) ^ (r - 1) * (Real.exp (-((j * k : ℕ) : ℝ) * t)) ^ r / (r : ℝ) :=
                Finset.sum_le_sum fun k _ => log_one_add_le_alt_odd K hK (Real.exp_pos _).le
            _ = ∑ r ∈ Finset.Icc 1 (2 * K - 1), (-1 : ℝ) ^ (r - 1) / (r : ℝ) *
                  ∑ k ∈ Finset.Icc 1 (N / j), Real.exp (-(r : ℝ) * ((j : ℝ) * t) * (k : ℝ)) := by
                rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro r _
                apply Finset.sum_congr rfl; intro k _
                rw [← Real.exp_nat_mul]; push_cast; ring_nf
        have hstep2 := (abs_le.mp (hterm_approx (2 * K - 1) j hj)).2
        have h2K_le : ((2 * K - 1 : ℕ) : ℝ) ≤ (2 * K : ℝ) := by
          exact_mod_cast Nat.sub_le (2 * K) 1
        have hnn : 0 ≤ 1 + Real.exp (-A) / ((j : ℝ) * t) := by positivity
        nlinarith
      have hsum := Finset.sum_le_sum h1
      have hrhs : ∑ j ∈ Finset.Icc 1 J,
            (altZeta (2 * K - 1) / ((j : ℝ) * t) + (2 * K : ℝ) * (1 + Real.exp (-A) / ((j : ℝ) * t))) =
          (altZeta (2 * K - 1) + (2 * K : ℝ) * Real.exp (-A)) * (H / t) + (2 * K : ℝ) * (J : ℝ) := by
        simp_rw [Finset.sum_add_distrib, mul_add, mul_one, Finset.sum_add_distrib]
        have hA1 : ∑ j ∈ Finset.Icc 1 J, altZeta (2 * K - 1) / ((j : ℝ) * t) =
            altZeta (2 * K - 1) * (H / t) := by
          rw [← hH_eq, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        have hA2 : ∑ j ∈ Finset.Icc 1 J, (2 * K : ℝ) * (Real.exp (-A) / ((j : ℝ) * t)) =
            (2 * K : ℝ) * Real.exp (-A) * (H / t) := by
          rw [← hH_eq, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        have hA3 : ∑ _j ∈ Finset.Icc 1 J, (2 * K : ℝ) = (2 * K : ℝ) * (J : ℝ) := by
          simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_comm]
        rw [hA1, hA2, hA3]; ring
      rw [hrhs] at hsum
      have hJbound : (2 * K : ℝ) * (J : ℝ) ≤ (2 * K : ℝ) / t := by
        have := mul_le_mul_of_nonneg_left hJ_le (by positivity : (0 : ℝ) ≤ 2 * K)
        linarith [show (2 * K : ℝ) * (1 / t) = (2 * K : ℝ) / t by ring]
      linarith
    have htail : ∑ j ∈ Finset.Icc (J + 1) N, ∑ k ∈ Finset.Icc 1 (N / j),
          Real.log (1 + Real.exp (-((j * k : ℕ) : ℝ) * t)) ≤ 2 / t := by
      have h1 : ∀ j ∈ Finset.Icc (J + 1) N,
          ∑ k ∈ Finset.Icc 1 (N / j), Real.log (1 + Real.exp (-((j * k : ℕ) : ℝ) * t)) ≤
            2 * Real.exp (-(j : ℝ) * t) := by
        intro j hj
        have hjJ : J + 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjt : 1 < (j : ℝ) * t := by
          have hlt : 1 / t < (J : ℝ) + 1 := Nat.lt_floor_add_one (1 / t)
          have hle : (J : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hjJ
          exact (div_lt_iff₀ ht0).mp (lt_of_lt_of_le hlt hle)
        set q := Real.exp (-(j : ℝ) * t)
        have hqpos : 0 < q := Real.exp_pos _
        have hqhalf : q ≤ 1 / 2 := by
          have h2e : (2 : ℝ) ≤ Real.exp ((j : ℝ) * t) := by
            linarith [Real.add_one_le_exp ((j : ℝ) * t)]
          rw [show q = 1 / Real.exp ((j : ℝ) * t) by
            rw [show q = Real.exp (-((j : ℝ) * t)) by simp only [q]; congr 1; ring, Real.exp_neg, one_div]]
          exact one_div_le_one_div_of_le (by norm_num) h2e
        have h1q : 1 / 2 ≤ 1 - q := by linarith
        calc ∑ k ∈ Finset.Icc 1 (N / j), Real.log (1 + Real.exp (-((j * k : ℕ) : ℝ) * t))
            ≤ ∑ k ∈ Finset.Icc 1 (N / j), Real.exp (-((j * k : ℕ) : ℝ) * t) := by
              apply Finset.sum_le_sum; intro k _
              linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.exp (-((j * k : ℕ) : ℝ) * t))]
          _ = ∑ k ∈ Finset.Icc 1 (N / j), q ^ k := by
              apply Finset.sum_congr rfl; intro k _
              simp only [q, ← Real.exp_nat_mul]; push_cast; congr 1; ring
          _ = (q - q ^ (N / j + 1)) / (1 - q) := geom_sum_Icc (N / j) (by linarith)
          _ ≤ q / (1 - q) := by
              apply div_le_div_of_nonneg_right _ (by linarith)
              linarith [pow_nonneg hqpos.le (N / j + 1)]
          _ ≤ q / (1 / 2) := div_le_div_of_nonneg_left hqpos.le (by norm_num) h1q
          _ = 2 * q := by ring
      calc ∑ j ∈ Finset.Icc (J + 1) N, ∑ k ∈ Finset.Icc 1 (N / j),
              Real.log (1 + Real.exp (-((j * k : ℕ) : ℝ) * t))
          ≤ ∑ j ∈ Finset.Icc (J + 1) N, 2 * Real.exp (-(j : ℝ) * t) := Finset.sum_le_sum h1
        _ ≤ ∑ j ∈ Finset.Icc 1 N, 2 * Real.exp (-(j : ℝ) * t) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
            · intro j _ _; positivity
        _ = 2 * ∑ j ∈ Finset.Icc 1 N, Real.exp (-((1 : ℕ) : ℝ) * t * (j : ℝ)) := by
            rw [← Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intro j _
            push_cast; congr 1; ring
        _ ≤ 2 * (1 / (((1 : ℕ) : ℝ) * t)) := by
            have := (geom_sum_exp_bounds (a := t) (A := 0) ht0 (r := 1) (M := N) le_rfl (by positivity)).2
            linarith
        _ = 2 / t := by push_cast; ring
    have heq : (2 * K : ℝ) / t + 2 / t = (2 * K + 2 : ℝ) / t := by ring
    linarith

private lemma sum_u_div_exp_main_bounds {t A : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hA : 0 ≤ A)
    {K N : ℕ} (hK : 1 ≤ K) (hN : A + 1 ≤ (N : ℝ) * t) :
    let J := Nat.floor (1 / t)
    let H := ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (j : ℝ)
    (altZeta (2 * K) - (6 * K : ℝ) * Real.exp (-A / 2)) * (H / t) - (2 * K : ℝ) / t ≤
      ∑ m ∈ Finset.Icc 1 N, ((Nat.divisors m).card : ℝ) * ((m : ℝ) * t / (Real.exp ((m : ℝ) * t) + 1)) ∧
    ∑ m ∈ Finset.Icc 1 N, ((Nat.divisors m).card : ℝ) * ((m : ℝ) * t / (Real.exp ((m : ℝ) * t) + 1)) ≤
      (altZeta (2 * K - 1) + (6 * K : ℝ) * Real.exp (-A / 2)) * (H / t) + (2 * K + 4 : ℝ) / t := by
  intro J H
  have h1t : 1 ≤ 1 / t := (one_le_div ht0).mpr ht1
  have hJ1 : 1 ≤ J := Nat.le_floor (by simpa using h1t)
  have hJ_le : (J : ℝ) ≤ 1 / t := Nat.floor_le (by positivity)
  have hJN : J ≤ N := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) * t := by linarith
    have h2 : 1 / t ≤ (N : ℝ) := (div_le_iff₀ ht0).mpr h1
    exact Nat.cast_le.mp (le_trans hJ_le h2)
  rw [sum_divisors_mul, split_Icc_sum hJN]
  have hH_eq : ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / ((j : ℝ) * t) = H / t := by
    simp only [H, Finset.sum_div, div_div]
  have hinv_exp : ∀ u : ℝ, 1 / (Real.exp u + 1) = Real.exp (-u) / (1 + Real.exp (-u)) := by
    intro u
    rw [Real.exp_neg]
    have hpos := Real.exp_pos u
    field_simp [hpos.ne', (by positivity : Real.exp u + 1 ≠ 0)]
  have hterm_approx : ∀ R : ℕ, ∀ j ∈ Finset.Icc 1 J,
      |(∑ r ∈ Finset.Icc 1 R, (-1 : ℝ) ^ (r - 1) *
          ∑ k ∈ Finset.Icc 1 (N / j), (((j : ℝ) * t) * (k : ℝ)) *
            Real.exp (-(r : ℝ) * ((j : ℝ) * t) * (k : ℝ))) -
        altZeta R / ((j : ℝ) * t)| ≤
      (R : ℝ) * (1 + 3 * Real.exp (-A / 2) / ((j : ℝ) * t)) := by
    intro R j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjJ : j ≤ J := (Finset.mem_Icc.mp hj).2
    have ha : 0 < (j : ℝ) * t := mul_pos (Nat.cast_pos.mpr hj1) ht0
    have hjt1 : (j : ℝ) * t ≤ 1 := by
      have : (j : ℝ) ≤ 1 / t := le_trans (Nat.cast_le.mpr hjJ) hJ_le
      exact (le_div_iff₀ ht0).mp this
    have hMA : A ≤ (j : ℝ) * t * ((N / j : ℕ) : ℝ) := by
      have h1 := mul_div_ge_sub (N := N) hj1
      have h2 := mul_le_mul_of_nonneg_right h1 ht0.le
      nlinarith
    have halt : altZeta R / ((j : ℝ) * t) =
        ∑ r ∈ Finset.Icc 1 R, (-1 : ℝ) ^ (r - 1) * (1 / ((r : ℝ) ^ 2 * ((j : ℝ) * t))) := by
      simp only [altZeta, Finset.sum_div]
      apply Finset.sum_congr rfl; intro r _; ring
    rw [halt, ← Finset.sum_sub_distrib]
    calc |∑ r ∈ Finset.Icc 1 R, ((-1 : ℝ) ^ (r - 1) *
            ∑ k ∈ Finset.Icc 1 (N / j), (((j : ℝ) * t) * (k : ℝ)) *
              Real.exp (-(r : ℝ) * ((j : ℝ) * t) * (k : ℝ)) -
            (-1 : ℝ) ^ (r - 1) * (1 / ((r : ℝ) ^ 2 * ((j : ℝ) * t))))|
        ≤ ∑ r ∈ Finset.Icc 1 R, |(-1 : ℝ) ^ (r - 1) *
            (∑ k ∈ Finset.Icc 1 (N / j), (((j : ℝ) * t) * (k : ℝ)) *
              Real.exp (-(r : ℝ) * ((j : ℝ) * t) * (k : ℝ)) -
              1 / ((r : ℝ) ^ 2 * ((j : ℝ) * t)))| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
          apply Finset.sum_congr rfl; intro r _; congr 1; ring
      _ ≤ ∑ _r ∈ Finset.Icc 1 R, (1 + 3 * Real.exp (-A / 2) / ((j : ℝ) * t)) := by
          apply Finset.sum_le_sum; intro r hr
          have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
          have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
          have hr1r : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr1
          obtain ⟨hl, hu⟩ := arith_geom_sum_exp_bounds ha hr1 hMA
          have habs := abs_sub_le_of_bounds hl hu (by positivity)
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          have h1r : (1 : ℝ) / (r : ℝ) ≤ 1 := div_le_one_of_le₀ hr1r hrpos.le
          linarith
      _ = (R : ℝ) * (1 + 3 * Real.exp (-A / 2) / ((j : ℝ) * t)) := by
          simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; ring
  constructor
  · have htail_nn : 0 ≤ ∑ j ∈ Finset.Icc (J + 1) N, ∑ k ∈ Finset.Icc 1 (N / j),
        ((j * k : ℕ) : ℝ) * t / (Real.exp (((j * k : ℕ) : ℝ) * t) + 1) :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => by positivity
    have hmain : (altZeta (2 * K) - (6 * K : ℝ) * Real.exp (-A / 2)) * (H / t) - (2 * K : ℝ) / t ≤
        ∑ j ∈ Finset.Icc 1 J, ∑ k ∈ Finset.Icc 1 (N / j),
          ((j * k : ℕ) : ℝ) * t / (Real.exp (((j * k : ℕ) : ℝ) * t) + 1) := by
      have h1 : ∀ j ∈ Finset.Icc 1 J,
          altZeta (2 * K) / ((j : ℝ) * t) - (2 * K : ℝ) * (1 + 3 * Real.exp (-A / 2) / ((j : ℝ) * t)) ≤
            ∑ k ∈ Finset.Icc 1 (N / j), ((j * k : ℕ) : ℝ) * t / (Real.exp (((j * k : ℕ) : ℝ) * t) + 1) := by
        intro j hj
        have hstep1 : ∑ r ∈ Finset.Icc 1 (2 * K), (-1 : ℝ) ^ (r - 1) *
              ∑ k ∈ Finset.Icc 1 (N / j), (((j : ℝ) * t) * (k : ℝ)) *
                Real.exp (-(r : ℝ) * ((j : ℝ) * t) * (k : ℝ)) ≤
            ∑ k ∈ Finset.Icc 1 (N / j), ((j * k : ℕ) : ℝ) * t / (Real.exp (((j * k : ℕ) : ℝ) * t) + 1) := by
          calc ∑ r ∈ Finset.Icc 1 (2 * K), (-1 : ℝ) ^ (r - 1) *
                ∑ k ∈ Finset.Icc 1 (N / j), (((j : ℝ) * t) * (k : ℝ)) *
                  Real.exp (-(r : ℝ) * ((j : ℝ) * t) * (k : ℝ))
              = ∑ k ∈ Finset.Icc 1 (N / j), (((j * k : ℕ) : ℝ) * t) *
                  ∑ r ∈ Finset.Icc 1 (2 * K), (-1 : ℝ) ^ (r - 1) * (Real.exp (-(((j * k : ℕ) : ℝ) * t))) ^ r := by
                simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro k _
                apply Finset.sum_congr rfl; intro r _
                rw [← Real.exp_nat_mul]; push_cast; ring_nf
            _ ≤ ∑ k ∈ Finset.Icc 1 (N / j), (((j * k : ℕ) : ℝ) * t) *
                  (Real.exp (-(((j * k : ℕ) : ℝ) * t)) / (1 + Real.exp (-(((j * k : ℕ) : ℝ) * t)))) := by
                apply Finset.sum_le_sum; intro k _
                exact mul_le_mul_of_nonneg_left (div_one_add_ge_alt_even K (Real.exp_pos _).le) (by positivity)
            _ = ∑ k ∈ Finset.Icc 1 (N / j), ((j * k : ℕ) : ℝ) * t / (Real.exp (((j * k : ℕ) : ℝ) * t) + 1) := by
                apply Finset.sum_congr rfl; intro k _
                rw [← hinv_exp]; ring
        have hstep2 := (abs_le.mp (hterm_approx (2 * K) j hj)).1
        push_cast at hstep2; linarith
      have hsum := Finset.sum_le_sum h1
      have hrhs : ∑ j ∈ Finset.Icc 1 J,
            (altZeta (2 * K) / ((j : ℝ) * t) - (2 * K : ℝ) * (1 + 3 * Real.exp (-A / 2) / ((j : ℝ) * t))) =
          (altZeta (2 * K) - (6 * K : ℝ) * Real.exp (-A / 2)) * (H / t) - (2 * K : ℝ) * (J : ℝ) := by
        simp_rw [Finset.sum_sub_distrib, mul_add, mul_one, Finset.sum_add_distrib]
        have hA1 : ∑ j ∈ Finset.Icc 1 J, altZeta (2 * K) / ((j : ℝ) * t) = altZeta (2 * K) * (H / t) := by
          rw [← hH_eq, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        have hA2 : ∑ j ∈ Finset.Icc 1 J, (2 * K : ℝ) * (3 * Real.exp (-A / 2) / ((j : ℝ) * t)) =
            (6 * K : ℝ) * Real.exp (-A / 2) * (H / t) := by
          rw [← hH_eq, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        have hA3 : ∑ _j ∈ Finset.Icc 1 J, (2 * K : ℝ) = (2 * K : ℝ) * (J : ℝ) := by
          simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_comm]
        rw [hA1, hA2, hA3]; ring
      rw [hrhs] at hsum
      have hJbound : (2 * K : ℝ) * (J : ℝ) ≤ (2 * K : ℝ) / t := by
        have := mul_le_mul_of_nonneg_left hJ_le (by positivity : (0 : ℝ) ≤ 2 * K)
        linarith [show (2 * K : ℝ) * (1 / t) = (2 * K : ℝ) / t by ring]
      linarith
    linarith
  · have hmain : ∑ j ∈ Finset.Icc 1 J, ∑ k ∈ Finset.Icc 1 (N / j),
          ((j * k : ℕ) : ℝ) * t / (Real.exp (((j * k : ℕ) : ℝ) * t) + 1) ≤
        (altZeta (2 * K - 1) + (6 * K : ℝ) * Real.exp (-A / 2)) * (H / t) + (2 * K : ℝ) / t := by
      have h1 : ∀ j ∈ Finset.Icc 1 J,
          ∑ k ∈ Finset.Icc 1 (N / j), ((j * k : ℕ) : ℝ) * t / (Real.exp (((j * k : ℕ) : ℝ) * t) + 1) ≤
            altZeta (2 * K - 1) / ((j : ℝ) * t) + (2 * K : ℝ) * (1 + 3 * Real.exp (-A / 2) / ((j : ℝ) * t)) := by
        intro j hj
        have hstep1 : ∑ k ∈ Finset.Icc 1 (N / j), ((j * k : ℕ) : ℝ) * t / (Real.exp (((j * k : ℕ) : ℝ) * t) + 1) ≤
            ∑ r ∈ Finset.Icc 1 (2 * K - 1), (-1 : ℝ) ^ (r - 1) *
              ∑ k ∈ Finset.Icc 1 (N / j), (((j : ℝ) * t) * (k : ℝ)) *
                Real.exp (-(r : ℝ) * ((j : ℝ) * t) * (k : ℝ)) := by
          calc ∑ k ∈ Finset.Icc 1 (N / j), ((j * k : ℕ) : ℝ) * t / (Real.exp (((j * k : ℕ) : ℝ) * t) + 1)
              = ∑ k ∈ Finset.Icc 1 (N / j), (((j * k : ℕ) : ℝ) * t) *
                  (Real.exp (-(((j * k : ℕ) : ℝ) * t)) / (1 + Real.exp (-(((j * k : ℕ) : ℝ) * t)))) := by
                apply Finset.sum_congr rfl; intro k _
                rw [← hinv_exp]; ring
            _ ≤ ∑ k ∈ Finset.Icc 1 (N / j), (((j * k : ℕ) : ℝ) * t) *
                  ∑ r ∈ Finset.Icc 1 (2 * K - 1), (-1 : ℝ) ^ (r - 1) * (Real.exp (-(((j * k : ℕ) : ℝ) * t))) ^ r := by
                apply Finset.sum_le_sum; intro k _
                exact mul_le_mul_of_nonneg_left (div_one_add_le_alt_odd K hK (Real.exp_pos _).le) (by positivity)
            _ = ∑ r ∈ Finset.Icc 1 (2 * K - 1), (-1 : ℝ) ^ (r - 1) *
                  ∑ k ∈ Finset.Icc 1 (N / j), (((j : ℝ) * t) * (k : ℝ)) *
                    Real.exp (-(r : ℝ) * ((j : ℝ) * t) * (k : ℝ)) := by
                simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro r _
                apply Finset.sum_congr rfl; intro k _
                rw [← Real.exp_nat_mul]; push_cast; ring_nf
        have hstep2 := (abs_le.mp (hterm_approx (2 * K - 1) j hj)).2
        have h2K_le : ((2 * K - 1 : ℕ) : ℝ) ≤ (2 * K : ℝ) := by
          exact_mod_cast Nat.sub_le (2 * K) 1
        have hnn : 0 ≤ 1 + 3 * Real.exp (-A / 2) / ((j : ℝ) * t) := by positivity
        nlinarith
      have hsum := Finset.sum_le_sum h1
      have hrhs : ∑ j ∈ Finset.Icc 1 J,
            (altZeta (2 * K - 1) / ((j : ℝ) * t) + (2 * K : ℝ) * (1 + 3 * Real.exp (-A / 2) / ((j : ℝ) * t))) =
          (altZeta (2 * K - 1) + (6 * K : ℝ) * Real.exp (-A / 2)) * (H / t) + (2 * K : ℝ) * (J : ℝ) := by
        simp_rw [Finset.sum_add_distrib, mul_add, mul_one, Finset.sum_add_distrib]
        have hA1 : ∑ j ∈ Finset.Icc 1 J, altZeta (2 * K - 1) / ((j : ℝ) * t) =
            altZeta (2 * K - 1) * (H / t) := by
          rw [← hH_eq, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        have hA2 : ∑ j ∈ Finset.Icc 1 J, (2 * K : ℝ) * (3 * Real.exp (-A / 2) / ((j : ℝ) * t)) =
            (6 * K : ℝ) * Real.exp (-A / 2) * (H / t) := by
          rw [← hH_eq, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        have hA3 : ∑ _j ∈ Finset.Icc 1 J, (2 * K : ℝ) = (2 * K : ℝ) * (J : ℝ) := by
          simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_comm]
        rw [hA1, hA2, hA3]; ring
      rw [hrhs] at hsum
      have hJbound : (2 * K : ℝ) * (J : ℝ) ≤ (2 * K : ℝ) / t := by
        have := mul_le_mul_of_nonneg_left hJ_le (by positivity : (0 : ℝ) ≤ 2 * K)
        linarith [show (2 * K : ℝ) * (1 / t) = (2 * K : ℝ) / t by ring]
      linarith
    have htail : ∑ j ∈ Finset.Icc (J + 1) N, ∑ k ∈ Finset.Icc 1 (N / j),
          ((j * k : ℕ) : ℝ) * t / (Real.exp (((j * k : ℕ) : ℝ) * t) + 1) ≤ 4 / t := by
      have h1 : ∀ j ∈ Finset.Icc (J + 1) N,
          ∑ k ∈ Finset.Icc 1 (N / j), ((j * k : ℕ) : ℝ) * t / (Real.exp (((j * k : ℕ) : ℝ) * t) + 1) ≤
            4 * ((j : ℝ) * t * Real.exp (-(j : ℝ) * t)) := by
        intro j hj
        have hjJ : J + 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjt : 1 < (j : ℝ) * t := by
          have hlt : 1 / t < (J : ℝ) + 1 := Nat.lt_floor_add_one (1 / t)
          have hle : (J : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hjJ
          exact (div_lt_iff₀ ht0).mp (lt_of_lt_of_le hlt hle)
        set q := Real.exp (-(j : ℝ) * t)
        have hqpos : 0 < q := Real.exp_pos _
        have hqhalf : q ≤ 1 / 2 := by
          have h2e : (2 : ℝ) ≤ Real.exp ((j : ℝ) * t) := by
            linarith [Real.add_one_le_exp ((j : ℝ) * t)]
          rw [show q = 1 / Real.exp ((j : ℝ) * t) by
            rw [show q = Real.exp (-((j : ℝ) * t)) by simp only [q]; congr 1; ring, Real.exp_neg, one_div]]
          exact one_div_le_one_div_of_le (by norm_num) h2e
        have h1q : 1 / 2 ≤ 1 - q := by linarith
        have h1q2 : (1 / 4 : ℝ) ≤ (1 - q) ^ 2 := by nlinarith
        calc ∑ k ∈ Finset.Icc 1 (N / j), ((j * k : ℕ) : ℝ) * t / (Real.exp (((j * k : ℕ) : ℝ) * t) + 1)
            ≤ ∑ k ∈ Finset.Icc 1 (N / j), (((j : ℝ) * t) * ((k : ℝ) * q ^ k)) := by
              apply Finset.sum_le_sum; intro k _
              have hle : (1 : ℝ) / (Real.exp (((j * k : ℕ) : ℝ) * t) + 1) ≤
                  Real.exp (-(((j * k : ℕ) : ℝ) * t)) := by
                rw [Real.exp_neg, one_div]
                exact inv_anti₀ (Real.exp_pos _) (by linarith)
              have heq : q ^ k = Real.exp (-(((j * k : ℕ) : ℝ) * t)) := by
                simp only [q, ← Real.exp_nat_mul]; push_cast; congr 1; ring
              rw [heq]
              have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ ((j * k : ℕ) : ℝ) * t)
              push_cast at hmul ⊢
              calc (j : ℝ) * (k : ℝ) * t / (Real.exp ((j : ℝ) * (k : ℝ) * t) + 1)
                  = (j : ℝ) * (k : ℝ) * t * (1 / (Real.exp ((j : ℝ) * (k : ℝ) * t) + 1)) := by ring
                _ ≤ (j : ℝ) * (k : ℝ) * t * Real.exp (-((j : ℝ) * (k : ℝ) * t)) := hmul
                _ = (j : ℝ) * t * ((k : ℝ) * Real.exp (-((j : ℝ) * (k : ℝ) * t))) := by ring
          _ = ((j : ℝ) * t) * ∑ k ∈ Finset.Icc 1 (N / j), (k : ℝ) * q ^ k := by rw [← Finset.mul_sum]
          _ ≤ ((j : ℝ) * t) * (q / (1 - q) ^ 2) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              rw [arith_geom_sum_Icc (N / j) (by linarith)]
              have hnn : 0 ≤ q ^ (N / j + 1) * (((N / j : ℕ) : ℝ) * (1 - q) + 1) / (1 - q) ^ 2 := by
                have : 0 ≤ ((N / j : ℕ) : ℝ) * (1 - q) + 1 := by positivity
                positivity
              linarith
          _ ≤ ((j : ℝ) * t) * (q / (1 / 4)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact div_le_div_of_nonneg_left hqpos.le (by norm_num) h1q2
          _ = 4 * ((j : ℝ) * t * q) := by ring
      calc ∑ j ∈ Finset.Icc (J + 1) N, ∑ k ∈ Finset.Icc 1 (N / j),
              ((j * k : ℕ) : ℝ) * t / (Real.exp (((j * k : ℕ) : ℝ) * t) + 1)
          ≤ ∑ j ∈ Finset.Icc (J + 1) N, 4 * ((j : ℝ) * t * Real.exp (-(j : ℝ) * t)) :=
            Finset.sum_le_sum h1
        _ ≤ ∑ j ∈ Finset.Icc 1 N, 4 * ((j : ℝ) * t * Real.exp (-(j : ℝ) * t)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
            · intro j _ _; positivity
        _ = 4 * ∑ j ∈ Finset.Icc 1 N, (t * (j : ℝ)) * Real.exp (-((1 : ℕ) : ℝ) * t * (j : ℝ)) := by
            rw [← Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intro j _
            push_cast; ring_nf
        _ ≤ 4 * (1 / (((1 : ℕ) : ℝ) ^ 2 * t)) := by
            have := (arith_geom_sum_exp_bounds (a := t) (A := 0) ht0 (r := 1) (M := N) le_rfl (by positivity)).2
            linarith
        _ = 4 / t := by push_cast; ring
    have heq : (2 * K : ℝ) / t + 4 / t = (2 * K + 4 : ℝ) / t := by ring
    linarith

private lemma sum_neg_log_sub_exp_main_bounds {t A : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hA : 0 ≤ A)
    {K N : ℕ} (hN : A + 1 ≤ (N : ℝ) * t) :
    let J := Nat.floor (1 / t)
    let H := ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (j : ℝ)
    (zeta2 (2 * K) - (2 * K : ℝ) * Real.exp (-A)) * (H / t) - (2 * K : ℝ) / t ≤
      ∑ m ∈ Finset.Icc 1 N, ((Nat.divisors m).card : ℝ) * (-Real.log (1 - Real.exp (-(m : ℝ) * t))) ∧
    ∑ m ∈ Finset.Icc 1 N, ((Nat.divisors m).card : ℝ) * (-Real.log (1 - Real.exp (-(m : ℝ) * t))) ≤
      (Real.pi ^ 2 / 6) * (H / t) + 4 / t := by
  intro J H
  have h1t : 1 ≤ 1 / t := (one_le_div ht0).mpr ht1
  have hJ1 : 1 ≤ J := Nat.le_floor (by simpa using h1t)
  have hJ_le : (J : ℝ) ≤ 1 / t := Nat.floor_le (by positivity)
  have hJN : J ≤ N := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) * t := by linarith
    have h2 : 1 / t ≤ (N : ℝ) := (div_le_iff₀ ht0).mpr h1
    exact Nat.cast_le.mp (le_trans hJ_le h2)
  rw [sum_divisors_mul, split_Icc_sum hJN]
  have hH_eq : ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / ((j : ℝ) * t) = H / t := by
    simp only [H, Finset.sum_div, div_div]
  constructor
  · have htail_nn : 0 ≤ ∑ j ∈ Finset.Icc (J + 1) N, ∑ k ∈ Finset.Icc 1 (N / j),
        (-Real.log (1 - Real.exp (-((j * k : ℕ) : ℝ) * t))) := by
      apply Finset.sum_nonneg; intro j hj
      apply Finset.sum_nonneg; intro k hk
      have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hjk_pos : (0 : ℝ) < ((j * k : ℕ) : ℝ) * t := mul_pos (Nat.cast_pos.mpr (Nat.mul_pos hj1 hk1)) ht0
      have hlt1 : Real.exp (-((j * k : ℕ) : ℝ) * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have h1m_pos : 0 < 1 - Real.exp (-((j * k : ℕ) : ℝ) * t) := by linarith
      have h1m_le : 1 - Real.exp (-((j * k : ℕ) : ℝ) * t) ≤ 1 := by linarith [Real.exp_pos (-((j * k : ℕ) : ℝ) * t)]
      linarith [Real.log_nonpos h1m_pos.le h1m_le]
    have hmain : (zeta2 (2 * K) - (2 * K : ℝ) * Real.exp (-A)) * (H / t) - (2 * K : ℝ) / t ≤
        ∑ j ∈ Finset.Icc 1 J, ∑ k ∈ Finset.Icc 1 (N / j),
          (-Real.log (1 - Real.exp (-((j * k : ℕ) : ℝ) * t))) := by
      have h1 : ∀ j ∈ Finset.Icc 1 J,
          zeta2 (2 * K) / ((j : ℝ) * t) - (2 * K : ℝ) * (1 + Real.exp (-A) / ((j : ℝ) * t)) ≤
            ∑ k ∈ Finset.Icc 1 (N / j), (-Real.log (1 - Real.exp (-((j * k : ℕ) : ℝ) * t))) := by
        intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjJ : j ≤ J := (Finset.mem_Icc.mp hj).2
        have ha : 0 < (j : ℝ) * t := mul_pos (Nat.cast_pos.mpr hj1) ht0
        have hjt1 : (j : ℝ) * t ≤ 1 := by
          have : (j : ℝ) ≤ 1 / t := le_trans (Nat.cast_le.mpr hjJ) hJ_le
          exact (le_div_iff₀ ht0).mp this
        have hMA : A ≤ (j : ℝ) * t * ((N / j : ℕ) : ℝ) := by
          have h1 := mul_div_ge_sub (N := N) hj1
          have h2 := mul_le_mul_of_nonneg_right h1 ht0.le
          nlinarith
        calc zeta2 (2 * K) / ((j : ℝ) * t) - (2 * K : ℝ) * (1 + Real.exp (-A) / ((j : ℝ) * t))
            = ∑ r ∈ Finset.Icc 1 (2 * K),
                (1 / ((r : ℝ) ^ 2 * ((j : ℝ) * t)) - (1 + Real.exp (-A) / ((j : ℝ) * t))) := by
              rw [Finset.sum_sub_distrib]
              have hA1 : ∑ r ∈ Finset.Icc 1 (2 * K), 1 / ((r : ℝ) ^ 2 * ((j : ℝ) * t)) =
                  zeta2 (2 * K) / ((j : ℝ) * t) := by
                simp only [zeta2, Finset.sum_div]
                apply Finset.sum_congr rfl; intro r _; ring
              have hA2 : ∑ _r ∈ Finset.Icc 1 (2 * K), (1 + Real.exp (-A) / ((j : ℝ) * t)) =
                  (2 * K : ℝ) * (1 + Real.exp (-A) / ((j : ℝ) * t)) := by
                simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; ring
              rw [hA1, hA2]
          _ ≤ ∑ r ∈ Finset.Icc 1 (2 * K), (1 / (r : ℝ)) *
                ∑ k ∈ Finset.Icc 1 (N / j), Real.exp (-(r : ℝ) * ((j : ℝ) * t) * (k : ℝ)) := by
              apply Finset.sum_le_sum; intro r hr
              have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
              have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
              have hr1r : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr1
              have hl := (geom_sum_exp_bounds ha hr1 hMA).1
              have hmul := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 1 / (r : ℝ))
              have h1r : (1 : ℝ) / (r : ℝ) ≤ 1 := div_le_one_of_le₀ hr1r hrpos.le
              have hdiv : Real.exp (-A) / ((r : ℝ) * ((j : ℝ) * t)) ≤ Real.exp (-A) / ((j : ℝ) * t) := by
                apply div_le_div_of_nonneg_left (Real.exp_pos _).le ha; nlinarith
              have hprod : (1 / (r : ℝ)) * (1 + Real.exp (-A) / ((r : ℝ) * ((j : ℝ) * t))) ≤
                  1 + Real.exp (-A) / ((j : ℝ) * t) := by
                calc (1 / (r : ℝ)) * (1 + Real.exp (-A) / ((r : ℝ) * ((j : ℝ) * t)))
                    ≤ 1 * (1 + Real.exp (-A) / ((r : ℝ) * ((j : ℝ) * t))) :=
                      mul_le_mul_of_nonneg_right h1r (by positivity)
                  _ ≤ 1 + Real.exp (-A) / ((j : ℝ) * t) := by linarith
              have heq : 1 / (r : ℝ) * (1 / ((r : ℝ) * ((j : ℝ) * t))) =
                  1 / ((r : ℝ) ^ 2 * ((j : ℝ) * t)) := by ring
              linarith
          _ = ∑ k ∈ Finset.Icc 1 (N / j), ∑ r ∈ Finset.Icc 1 (2 * K),
                (Real.exp (-((j * k : ℕ) : ℝ) * t)) ^ r / (r : ℝ) := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro k _
              apply Finset.sum_congr rfl; intro r _
              rw [← Real.exp_nat_mul]; push_cast; ring_nf
          _ ≤ ∑ k ∈ Finset.Icc 1 (N / j), (-Real.log (1 - Real.exp (-((j * k : ℕ) : ℝ) * t))) := by
              apply Finset.sum_le_sum; intro k hk
              have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
              have hjk_pos : (0 : ℝ) < ((j * k : ℕ) : ℝ) * t := mul_pos (Nat.cast_pos.mpr (Nat.mul_pos hj1 hk1)) ht0
              exact (neg_log_one_sub_bounds (2 * K) (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))).1
      have hsum := Finset.sum_le_sum h1
      have hrhs : ∑ j ∈ Finset.Icc 1 J,
            (zeta2 (2 * K) / ((j : ℝ) * t) - (2 * K : ℝ) * (1 + Real.exp (-A) / ((j : ℝ) * t))) =
          (zeta2 (2 * K) - (2 * K : ℝ) * Real.exp (-A)) * (H / t) - (2 * K : ℝ) * (J : ℝ) := by
        simp_rw [Finset.sum_sub_distrib, mul_add, mul_one, Finset.sum_add_distrib]
        have hA1 : ∑ j ∈ Finset.Icc 1 J, zeta2 (2 * K) / ((j : ℝ) * t) = zeta2 (2 * K) * (H / t) := by
          rw [← hH_eq, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        have hA2 : ∑ j ∈ Finset.Icc 1 J, (2 * K : ℝ) * (Real.exp (-A) / ((j : ℝ) * t)) =
            (2 * K : ℝ) * Real.exp (-A) * (H / t) := by
          rw [← hH_eq, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        have hA3 : ∑ _j ∈ Finset.Icc 1 J, (2 * K : ℝ) = (2 * K : ℝ) * (J : ℝ) := by
          simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_comm]
        rw [hA1, hA2, hA3]; ring
      rw [hrhs] at hsum
      have hJbound : (2 * K : ℝ) * (J : ℝ) ≤ (2 * K : ℝ) / t := by
        have := mul_le_mul_of_nonneg_left hJ_le (by positivity : (0 : ℝ) ≤ 2 * K)
        linarith [show (2 * K : ℝ) * (1 / t) = (2 * K : ℝ) / t by ring]
      linarith
    linarith
  · have hmain : ∑ j ∈ Finset.Icc 1 J, ∑ k ∈ Finset.Icc 1 (N / j),
          (-Real.log (1 - Real.exp (-((j * k : ℕ) : ℝ) * t))) ≤
        (Real.pi ^ 2 / 6) * (H / t) := by
      calc ∑ j ∈ Finset.Icc 1 J, ∑ k ∈ Finset.Icc 1 (N / j),
            (-Real.log (1 - Real.exp (-((j * k : ℕ) : ℝ) * t)))
          ≤ ∑ j ∈ Finset.Icc 1 J, Real.pi ^ 2 / (6 * ((j : ℝ) * t)) := by
            apply Finset.sum_le_sum; intro j hj
            have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
            have ha : 0 < (j : ℝ) * t := mul_pos (Nat.cast_pos.mpr hj1) ht0
            have hle := sum_neg_log_sub_exp_single_le ha (N / j)
            refine le_trans (le_of_eq ?_) hle
            apply Finset.sum_congr rfl; intro k _
            push_cast; congr 3; ring
        _ = (Real.pi ^ 2 / 6) * (H / t) := by
            rw [← hH_eq, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _; ring
    have htail : ∑ j ∈ Finset.Icc (J + 1) N, ∑ k ∈ Finset.Icc 1 (N / j),
          (-Real.log (1 - Real.exp (-((j * k : ℕ) : ℝ) * t))) ≤ 4 / t := by
      have h1 : ∀ j ∈ Finset.Icc (J + 1) N,
          ∑ k ∈ Finset.Icc 1 (N / j), (-Real.log (1 - Real.exp (-((j * k : ℕ) : ℝ) * t))) ≤
            4 * Real.exp (-(j : ℝ) * t) := by
        intro j hj
        have hjJ : J + 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjt : 1 < (j : ℝ) * t := by
          have hlt : 1 / t < (J : ℝ) + 1 := Nat.lt_floor_add_one (1 / t)
          have hle : (J : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hjJ
          exact (div_lt_iff₀ ht0).mp (lt_of_lt_of_le hlt hle)
        set q := Real.exp (-(j : ℝ) * t)
        have hqpos : 0 < q := Real.exp_pos _
        have hqhalf : q ≤ 1 / 2 := by
          have h2e : (2 : ℝ) ≤ Real.exp ((j : ℝ) * t) := by
            linarith [Real.add_one_le_exp ((j : ℝ) * t)]
          rw [show q = 1 / Real.exp ((j : ℝ) * t) by
            rw [show q = Real.exp (-((j : ℝ) * t)) by simp only [q]; congr 1; ring, Real.exp_neg, one_div]]
          exact one_div_le_one_div_of_le (by norm_num) h2e
        have h1q : 1 / 2 ≤ 1 - q := by linarith
        calc ∑ k ∈ Finset.Icc 1 (N / j), (-Real.log (1 - Real.exp (-((j * k : ℕ) : ℝ) * t)))
            ≤ ∑ k ∈ Finset.Icc 1 (N / j), 2 * q ^ k := by
              apply Finset.sum_le_sum; intro k hk
              have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
              have hqk_eq : Real.exp (-((j * k : ℕ) : ℝ) * t) = q ^ k := by
                simp only [q, ← Real.exp_nat_mul]; push_cast; congr 1; ring
              rw [hqk_eq]
              have hqk_le : q ^ k ≤ q := by
                have := pow_le_pow_of_le_one hqpos.le (by linarith : q ≤ 1) hk1
                simpa using this
              have h1qk : 1 / 2 ≤ 1 - q ^ k := by linarith
              have hlog_le : -Real.log (1 - q ^ k) ≤ q ^ k / (1 - q ^ k) := by
                have hpos : 0 < 1 / (1 - q ^ k) := by positivity
                have h := Real.log_le_sub_one_of_pos hpos
                rw [Real.log_div one_ne_zero (by linarith), Real.log_one, zero_sub] at h
                have heq : 1 / (1 - q ^ k) - 1 = q ^ k / (1 - q ^ k) := by
                  field_simp [show 1 - q ^ k ≠ 0 by linarith]; ring
                linarith
              have hdiv_le : q ^ k / (1 - q ^ k) ≤ q ^ k / (1 / 2) :=
                div_le_div_of_nonneg_left (pow_nonneg hqpos.le k) (by norm_num) h1qk
              linarith
          _ = 2 * ∑ k ∈ Finset.Icc 1 (N / j), q ^ k := by rw [← Finset.mul_sum]
          _ = 2 * ((q - q ^ (N / j + 1)) / (1 - q)) := by rw [geom_sum_Icc (N / j) (by linarith)]
          _ ≤ 2 * (q / (1 - q)) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              apply div_le_div_of_nonneg_right _ (by linarith)
              linarith [pow_nonneg hqpos.le (N / j + 1)]
          _ ≤ 2 * (q / (1 / 2)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hqpos.le (by norm_num) h1q) (by norm_num)
          _ = 4 * q := by ring
      calc ∑ j ∈ Finset.Icc (J + 1) N, ∑ k ∈ Finset.Icc 1 (N / j),
              (-Real.log (1 - Real.exp (-((j * k : ℕ) : ℝ) * t)))
          ≤ ∑ j ∈ Finset.Icc (J + 1) N, 4 * Real.exp (-(j : ℝ) * t) := Finset.sum_le_sum h1
        _ ≤ ∑ j ∈ Finset.Icc 1 N, 4 * Real.exp (-(j : ℝ) * t) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
            · intro j _ _; positivity
        _ = 4 * ∑ j ∈ Finset.Icc 1 N, Real.exp (-((1 : ℕ) : ℝ) * t * (j : ℝ)) := by
            rw [← Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intro j _
            push_cast; congr 1; ring
        _ ≤ 4 * (1 / (((1 : ℕ) : ℝ) * t)) := by
            have := (geom_sum_exp_bounds (a := t) (A := 0) ht0 (r := 1) (M := N) le_rfl (by positivity)).2
            linarith
        _ = 4 / t := by push_cast; ring
    linarith

private lemma sum_u_div_exp_sub_one_main_bounds {t A : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hA : 0 ≤ A)
    {K N : ℕ} (hN : A + 1 ≤ (N : ℝ) * t) :
    let J := Nat.floor (1 / t)
    let H := ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (j : ℝ)
    (zeta2 (2 * K) - (6 * K : ℝ) * Real.exp (-A / 2)) * (H / t) - (2 * K : ℝ) / t ≤
      ∑ m ∈ Finset.Icc 1 N, ((Nat.divisors m).card : ℝ) * ((m : ℝ) * t / (Real.exp ((m : ℝ) * t) - 1)) ∧
    ∑ m ∈ Finset.Icc 1 N, ((Nat.divisors m).card : ℝ) * ((m : ℝ) * t / (Real.exp ((m : ℝ) * t) - 1)) ≤
      (Real.pi ^ 2 / 6) * (H / t) + 8 / t := by
  intro J H
  have h1t : 1 ≤ 1 / t := (one_le_div ht0).mpr ht1
  have hJ1 : 1 ≤ J := Nat.le_floor (by simpa using h1t)
  have hJ_le : (J : ℝ) ≤ 1 / t := Nat.floor_le (by positivity)
  have hJN : J ≤ N := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) * t := by linarith
    have h2 : 1 / t ≤ (N : ℝ) := (div_le_iff₀ ht0).mpr h1
    exact Nat.cast_le.mp (le_trans hJ_le h2)
  rw [sum_divisors_mul, split_Icc_sum hJN]
  have hH_eq : ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / ((j : ℝ) * t) = H / t := by
    simp only [H, Finset.sum_div, div_div]
  have hinv_exp : ∀ {u : ℝ}, 0 < u → 1 / (Real.exp u - 1) = Real.exp (-u) / (1 - Real.exp (-u)) := by
    intro u hu
    rw [Real.exp_neg]
    have hgt : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
    have hpos : 0 < Real.exp u := by linarith
    field_simp [hpos.ne', (sub_pos.mpr hgt).ne']
  constructor
  · have htail_nn : 0 ≤ ∑ j ∈ Finset.Icc (J + 1) N, ∑ k ∈ Finset.Icc 1 (N / j),
        ((j * k : ℕ) : ℝ) * t / (Real.exp (((j * k : ℕ) : ℝ) * t) - 1) := by
      apply Finset.sum_nonneg; intro j hj
      apply Finset.sum_nonneg; intro k hk
      have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hjk_pos : (0 : ℝ) < ((j * k : ℕ) : ℝ) * t := mul_pos (Nat.cast_pos.mpr (Nat.mul_pos hj1 hk1)) ht0
      have hgt : 0 < Real.exp (((j * k : ℕ) : ℝ) * t) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hjk_pos)
      exact div_nonneg hjk_pos.le hgt.le
    have hmain : (zeta2 (2 * K) - (6 * K : ℝ) * Real.exp (-A / 2)) * (H / t) - (2 * K : ℝ) / t ≤
        ∑ j ∈ Finset.Icc 1 J, ∑ k ∈ Finset.Icc 1 (N / j),
          ((j * k : ℕ) : ℝ) * t / (Real.exp (((j * k : ℕ) : ℝ) * t) - 1) := by
      have h1 : ∀ j ∈ Finset.Icc 1 J,
          zeta2 (2 * K) / ((j : ℝ) * t) - (2 * K : ℝ) * (1 + 3 * Real.exp (-A / 2) / ((j : ℝ) * t)) ≤
            ∑ k ∈ Finset.Icc 1 (N / j), ((j * k : ℕ) : ℝ) * t / (Real.exp (((j * k : ℕ) : ℝ) * t) - 1) := by
        intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjJ : j ≤ J := (Finset.mem_Icc.mp hj).2
        have ha : 0 < (j : ℝ) * t := mul_pos (Nat.cast_pos.mpr hj1) ht0
        have hjt1 : (j : ℝ) * t ≤ 1 := by
          have : (j : ℝ) ≤ 1 / t := le_trans (Nat.cast_le.mpr hjJ) hJ_le
          exact (le_div_iff₀ ht0).mp this
        have hMA : A ≤ (j : ℝ) * t * ((N / j : ℕ) : ℝ) := by
          have h1 := mul_div_ge_sub (N := N) hj1
          have h2 := mul_le_mul_of_nonneg_right h1 ht0.le
          nlinarith
        calc zeta2 (2 * K) / ((j : ℝ) * t) - (2 * K : ℝ) * (1 + 3 * Real.exp (-A / 2) / ((j : ℝ) * t))
            = ∑ r ∈ Finset.Icc 1 (2 * K),
                (1 / ((r : ℝ) ^ 2 * ((j : ℝ) * t)) - (1 + 3 * Real.exp (-A / 2) / ((j : ℝ) * t))) := by
              rw [Finset.sum_sub_distrib]
              have hA1 : ∑ r ∈ Finset.Icc 1 (2 * K), 1 / ((r : ℝ) ^ 2 * ((j : ℝ) * t)) =
                  zeta2 (2 * K) / ((j : ℝ) * t) := by
                simp only [zeta2, Finset.sum_div]
                apply Finset.sum_congr rfl; intro r _; ring
              have hA2 : ∑ _r ∈ Finset.Icc 1 (2 * K), (1 + 3 * Real.exp (-A / 2) / ((j : ℝ) * t)) =
                  (2 * K : ℝ) * (1 + 3 * Real.exp (-A / 2) / ((j : ℝ) * t)) := by
                simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; ring
              rw [hA1, hA2]
          _ ≤ ∑ r ∈ Finset.Icc 1 (2 * K),
                ∑ k ∈ Finset.Icc 1 (N / j), (((j : ℝ) * t) * (k : ℝ)) *
                  Real.exp (-(r : ℝ) * ((j : ℝ) * t) * (k : ℝ)) := by
              apply Finset.sum_le_sum; intro r hr
              have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
              have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
              have hr1r : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr1
              have hl := (arith_geom_sum_exp_bounds ha hr1 hMA).1
              have h1r : (1 : ℝ) / (r : ℝ) ≤ 1 := div_le_one_of_le₀ hr1r hrpos.le
              linarith
          _ = ∑ k ∈ Finset.Icc 1 (N / j), (((j * k : ℕ) : ℝ) * t) *
                ∑ r ∈ Finset.Icc 1 (2 * K), (Real.exp (-(((j * k : ℕ) : ℝ) * t))) ^ r := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro k _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro r _
              rw [← Real.exp_nat_mul]; push_cast; ring_nf
          _ ≤ ∑ k ∈ Finset.Icc 1 (N / j), (((j * k : ℕ) : ℝ) * t) *
                (Real.exp (-(((j * k : ℕ) : ℝ) * t)) / (1 - Real.exp (-(((j * k : ℕ) : ℝ) * t)))) := by
              apply Finset.sum_le_sum; intro k hk
              have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
              have hjk_pos : (0 : ℝ) < ((j * k : ℕ) : ℝ) * t := mul_pos (Nat.cast_pos.mpr (Nat.mul_pos hj1 hk1)) ht0
              have hlt1 : Real.exp (-(((j * k : ℕ) : ℝ) * t)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
              apply mul_le_mul_of_nonneg_left _ hjk_pos.le
              rw [div_one_sub_eq_sum_add (2 * K) hlt1.ne]
              have hnn : 0 ≤ (Real.exp (-(((j * k : ℕ) : ℝ) * t))) ^ (2 * K + 1) /
                  (1 - Real.exp (-(((j * k : ℕ) : ℝ) * t))) :=
                div_nonneg (pow_nonneg (Real.exp_pos _).le _) (by linarith)
              linarith
          _ = ∑ k ∈ Finset.Icc 1 (N / j), ((j * k : ℕ) : ℝ) * t / (Real.exp (((j * k : ℕ) : ℝ) * t) - 1) := by
              apply Finset.sum_congr rfl; intro k hk
              have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
              have hjk_pos : (0 : ℝ) < ((j * k : ℕ) : ℝ) * t := mul_pos (Nat.cast_pos.mpr (Nat.mul_pos hj1 hk1)) ht0
              rw [← hinv_exp hjk_pos]; ring
      have hsum := Finset.sum_le_sum h1
      have hrhs : ∑ j ∈ Finset.Icc 1 J,
            (zeta2 (2 * K) / ((j : ℝ) * t) - (2 * K : ℝ) * (1 + 3 * Real.exp (-A / 2) / ((j : ℝ) * t))) =
          (zeta2 (2 * K) - (6 * K : ℝ) * Real.exp (-A / 2)) * (H / t) - (2 * K : ℝ) * (J : ℝ) := by
        simp_rw [Finset.sum_sub_distrib, mul_add, mul_one, Finset.sum_add_distrib]
        have hA1 : ∑ j ∈ Finset.Icc 1 J, zeta2 (2 * K) / ((j : ℝ) * t) = zeta2 (2 * K) * (H / t) := by
          rw [← hH_eq, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        have hA2 : ∑ j ∈ Finset.Icc 1 J, (2 * K : ℝ) * (3 * Real.exp (-A / 2) / ((j : ℝ) * t)) =
            (6 * K : ℝ) * Real.exp (-A / 2) * (H / t) := by
          rw [← hH_eq, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        have hA3 : ∑ _j ∈ Finset.Icc 1 J, (2 * K : ℝ) = (2 * K : ℝ) * (J : ℝ) := by
          simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_comm]
        rw [hA1, hA2, hA3]; ring
      rw [hrhs] at hsum
      have hJbound : (2 * K : ℝ) * (J : ℝ) ≤ (2 * K : ℝ) / t := by
        have := mul_le_mul_of_nonneg_left hJ_le (by positivity : (0 : ℝ) ≤ 2 * K)
        linarith [show (2 * K : ℝ) * (1 / t) = (2 * K : ℝ) / t by ring]
      linarith
    linarith
  · have hmain : ∑ j ∈ Finset.Icc 1 J, ∑ k ∈ Finset.Icc 1 (N / j),
          ((j * k : ℕ) : ℝ) * t / (Real.exp (((j * k : ℕ) : ℝ) * t) - 1) ≤
        (Real.pi ^ 2 / 6) * (H / t) := by
      calc ∑ j ∈ Finset.Icc 1 J, ∑ k ∈ Finset.Icc 1 (N / j),
            ((j * k : ℕ) : ℝ) * t / (Real.exp (((j * k : ℕ) : ℝ) * t) - 1)
          ≤ ∑ j ∈ Finset.Icc 1 J, Real.pi ^ 2 / (6 * ((j : ℝ) * t)) := by
            apply Finset.sum_le_sum; intro j hj
            have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
            have ha : 0 < (j : ℝ) * t := mul_pos (Nat.cast_pos.mpr hj1) ht0
            have hle := sum_u_div_exp_sub_one_single_le ha (N / j)
            refine le_trans (le_of_eq ?_) hle
            apply Finset.sum_congr rfl; intro k _
            push_cast; ring_nf
        _ = (Real.pi ^ 2 / 6) * (H / t) := by
            rw [← hH_eq, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _; ring
    have htail : ∑ j ∈ Finset.Icc (J + 1) N, ∑ k ∈ Finset.Icc 1 (N / j),
          ((j * k : ℕ) : ℝ) * t / (Real.exp (((j * k : ℕ) : ℝ) * t) - 1) ≤ 8 / t := by
      have h1 : ∀ j ∈ Finset.Icc (J + 1) N,
          ∑ k ∈ Finset.Icc 1 (N / j), ((j * k : ℕ) : ℝ) * t / (Real.exp (((j * k : ℕ) : ℝ) * t) - 1) ≤
            8 * ((j : ℝ) * t * Real.exp (-(j : ℝ) * t)) := by
        intro j hj
        have hjJ : J + 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hj1 : 1 ≤ j := by omega
        have hjt : 1 < (j : ℝ) * t := by
          have hlt : 1 / t < (J : ℝ) + 1 := Nat.lt_floor_add_one (1 / t)
          have hle : (J : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hjJ
          exact (div_lt_iff₀ ht0).mp (lt_of_lt_of_le hlt hle)
        set q := Real.exp (-(j : ℝ) * t)
        have hqpos : 0 < q := Real.exp_pos _
        have hqhalf : q ≤ 1 / 2 := by
          have h2e : (2 : ℝ) ≤ Real.exp ((j : ℝ) * t) := by
            linarith [Real.add_one_le_exp ((j : ℝ) * t)]
          rw [show q = 1 / Real.exp ((j : ℝ) * t) by
            rw [show q = Real.exp (-((j : ℝ) * t)) by simp only [q]; congr 1; ring, Real.exp_neg, one_div]]
          exact one_div_le_one_div_of_le (by norm_num) h2e
        have h1q : 1 / 2 ≤ 1 - q := by linarith
        have h1q2 : (1 / 4 : ℝ) ≤ (1 - q) ^ 2 := by nlinarith
        calc ∑ k ∈ Finset.Icc 1 (N / j), ((j * k : ℕ) : ℝ) * t / (Real.exp (((j * k : ℕ) : ℝ) * t) - 1)
            ≤ ∑ k ∈ Finset.Icc 1 (N / j), (2 * ((j : ℝ) * t) * ((k : ℝ) * q ^ k)) := by
              apply Finset.sum_le_sum; intro k hk
              have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
              have hjk_pos : (0 : ℝ) < ((j * k : ℕ) : ℝ) * t := mul_pos (Nat.cast_pos.mpr (Nat.mul_pos hj1 hk1)) ht0
              have heq : q ^ k = Real.exp (-(((j * k : ℕ) : ℝ) * t)) := by
                simp only [q, ← Real.exp_nat_mul]; push_cast; congr 1; ring
              have hqk_le : q ^ k ≤ q := by
                have := pow_le_pow_of_le_one hqpos.le (by linarith : q ≤ 1) hk1
                simpa using this
              have h1qk : 1 / 2 ≤ 1 - q ^ k := by linarith
              have hle : 1 / (Real.exp (((j * k : ℕ) : ℝ) * t) - 1) ≤ 2 * q ^ k := by
                rw [hinv_exp hjk_pos, ← heq]
                have hdiv := div_le_div_of_nonneg_left (pow_nonneg hqpos.le k) (by norm_num) h1qk
                linarith
              have hmul := mul_le_mul_of_nonneg_left hle hjk_pos.le
              push_cast at hmul ⊢
              calc (j : ℝ) * (k : ℝ) * t / (Real.exp ((j : ℝ) * (k : ℝ) * t) - 1)
                  = (j : ℝ) * (k : ℝ) * t * (1 / (Real.exp ((j : ℝ) * (k : ℝ) * t) - 1)) := by ring
                _ ≤ (j : ℝ) * (k : ℝ) * t * (2 * q ^ k) := hmul
                _ = 2 * ((j : ℝ) * t) * ((k : ℝ) * q ^ k) := by ring
          _ = 2 * ((j : ℝ) * t) * ∑ k ∈ Finset.Icc 1 (N / j), (k : ℝ) * q ^ k := by rw [← Finset.mul_sum]
          _ ≤ 2 * ((j : ℝ) * t) * (q / (1 - q) ^ 2) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              rw [arith_geom_sum_Icc (N / j) (by linarith)]
              have hnn : 0 ≤ q ^ (N / j + 1) * (((N / j : ℕ) : ℝ) * (1 - q) + 1) / (1 - q) ^ 2 := by
                have : 0 ≤ ((N / j : ℕ) : ℝ) * (1 - q) + 1 := by positivity
                positivity
              linarith
          _ ≤ 2 * ((j : ℝ) * t) * (q / (1 / 4)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact div_le_div_of_nonneg_left hqpos.le (by norm_num) h1q2
          _ = 8 * ((j : ℝ) * t * q) := by ring
      calc ∑ j ∈ Finset.Icc (J + 1) N, ∑ k ∈ Finset.Icc 1 (N / j),
              ((j * k : ℕ) : ℝ) * t / (Real.exp (((j * k : ℕ) : ℝ) * t) - 1)
          ≤ ∑ j ∈ Finset.Icc (J + 1) N, 8 * ((j : ℝ) * t * Real.exp (-(j : ℝ) * t)) :=
            Finset.sum_le_sum h1
        _ ≤ ∑ j ∈ Finset.Icc 1 N, 8 * ((j : ℝ) * t * Real.exp (-(j : ℝ) * t)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
            · intro j _ _; positivity
        _ = 8 * ∑ j ∈ Finset.Icc 1 N, (t * (j : ℝ)) * Real.exp (-((1 : ℕ) : ℝ) * t * (j : ℝ)) := by
            rw [← Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intro j _
            push_cast; ring_nf
        _ ≤ 8 * (1 / (((1 : ℕ) : ℝ) ^ 2 * t)) := by
            have := (arith_geom_sum_exp_bounds (a := t) (A := 0) ht0 (r := 1) (M := N) le_rfl (by positivity)).2
            linarith
        _ = 8 / t := by push_cast; ring
    linarith

/-! ### Part 6: PowerSeries bounds, combinatorial lower bound, and binomial/negbin modes -/

private noncomputable def evalTrunc (n : ℕ) (x : ℝ) (f : PowerSeries ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), ((PowerSeries.coeff i f : ℕ) : ℝ) * x ^ i

private lemma evalTrunc_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (f : PowerSeries ℕ) :
    0 ≤ evalTrunc n x f :=
  Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx i)

private lemma coeff_mul_pow_le_evalTrunc (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (f : PowerSeries ℕ) :
    ((PowerSeries.coeff n f : ℕ) : ℝ) * x ^ n ≤ evalTrunc n x f :=
  Finset.single_le_sum (f := fun i => ((PowerSeries.coeff i f : ℕ) : ℝ) * x ^ i)
    (fun i _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx i)) (Finset.mem_range.mpr (by omega))

private lemma evalTrunc_one (n : ℕ) (x : ℝ) : evalTrunc n x 1 = 1 := by
  simp only [evalTrunc]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h

private lemma evalTrunc_mul_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (f g : PowerSeries ℕ) :
    evalTrunc n x (f * g) ≤ evalTrunc n x f * evalTrunc n x g := by
  simp only [evalTrunc]
  have hl : ∑ i ∈ Finset.range (n + 1), ((PowerSeries.coeff i (f * g) : ℕ) : ℝ) * x ^ i =
      ∑ p ∈ (Finset.range (n + 1)).sigma (fun i => Finset.HasAntidiagonal.antidiagonal i),
        (((PowerSeries.coeff p.2.1 f : ℕ) : ℝ) * x ^ p.2.1) *
          (((PowerSeries.coeff p.2.2 g : ℕ) : ℝ) * x ^ p.2.2) := by
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl; intro i _
    rw [PowerSeries.coeff_mul, Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro pq hpq
    have hsum : pq.1 + pq.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
    rw [Nat.cast_mul, ← hsum, pow_add]; ring
  have hr : (∑ i ∈ Finset.range (n + 1), ((PowerSeries.coeff i f : ℕ) : ℝ) * x ^ i) *
      (∑ j ∈ Finset.range (n + 1), ((PowerSeries.coeff j g : ℕ) : ℝ) * x ^ j) =
      ∑ pq ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
        (((PowerSeries.coeff pq.1 f : ℕ) : ℝ) * x ^ pq.1) *
          (((PowerSeries.coeff pq.2 g : ℕ) : ℝ) * x ^ pq.2) := by
    rw [Finset.sum_product, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
  rw [hl, hr]
  let S := (Finset.range (n + 1)).sigma (fun i => Finset.HasAntidiagonal.antidiagonal i)
  let T := Finset.range (n + 1) ×ˢ Finset.range (n + 1)
  have himg : (∑ p ∈ S, (((PowerSeries.coeff p.2.1 f : ℕ) : ℝ) * x ^ p.2.1) *
        (((PowerSeries.coeff p.2.2 g : ℕ) : ℝ) * x ^ p.2.2)) =
      ∑ pq ∈ S.image (fun p => p.2), (((PowerSeries.coeff pq.1 f : ℕ) : ℝ) * x ^ pq.1) *
        (((PowerSeries.coeff pq.2 g : ℕ) : ℝ) * x ^ pq.2) := by
    symm
    refine Finset.sum_image ?_
    intro p1 hp1 p2 hp2 heq
    have h1 : p1.2.1 + p1.2.2 = p1.1 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp hp1).2
    have h2 : p2.2.1 + p2.2.2 = p2.1 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp hp2).2
    cases p1 with | mk i1 pq1 =>
    cases p2 with | mk i2 pq2 =>
    dsimp at heq h1 h2
    subst heq
    have : i1 = i2 := by omega
    subst this; rfl
  rw [himg]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro pq hpq
    rcases Finset.mem_image.mp hpq with ⟨⟨i, ⟨a, b⟩⟩, hp, rfl⟩
    simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hp
    simp only [Finset.mem_product, Finset.mem_range]; omega
  · intro pq _ _; positivity

private lemma evalTrunc_pow_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (f : PowerSeries ℕ) (k : ℕ) :
    evalTrunc n x (f ^ k) ≤ (evalTrunc n x f) ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, evalTrunc_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    calc evalTrunc n x (f ^ k * f)
        ≤ evalTrunc n x (f ^ k) * evalTrunc n x f := evalTrunc_mul_le n hx _ _
      _ ≤ (evalTrunc n x f) ^ k * evalTrunc n x f :=
          mul_le_mul_of_nonneg_right ih (evalTrunc_nonneg n hx f)

private lemma evalTrunc_prod_le {ι : Type*} (s : Finset ι) (n : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (F : ι → PowerSeries ℕ) :
    evalTrunc n x (∏ i ∈ s, F i) ≤ ∏ i ∈ s, evalTrunc n x (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalTrunc_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    calc evalTrunc n x (F a * ∏ i ∈ s, F i)
        ≤ evalTrunc n x (F a) * evalTrunc n x (∏ i ∈ s, F i) := evalTrunc_mul_le n hx _ _
      _ ≤ evalTrunc n x (F a) * ∏ i ∈ s, evalTrunc n x (F i) :=
          mul_le_mul_of_nonneg_left ih (evalTrunc_nonneg n hx (F a))

private lemma evalTrunc_one_add_X_pow_le (n m : ℕ) (hm : 1 ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    evalTrunc n x (1 + (PowerSeries.X : PowerSeries ℕ) ^ m) ≤ 1 + x ^ m := by
  simp only [evalTrunc]
  have hrew : ∀ i : ℕ, ((PowerSeries.coeff i (1 + (PowerSeries.X : PowerSeries ℕ) ^ m) : ℕ) : ℝ) * x ^ i =
      (if i = 0 then (1 : ℝ) else 0) + (if i = m then x ^ m else 0) := by
    intro i
    rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
    split_ifs with h0 h1 <;> simp_all
  simp_rw [hrew, Finset.sum_add_distrib]
  have h1 : ∑ i ∈ Finset.range (n + 1), (if i = 0 then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_ite_eq']; simp
  have h2 : ∑ i ∈ Finset.range (n + 1), (if i = m then x ^ m else 0) ≤ x ^ m := by
    rw [Finset.sum_ite_eq']
    split_ifs
    · exact le_rfl
    · exact pow_nonneg hx m
  linarith

private lemma evalTrunc_geom_le (n m : ℕ) (hm : 1 ≤ m) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    evalTrunc n x (OMA.S_oeis_a320238.geom m) ≤ 1 / (1 - x ^ m) := by
  have hxm_lt : x ^ m < 1 := pow_lt_one₀ hx0 hx1 (by omega)
  have h1xm : 0 < 1 - x ^ m := by linarith
  simp only [evalTrunc, OMA.S_oeis_a320238.geom, PowerSeries.coeff_mk]
  have hfilt : ∑ i ∈ Finset.range (n + 1), ((if m ∣ i then 1 else 0 : ℕ) : ℝ) * x ^ i =
      ∑ i ∈ (Finset.range (n + 1)).filter (fun i => m ∣ i), x ^ i := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro i _
    split_ifs <;> simp
  rw [hfilt]
  have hsub : (Finset.range (n + 1)).filter (fun i => m ∣ i) ⊆
      (Finset.range (n + 1)).image (fun j => m * j) := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hi_r, ⟨j, rfl⟩⟩
    rw [Finset.mem_range] at hi_r
    rw [Finset.mem_image]
    refine ⟨j, Finset.mem_range.mpr ?_, rfl⟩
    have hj : j ≤ m * j := Nat.le_mul_of_pos_left j hm
    omega
  calc ∑ i ∈ (Finset.range (n + 1)).filter (fun i => m ∣ i), x ^ i
      ≤ ∑ i ∈ (Finset.range (n + 1)).image (fun j => m * j), x ^ i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => pow_nonneg hx0 i)
    _ = ∑ j ∈ Finset.range (n + 1), (x ^ m) ^ j := by
        rw [Finset.sum_image]
        · apply Finset.sum_congr rfl; intro j _; rw [pow_mul]
        · intro j1 _ j2 _ h; exact Nat.eq_of_mul_eq_mul_left hm h
    _ = (1 - (x ^ m) ^ (n + 1)) / (1 - x ^ m) := by
        rw [geom_sum_eq hxm_lt.ne]
        field_simp [h1xm.ne', (show x ^ m - 1 ≠ 0 by linarith)]
        ring
    _ ≤ 1 / (1 - x ^ m) := by
        apply div_le_div_of_nonneg_right _ h1xm.le
        linarith [pow_nonneg (pow_nonneg hx0 m) (n + 1)]

private lemma coeff_mul_ge (f g : PowerSeries ℕ) (a b : ℕ) :
    PowerSeries.coeff a f * PowerSeries.coeff b g ≤ PowerSeries.coeff (a + b) (f * g) := by
  rw [PowerSeries.coeff_mul]
  exact Finset.single_le_sum (f := fun x : ℕ × ℕ => PowerSeries.coeff x.1 f * PowerSeries.coeff x.2 g)
    (a := (a, b)) (fun _ _ => Nat.zero_le _) (by simp)

private lemma coeff_one_add_X_pow_ge (m N k : ℕ) :
    N.choose k ≤ PowerSeries.coeff (m * k) ((1 + (PowerSeries.X : PowerSeries ℕ) ^ m) ^ N) := by
  by_cases hk : k ≤ N
  · rw [add_comm, add_pow]
    simp only [one_pow, mul_one, map_sum, ← pow_mul]
    have hmem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum
      (f := fun j => PowerSeries.coeff (m * k) (((PowerSeries.X : PowerSeries ℕ) ^ (m * j)) * (N.choose j : PowerSeries ℕ)))
      (fun _ _ => Nat.zero_le _) hmem
    have hterm : PowerSeries.coeff (m * k) (((PowerSeries.X : PowerSeries ℕ) ^ (m * k)) * (N.choose k : PowerSeries ℕ)) = N.choose k := by
      rw [← map_natCast PowerSeries.C, PowerSeries.coeff_mul_C, PowerSeries.coeff_X_pow]
      simp
    rwa [hterm] at hle
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

private lemma hockey_stick (N r : ℕ) :
    ∑ j ∈ Finset.range (r + 1), (N + j).choose j = (N + 1 + r).choose r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    have heq1 : N + (r + 1) = N + 1 + r := by omega
    have heq2 : N + 1 + (r + 1) = (N + 1 + r) + 1 := by omega
    rw [heq1, heq2, Nat.choose_succ_succ]

private lemma coeff_geom_pow_ge {m : ℕ} (hm : 1 ≤ m) (N r : ℕ) :
    (N + r).choose r ≤ PowerSeries.coeff (m * r) ((OMA.S_oeis_a320238.geom m) ^ (N + 1)) := by
  induction N generalizing r with
  | zero =>
    simp [OMA.S_oeis_a320238.geom, PowerSeries.coeff_mk]
  | succ N ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    have hsub : (Finset.range (r + 1)).image (fun j => (m * j, m * (r - j))) ⊆
        Finset.HasAntidiagonal.antidiagonal (m * r) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      have : m * j + m * (r - j) = m * (j + (r - j)) := by rw [← Nat.mul_add]
      rw [this, Nat.add_sub_cancel' (by omega)]
    calc (N + 1 + r).choose r
        = ∑ j ∈ Finset.range (r + 1), (N + j).choose j := (hockey_stick N r).symm
      _ ≤ ∑ j ∈ Finset.range (r + 1),
            PowerSeries.coeff (m * j) ((OMA.S_oeis_a320238.geom m) ^ (N + 1)) *
              PowerSeries.coeff (m * (r - j)) (OMA.S_oeis_a320238.geom m) := by
          apply Finset.sum_le_sum; intro j _
          have h1 : PowerSeries.coeff (m * (r - j)) (OMA.S_oeis_a320238.geom m) = 1 := by
            simp [OMA.S_oeis_a320238.geom, PowerSeries.coeff_mk]
          rw [h1, mul_one]
          exact ih j
      _ = ∑ p ∈ (Finset.range (r + 1)).image (fun j => (m * j, m * (r - j))),
            PowerSeries.coeff p.1 ((OMA.S_oeis_a320238.geom m) ^ (N + 1)) *
              PowerSeries.coeff p.2 (OMA.S_oeis_a320238.geom m) := by
          rw [Finset.sum_image]
          intro j1 _ j2 _ heq
          have hfst : m * j1 = m * j2 := congr_arg Prod.fst heq
          exact Nat.eq_of_mul_eq_mul_left hm hfst
      _ ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (m * r),
            PowerSeries.coeff p.1 ((OMA.S_oeis_a320238.geom m) ^ (N + 1)) *
              PowerSeries.coeff p.2 (OMA.S_oeis_a320238.geom m) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

private lemma coeff_zero_factor_ge_one {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ PowerSeries.coeff 0
      (((1 + (PowerSeries.X : PowerSeries ℕ) ^ m) * (OMA.S_oeis_a320238.geom m) ^ 2) ^
        (Nat.divisors m).card) := by
  have hpow : ∀ (f : PowerSeries ℕ) (k : ℕ), 1 ≤ PowerSeries.coeff 0 f → 1 ≤ PowerSeries.coeff 0 (f ^ k) := by
    intro f k hf
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      calc 1 = 1 * 1 := by ring
        _ ≤ PowerSeries.coeff 0 (f ^ k) * PowerSeries.coeff 0 f := Nat.mul_le_mul ih hf
        _ ≤ PowerSeries.coeff (0 + 0) (f ^ k * f) := coeff_mul_ge _ _ 0 0
  have h1 : 1 ≤ PowerSeries.coeff 0 (1 + (PowerSeries.X : PowerSeries ℕ) ^ m) := by
    rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
    simp [show (0 : ℕ) ≠ m by omega]
  have h2 : 1 ≤ PowerSeries.coeff 0 (OMA.S_oeis_a320238.geom m) := by
    simp [OMA.S_oeis_a320238.geom, PowerSeries.coeff_mk]
  have h3 : 1 ≤ PowerSeries.coeff 0 ((OMA.S_oeis_a320238.geom m) ^ 2) := hpow _ 2 h2
  have h4 : 1 ≤ PowerSeries.coeff 0 ((1 + (PowerSeries.X : PowerSeries ℕ) ^ m) * (OMA.S_oeis_a320238.geom m) ^ 2) := by
    calc 1 = 1 * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul h1 h3
      _ ≤ _ := coeff_mul_ge _ _ 0 0
  exact hpow _ _ h4

private lemma coeff_prod_factor_ge (F : Finset ℕ) (hF : ∀ m ∈ F, 1 ≤ m) (k r : ℕ → ℕ) :
    ∏ m ∈ F, ((Nat.divisors m).card.choose (k m) *
        (2 * (Nat.divisors m).card - 1 + r m).choose (r m)) ≤
      PowerSeries.coeff (∑ m ∈ F, m * (k m + r m))
        (∏ m ∈ F, (((1 + (PowerSeries.X : PowerSeries ℕ) ^ m) * (OMA.S_oeis_a320238.geom m) ^ 2) ^
          (Nat.divisors m).card)) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha1 : 1 ≤ a := hF a (Finset.mem_insert_self a s)
    have hs1 : ∀ m ∈ s, 1 ≤ m := fun m hm => hF m (Finset.mem_insert_of_mem hm)
    have hd1 : 1 ≤ (Nat.divisors a).card :=
      Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd a, by omega⟩⟩
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hsingle : (Nat.divisors a).card.choose (k a) *
          (2 * (Nat.divisors a).card - 1 + r a).choose (r a) ≤
        PowerSeries.coeff (a * (k a + r a))
          (((1 + (PowerSeries.X : PowerSeries ℕ) ^ a) * (OMA.S_oeis_a320238.geom a) ^ 2) ^
            (Nat.divisors a).card) := by
      rw [mul_pow, ← pow_mul, Nat.mul_add]
      have hbin := coeff_one_add_X_pow_ge a (Nat.divisors a).card (k a)
      have hneg : (2 * (Nat.divisors a).card - 1 + r a).choose (r a) ≤
          PowerSeries.coeff (a * r a) ((OMA.S_oeis_a320238.geom a) ^ (2 * (Nat.divisors a).card)) := by
        have hsub : (2 * (Nat.divisors a).card - 1) + 1 = 2 * (Nat.divisors a).card := by omega
        rw [← hsub]
        exact coeff_geom_pow_ge ha1 (2 * (Nat.divisors a).card - 1) (r a)
      exact le_trans (Nat.mul_le_mul hbin hneg) (coeff_mul_ge _ _ (a * k a) (a * r a))
    exact le_trans (Nat.mul_le_mul hsingle (ih hs1)) (coeff_mul_ge _ _ _ _)

private lemma a_ge_prod_choose_negbin {n M : ℕ} (_hn : 1 ≤ n) (hM1 : 1 ≤ M) (hMn : M ≤ n)
    (k r : ℕ → ℕ) (hs : ∑ m ∈ Finset.Icc 2 M, m * (k m + r m) ≤ n) :
    ∏ m ∈ Finset.Icc 2 M,
        ((Nat.divisors m).card.choose (k m) *
          (2 * (Nat.divisors m).card - 1 + r m).choose (r m)) ≤
      OMA.S_oeis_a320238.a n := by
  let F : ℕ → PowerSeries ℕ := fun m =>
    (((1 + (PowerSeries.X : PowerSeries ℕ) ^ m) * (OMA.S_oeis_a320238.geom m) ^ 2) ^ (Nat.divisors m).card)
  have hsplit1 : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsplit2 : Finset.Icc 2 n = Finset.Icc 2 M ∪ Finset.Icc (M + 1) n := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 2 M) (Finset.Icc (M + 1) n) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  have hF1 : F 1 = OMA.S_oeis_a320238.geom 1 * ((1 + (PowerSeries.X : PowerSeries ℕ) ^ 1) * OMA.S_oeis_a320238.geom 1) := by
    simp only [F, Nat.divisors_one, Finset.card_singleton, pow_one, sq]
    ring
  have hprod_eq : (∏ m ∈ Finset.Icc 1 n, F m) =
      OMA.S_oeis_a320238.geom 1 *
        (((1 + (PowerSeries.X : PowerSeries ℕ) ^ 1) * OMA.S_oeis_a320238.geom 1) *
          (∏ m ∈ Finset.Icc (M + 1) n, F m)) *
        (∏ m ∈ Finset.Icc 2 M, F m) := by
    rw [hsplit1, Finset.prod_insert (by simp), hsplit2, Finset.prod_union hdisj, hF1]
    ring
  set W := ∑ m ∈ Finset.Icc 2 M, m * (k m + r m)
  have hgeom1 : PowerSeries.coeff (n - W) (OMA.S_oeis_a320238.geom 1) = 1 := by
    simp [OMA.S_oeis_a320238.geom, PowerSeries.coeff_mk]
  have htail0 : 1 ≤ PowerSeries.coeff 0
      (((1 + (PowerSeries.X : PowerSeries ℕ) ^ 1) * OMA.S_oeis_a320238.geom 1) *
        (∏ m ∈ Finset.Icc (M + 1) n, F m)) := by
    have h1 : 1 ≤ PowerSeries.coeff 0 (1 + (PowerSeries.X : PowerSeries ℕ) ^ 1) := by
      rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]; simp
    have h2 : 1 ≤ PowerSeries.coeff 0 (OMA.S_oeis_a320238.geom 1) := by
      simp [OMA.S_oeis_a320238.geom, PowerSeries.coeff_mk]
    have h3 : 1 ≤ PowerSeries.coeff 0 (∏ m ∈ Finset.Icc (M + 1) n, F m) := by
      have hind : ∀ s : Finset ℕ, (∀ m ∈ s, 1 ≤ m) → 1 ≤ PowerSeries.coeff 0 (∏ m ∈ s, F m) := by
        intro s hs_pos
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.prod_insert ha]
          have hFa := coeff_zero_factor_ge_one (hs_pos a (Finset.mem_insert_self a t))
          have hFt := ih (fun m hm => hs_pos m (Finset.mem_insert_of_mem hm))
          calc 1 = 1 * 1 := by ring
            _ ≤ PowerSeries.coeff 0 (F a) * PowerSeries.coeff 0 (∏ m ∈ t, F m) := Nat.mul_le_mul hFa hFt
            _ ≤ _ := coeff_mul_ge _ _ 0 0
      exact hind _ (fun m hm => by have := (Finset.mem_Icc.mp hm).1; omega)
    have h12 : 1 ≤ PowerSeries.coeff 0 ((1 + (PowerSeries.X : PowerSeries ℕ) ^ 1) * OMA.S_oeis_a320238.geom 1) :=
      le_trans (by norm_num) (le_trans (Nat.mul_le_mul h1 h2) (coeff_mul_ge _ _ 0 0))
    exact le_trans (by norm_num) (le_trans (Nat.mul_le_mul h12 h3) (coeff_mul_ge _ _ 0 0))
  have hmain := coeff_prod_factor_ge (Finset.Icc 2 M) (fun m hm => by have := (Finset.mem_Icc.mp hm).1; omega) k r
  have hstep1 : 1 ≤ PowerSeries.coeff (n - W)
      (OMA.S_oeis_a320238.geom 1 *
        (((1 + (PowerSeries.X : PowerSeries ℕ) ^ 1) * OMA.S_oeis_a320238.geom 1) *
          (∏ m ∈ Finset.Icc (M + 1) n, F m))) := by
    have h := coeff_mul_ge (OMA.S_oeis_a320238.geom 1)
      (((1 + (PowerSeries.X : PowerSeries ℕ) ^ 1) * OMA.S_oeis_a320238.geom 1) *
        (∏ m ∈ Finset.Icc (M + 1) n, F m)) (n - W) 0
    rw [add_zero, hgeom1, one_mul] at h
    exact le_trans htail0 h
  change _ ≤ PowerSeries.coeff n (∏ m ∈ Finset.Icc 1 n, F m)
  rw [hprod_eq]
  have h := coeff_mul_ge
    (OMA.S_oeis_a320238.geom 1 *
      (((1 + (PowerSeries.X : PowerSeries ℕ) ^ 1) * OMA.S_oeis_a320238.geom 1) *
        (∏ m ∈ Finset.Icc (M + 1) n, F m)))
    (∏ m ∈ Finset.Icc 2 M, F m) (n - W) W
  rw [Nat.sub_add_cancel hs] at h
  calc ∏ m ∈ Finset.Icc 2 M,
          ((Nat.divisors m).card.choose (k m) *
            (2 * (Nat.divisors m).card - 1 + r m).choose (r m))
      = 1 * ∏ m ∈ Finset.Icc 2 M,
          ((Nat.divisors m).card.choose (k m) *
            (2 * (Nat.divisors m).card - 1 + r m).choose (r m)) := by ring
    _ ≤ _ := Nat.mul_le_mul hstep1 hmain
    _ ≤ _ := h

private lemma a_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ OMA.S_oeis_a320238.a n := by
  have h := a_ge_prod_choose_negbin (M := 1) hn le_rfl hn (fun _ => 0) (fun _ => 0) (by simp)
  simpa using h

private lemma a_upper_bound {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    Real.log (OMA.S_oeis_a320238.a n : ℝ) ≤
      (n : ℝ) * t +
        (∑ m ∈ Finset.Icc 1 n, ((Nat.divisors m).card : ℝ) * Real.log (1 + Real.exp (-(m : ℝ) * t))) +
        2 * (∑ m ∈ Finset.Icc 1 n, ((Nat.divisors m).card : ℝ) * (-Real.log (1 - Real.exp (-(m : ℝ) * t)))) := by
  set x := Real.exp (-t)
  have hxpos : 0 < x := Real.exp_pos _
  have hxlt1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let P : PowerSeries ℕ :=
    ∏ m ∈ Finset.Icc 1 n,
      (((1 + (PowerSeries.X : PowerSeries ℕ) ^ m) * (OMA.S_oeis_a320238.geom m) ^ 2) ^ (Nat.divisors m).card)
  have ha_le : (OMA.S_oeis_a320238.a n : ℝ) * x ^ n ≤
      ∏ m ∈ Finset.Icc 1 n,
        ((1 + Real.exp (-(m : ℝ) * t)) * (1 / (1 - Real.exp (-(m : ℝ) * t))) ^ 2) ^ (Nat.divisors m).card := by
    calc (OMA.S_oeis_a320238.a n : ℝ) * x ^ n
        ≤ evalTrunc n x P := coeff_mul_pow_le_evalTrunc n hxpos.le P
      _ ≤ ∏ m ∈ Finset.Icc 1 n,
            evalTrunc n x (((1 + (PowerSeries.X : PowerSeries ℕ) ^ m) * (OMA.S_oeis_a320238.geom m) ^ 2) ^
              (Nat.divisors m).card) := evalTrunc_prod_le _ n hxpos.le _
      _ ≤ ∏ m ∈ Finset.Icc 1 n,
            ((1 + Real.exp (-(m : ℝ) * t)) * (1 / (1 - Real.exp (-(m : ℝ) * t))) ^ 2) ^ (Nat.divisors m).card := by
          apply Finset.prod_le_prod
          · intro m _; exact evalTrunc_nonneg n hxpos.le _
          · intro m hm
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
            have hxm : x ^ m = Real.exp (-(m : ℝ) * t) := by
              simp only [x, ← Real.exp_nat_mul]; congr 1; ring
            have h1 := evalTrunc_one_add_X_pow_le n m hm1 hxpos.le
            have h2 := evalTrunc_geom_le n m hm1 hxpos.le hxlt1
            have h3 : evalTrunc n x ((OMA.S_oeis_a320238.geom m) ^ 2) ≤ (1 / (1 - x ^ m)) ^ 2 :=
              le_trans (evalTrunc_pow_le n hxpos.le _ 2) (pow_le_pow_left₀ (evalTrunc_nonneg n hxpos.le _) h2 2)
            have h4 : evalTrunc n x ((1 + (PowerSeries.X : PowerSeries ℕ) ^ m) * (OMA.S_oeis_a320238.geom m) ^ 2) ≤
                (1 + x ^ m) * (1 / (1 - x ^ m)) ^ 2 :=
              le_trans (evalTrunc_mul_le n hxpos.le _ _)
                (mul_le_mul h1 h3 (evalTrunc_nonneg n hxpos.le _) (by positivity))
            have h5 : evalTrunc n x (((1 + (PowerSeries.X : PowerSeries ℕ) ^ m) * (OMA.S_oeis_a320238.geom m) ^ 2) ^
                  (Nat.divisors m).card) ≤ ((1 + x ^ m) * (1 / (1 - x ^ m)) ^ 2) ^ (Nat.divisors m).card :=
              le_trans (evalTrunc_pow_le n hxpos.le _ _)
                (pow_le_pow_left₀ (evalTrunc_nonneg n hxpos.le _) h4 _)
            rwa [hxm] at h5
  have ha_pos : (0 : ℝ) < (OMA.S_oeis_a320238.a n : ℝ) := Nat.cast_pos.mpr (a_pos hn)
  have hlog := Real.log_le_log (mul_pos ha_pos (pow_pos hxpos n)) ha_le
  rw [Real.log_mul ha_pos.ne' (pow_pos hxpos n).ne', Real.log_pow, Real.log_exp] at hlog
  rw [Real.log_prod (fun m hm => by
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmt : 0 < (m : ℝ) * t := mul_pos (Nat.cast_pos.mpr hm1) ht
    have h1m : 0 < 1 - Real.exp (-(m : ℝ) * t) := by
      rw [sub_pos, Real.exp_lt_one_iff]; linarith
    exact pow_ne_zero _ (mul_ne_zero (by positivity) (pow_ne_zero 2 (div_ne_zero one_ne_zero h1m.ne'))))] at hlog
  have hsum_eq : ∑ m ∈ Finset.Icc 1 n,
        Real.log (((1 + Real.exp (-(m : ℝ) * t)) * (1 / (1 - Real.exp (-(m : ℝ) * t))) ^ 2) ^ (Nat.divisors m).card) =
      (∑ m ∈ Finset.Icc 1 n, ((Nat.divisors m).card : ℝ) * Real.log (1 + Real.exp (-(m : ℝ) * t))) +
        2 * (∑ m ∈ Finset.Icc 1 n, ((Nat.divisors m).card : ℝ) * (-Real.log (1 - Real.exp (-(m : ℝ) * t)))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmt : 0 < (m : ℝ) * t := mul_pos (Nat.cast_pos.mpr hm1) ht
    have h1m : 0 < 1 - Real.exp (-(m : ℝ) * t) := by
      rw [sub_pos, Real.exp_lt_one_iff]; linarith
    rw [Real.log_pow, Real.log_mul (by positivity) (pow_ne_zero 2 (div_ne_zero one_ne_zero h1m.ne')),
      Real.log_pow, Real.log_div one_ne_zero h1m.ne', Real.log_one, zero_sub]
    push_cast; ring
  rw [hsum_eq] at hlog
  linarith

private lemma log_choose_ge_exp (N : ℕ) {u : ℝ} (hu : 0 < u) :
    let k := Nat.floor (((N : ℝ) + 1) / (Real.exp u + 1))
    k ≤ N ∧
      (N : ℝ) * Real.log (1 + Real.exp (-u)) + (k : ℝ) * u - Real.log ((N : ℝ) + 1) ≤
        Real.log ((N.choose k : ℕ) : ℝ) := by
  intro k
  set p : ℝ := 1 / (Real.exp u + 1)
  have hexp_gt : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := by
    simp only [p]
    rw [div_lt_one (by linarith)]
    linarith
  have h1p : 0 < 1 - p := by linarith
  have hk_lt : k < N + 1 := by
    apply Nat.floor_lt (by positivity) |>.mpr
    have : ((N : ℝ) + 1) / (Real.exp u + 1) < (N : ℝ) + 1 := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    exact_mod_cast this
  have hkN : k ≤ N := by omega
  refine ⟨hkN, ?_⟩
  let w : ℕ → ℝ := fun j => (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j)
  have hw_nn : ∀ j, 0 ≤ w j := fun j => by positivity
  have hratio : ∀ j < N, ((j : ℝ) + 1) * (1 - p) * w (j + 1) = ((N : ℝ) - j) * p * w j := by
    intro j hj
    have hch : (N.choose (j + 1) : ℝ) * ((j : ℝ) + 1) = (N.choose j : ℝ) * ((N : ℝ) - j) := by
      have hnat := Nat.choose_succ_right_eq N j
      have hcast : ((N.choose (j + 1) * (j + 1) : ℕ) : ℝ) = ((N.choose j * (N - j) : ℕ) : ℝ) :=
        congr_arg Nat.cast hnat
      push_cast [Nat.cast_sub hj.le] at hcast
      exact hcast
    have hsub : N - j = (N - (j + 1)) + 1 := by omega
    simp only [w]
    rw [pow_succ p j, hsub, pow_succ (1 - p) (N - (j + 1))]
    calc ((j : ℝ) + 1) * (1 - p) * ((N.choose (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (N - (j + 1)))
        = ((N.choose (j + 1) : ℝ) * ((j : ℝ) + 1)) * (p ^ j * p * (1 - p) ^ (N - (j + 1)) * (1 - p)) := by ring
      _ = ((N.choose j : ℝ) * ((N : ℝ) - j)) * (p ^ j * p * (1 - p) ^ (N - (j + 1)) * (1 - p)) := by rw [hch]
      _ = ((N : ℝ) - j) * p * ((N.choose j : ℝ) * p ^ j * ((1 - p) ^ (N - (j + 1)) * (1 - p))) := by ring
  have hinc : ∀ j < k, w j ≤ w (j + 1) := by
    intro j hj
    have hjN : j < N := by omega
    have hj1 : ((j : ℝ) + 1) ≤ ((N : ℝ) + 1) * p := by
      have h1 : (j + 1 : ℕ) ≤ k := by omega
      have h2 : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr h1
      have h3 : (k : ℝ) ≤ ((N : ℝ) + 1) / (Real.exp u + 1) := Nat.floor_le (by positivity)
      have h4 : ((N : ℝ) + 1) / (Real.exp u + 1) = ((N : ℝ) + 1) * p := by simp [p, div_eq_mul_inv]
      push_cast at h2; linarith
    have hcoef : ((j : ℝ) + 1) * (1 - p) ≤ ((N : ℝ) - j) * p := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcoef (hw_nn j)
    rw [← hratio j hjN] at hmul
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hdec : ∀ j, k ≤ j → j < N → w (j + 1) ≤ w j := by
    intro j hkj hjN
    have hj1 : ((N : ℝ) + 1) * p < (j : ℝ) + 1 := by
      have h1 : ((N : ℝ) + 1) / (Real.exp u + 1) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (k : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hkj
      have h3 : ((N : ℝ) + 1) / (Real.exp u + 1) = ((N : ℝ) + 1) * p := by simp [p, div_eq_mul_inv]
      linarith
    have hcoef : ((N : ℝ) - j) * p ≤ ((j : ℝ) + 1) * (1 - p) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcoef (hw_nn j)
    rw [← hratio j hjN] at hmul
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hmax : ∀ j ≤ N, w j ≤ w k := by
    intro j hjN
    by_cases hjk : j ≤ k
    · have hup : ∀ d : ℕ, j + d ≤ k → w j ≤ w (j + d) := by
        intro d; induction d with
        | zero => intro _; exact le_rfl
        | succ d ih => intro hd; exact le_trans (ih (by omega)) (hinc (j + d) (by omega))
      simpa [Nat.add_sub_cancel' hjk] using hup (k - j) (by omega)
    · have hkj : k ≤ j := by omega
      have hdn : ∀ d : ℕ, k + d ≤ N → w (k + d) ≤ w k := by
        intro d; induction d with
        | zero => intro _; exact le_rfl
        | succ d ih => intro hd; exact le_trans (hdec (k + d) (by omega) (by omega)) (ih (by omega))
      simpa [Nat.add_sub_cancel' hkj] using hdn (j - k) (by omega)
  have hsum1 : ∑ j ∈ Finset.range (N + 1), w j = 1 := by
    have := add_pow p (1 - p) N
    rw [add_sub_cancel, one_pow] at this
    rw [this]
    apply Finset.sum_congr rfl; intro j _
    simp only [w]; ring
  have hwk : 1 / ((N : ℝ) + 1) ≤ w k := by
    have hle : (1 : ℝ) ≤ ((N : ℝ) + 1) * w k := by
      calc (1 : ℝ) = ∑ j ∈ Finset.range (N + 1), w j := hsum1.symm
        _ ≤ ∑ _j ∈ Finset.range (N + 1), w k :=
            Finset.sum_le_sum fun j hj => hmax j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        _ = ((N : ℝ) + 1) * w k := by simp [Finset.sum_const, nsmul_eq_mul]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hp_eq : p = Real.exp (-u) / (1 + Real.exp (-u)) := by
    simp only [p, Real.exp_neg]
    have hpos := Real.exp_pos u
    field_simp [hpos.ne', (by positivity : Real.exp u + 1 ≠ 0)]
  have h1p_eq : 1 - p = 1 / (1 + Real.exp (-u)) := by
    simp only [p, Real.exp_neg]
    have hpos := Real.exp_pos u
    field_simp [hpos.ne', (by positivity : Real.exp u + 1 ≠ 0)]
    ring
  have hpow_eq : p ^ k * (1 - p) ^ (N - k) =
      Real.exp (-(k : ℝ) * u) / (1 + Real.exp (-u)) ^ N := by
    rw [h1p_eq, hp_eq, div_pow, div_pow, one_pow, div_mul_div_comm, mul_one, ← pow_add,
      Nat.add_sub_cancel' hkN, ← Real.exp_nat_mul]
    congr 2; ring
  have hchoose_ge : (1 + Real.exp (-u)) ^ N * Real.exp ((k : ℝ) * u) / ((N : ℝ) + 1) ≤
      ((N.choose k : ℕ) : ℝ) := by
    have hwk' : 1 / ((N : ℝ) + 1) ≤
        ((N.choose k : ℕ) : ℝ) * (Real.exp (-(k : ℝ) * u) / (1 + Real.exp (-u)) ^ N) := by
      simpa only [w, mul_assoc, hpow_eq] using hwk
    have hden_pos : 0 < (1 + Real.exp (-u)) ^ N := by positivity
    have hexp_pos : 0 < Real.exp ((k : ℝ) * u) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right hwk' (mul_pos hden_pos hexp_pos).le
    have hlhs : 1 / ((N : ℝ) + 1) * ((1 + Real.exp (-u)) ^ N * Real.exp ((k : ℝ) * u)) =
        (1 + Real.exp (-u)) ^ N * Real.exp ((k : ℝ) * u) / ((N : ℝ) + 1) := by ring
    have hrhs : ((N.choose k : ℕ) : ℝ) * (Real.exp (-(k : ℝ) * u) / (1 + Real.exp (-u)) ^ N) *
        ((1 + Real.exp (-u)) ^ N * Real.exp ((k : ℝ) * u)) = ((N.choose k : ℕ) : ℝ) := by
      have h1 : Real.exp (-(k : ℝ) * u) * Real.exp ((k : ℝ) * u) = 1 := by
        rw [← Real.exp_add]; simp
      calc ((N.choose k : ℕ) : ℝ) * (Real.exp (-(k : ℝ) * u) / (1 + Real.exp (-u)) ^ N) *
            ((1 + Real.exp (-u)) ^ N * Real.exp ((k : ℝ) * u))
          = ((N.choose k : ℕ) : ℝ) * (Real.exp (-(k : ℝ) * u) * Real.exp ((k : ℝ) * u)) *
            ((1 + Real.exp (-u)) ^ N / (1 + Real.exp (-u)) ^ N) := by ring
        _ = ((N.choose k : ℕ) : ℝ) := by rw [h1, div_self hden_pos.ne']; ring
    linarith
  have hlog := Real.log_le_log (by positivity) hchoose_ge
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_pow, Real.log_exp] at hlog
  exact hlog

private noncomputable def negbinW (N : ℕ) (q : ℝ) (r : ℕ) : ℝ :=
  (((N - 1 + r).choose r : ℕ) : ℝ) * q ^ r * (1 - q) ^ N

private lemma negbinW_nonneg (N : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (r : ℕ) :
    0 ≤ negbinW N q r := by
  unfold negbinW
  have h1q : 0 ≤ 1 - q := by linarith
  positivity

private lemma negbinW_succ_eq (N : ℕ) (hN : 1 ≤ N) (q : ℝ) (r : ℕ) :
    negbinW (N + 1) q r = ∑ j ∈ Finset.range (r + 1), negbinW N q j * negbinW 1 q (r - j) := by
  unfold negbinW
  have hsub1 : N + 1 - 1 + r = (N - 1) + 1 + r := by omega
  have hhs : ((N + 1 - 1 + r).choose r : ℝ) = ∑ j ∈ Finset.range (r + 1), ((N - 1 + j).choose j : ℝ) := by
    rw [hsub1, ← hockey_stick (N - 1) r, Nat.cast_sum]
  rw [hhs, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j hj
  have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hq : q ^ r = q ^ j * q ^ (r - j) := by rw [← pow_add, Nat.add_sub_cancel' hjr]
  rw [hq, pow_succ (1 - q) N]
  simp only [Nat.sub_self, zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_one]
  ring

private lemma negbinW_sum_le_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∀ N : ℕ, 1 ≤ N → ∀ L : ℕ, ∑ r ∈ Finset.range (L + 1), negbinW N q r ≤ 1 := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    intro L
    have heq : ∑ r ∈ Finset.range (L + 1), negbinW 1 q r =
        (1 - q) * ∑ r ∈ Finset.range (L + 1), q ^ r := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
      unfold negbinW; simp only [Nat.sub_self, zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_one]; ring
    rw [heq, geom_sum_eq hq1.ne]
    have h1q : 1 - q ≠ 0 := by linarith
    have hq1' : q - 1 ≠ 0 := by linarith
    have hsimp : (1 - q) * ((q ^ (L + 1) - 1) / (q - 1)) = 1 - q ^ (L + 1) := by
      field_simp [hq1']; ring
    rw [hsimp]
    linarith [pow_nonneg hq0 (L + 1)]
  | succ N hN ih =>
    intro L
    have hconv : ∑ r ∈ Finset.range (L + 1), negbinW (N + 1) q r ≤
        (∑ j ∈ Finset.range (L + 1), negbinW N q j) * (∑ d ∈ Finset.range (L + 1), negbinW 1 q d) := by
      have hl : ∑ r ∈ Finset.range (L + 1), negbinW (N + 1) q r =
          ∑ p ∈ (Finset.range (L + 1)).sigma (fun r => Finset.range (r + 1)),
            negbinW N q p.2 * negbinW 1 q (p.1 - p.2) := by
        rw [Finset.sum_sigma]
        apply Finset.sum_congr rfl; intro r _
        exact negbinW_succ_eq N hN q r
      have hr : (∑ j ∈ Finset.range (L + 1), negbinW N q j) * (∑ d ∈ Finset.range (L + 1), negbinW 1 q d) =
          ∑ jd ∈ Finset.range (L + 1) ×ˢ Finset.range (L + 1), negbinW N q jd.1 * negbinW 1 q jd.2 := by
        rw [Finset.sum_product, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.mul_sum]
      rw [hl, hr]
      let S := (Finset.range (L + 1)).sigma (fun r => Finset.range (r + 1))
      have himg : ∑ p ∈ S, negbinW N q p.2 * negbinW 1 q (p.1 - p.2) =
          ∑ jd ∈ S.image (fun p => (p.2, p.1 - p.2)), negbinW N q jd.1 * negbinW 1 q jd.2 := by
        symm
        refine Finset.sum_image ?_
        intro ⟨r1, j1⟩ hp1 ⟨r2, j2⟩ hp2 heq
        simp only [S, Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp1 hp2
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, hd⟩
        have hr12 : r1 = r2 := by omega
        subst hr12; rfl
      rw [himg]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro jd hjd
        rcases Finset.mem_image.mp hjd with ⟨⟨r, j⟩, hp, rfl⟩
        simp only [S, Finset.mem_sigma, Finset.mem_range] at hp
        simp only [Finset.mem_product, Finset.mem_range]; omega
      · intro jd _ _; exact mul_nonneg (negbinW_nonneg N hq0 hq1 _) (negbinW_nonneg 1 hq0 hq1 _)
    have h1 : ∑ d ∈ Finset.range (L + 1), negbinW 1 q d ≤ 1 := by
      have heq : ∑ d ∈ Finset.range (L + 1), negbinW 1 q d =
          (1 - q) * ∑ d ∈ Finset.range (L + 1), q ^ d := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _
        unfold negbinW; simp only [Nat.sub_self, zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_one]; ring
      rw [heq, geom_sum_eq hq1.ne]
      have hsimp : (1 - q) * ((q ^ (L + 1) - 1) / (q - 1)) = 1 - q ^ (L + 1) := by
        field_simp [show q - 1 ≠ 0 by linarith]; ring
      rw [hsimp]; linarith [pow_nonneg hq0 (L + 1)]
    have hnn1 : 0 ≤ ∑ d ∈ Finset.range (L + 1), negbinW 1 q d :=
      Finset.sum_nonneg fun d _ => negbinW_nonneg 1 hq0 hq1 d
    calc ∑ r ∈ Finset.range (L + 1), negbinW (N + 1) q r
        ≤ (∑ j ∈ Finset.range (L + 1), negbinW N q j) * (∑ d ∈ Finset.range (L + 1), negbinW 1 q d) := hconv
      _ ≤ 1 * 1 := mul_le_mul (ih L) h1 hnn1 zero_le_one
      _ = 1 := one_mul 1

private lemma tendsto_negbinW_sum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∀ N : ℕ, 1 ≤ N → Tendsto (fun L : ℕ => ∑ r ∈ Finset.range (L + 1), negbinW N q r) atTop (𝓝 1) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    have heq : ∀ L : ℕ, ∑ r ∈ Finset.range (L + 1), negbinW 1 q r = 1 - q ^ (L + 1) := by
      intro L
      have h1 : ∑ r ∈ Finset.range (L + 1), negbinW 1 q r =
          (1 - q) * ∑ r ∈ Finset.range (L + 1), q ^ r := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
        unfold negbinW; simp only [Nat.sub_self, zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_one]; ring
      rw [h1, geom_sum_eq hq1.ne]
      field_simp [show q - 1 ≠ 0 by linarith]; ring
    simp_rw [heq]
    have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp (tendsto_add_atTop_nat 1)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hp
  | succ N hN ih =>
    have hbase : Tendsto (fun L : ℕ => ∑ r ∈ Finset.range (L + 1), negbinW 1 q r) atTop (𝓝 1) := by
      have heq : ∀ L : ℕ, ∑ r ∈ Finset.range (L + 1), negbinW 1 q r = 1 - q ^ (L + 1) := by
        intro L
        have h1 : ∑ r ∈ Finset.range (L + 1), negbinW 1 q r =
            (1 - q) * ∑ r ∈ Finset.range (L + 1), q ^ r := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
          unfold negbinW; simp only [Nat.sub_self, zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_one]; ring
        rw [h1, geom_sum_eq hq1.ne]
        field_simp [show q - 1 ≠ 0 by linarith]; ring
      simp_rw [heq]
      have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp (tendsto_add_atTop_nat 1)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hp
    have hdiv2 : Tendsto (fun L : ℕ => L / 2) atTop atTop := by
      rw [tendsto_atTop_atTop]; intro b; exact ⟨2 * b, fun L hL => by omega⟩
    have hlow_lim : Tendsto (fun L : ℕ =>
        (∑ j ∈ Finset.range (L / 2 + 1), negbinW N q j) *
          (∑ d ∈ Finset.range (L / 2 + 1), negbinW 1 q d)) atTop (𝓝 1) := by
      simpa using (ih.comp hdiv2).mul (hbase.comp hdiv2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim tendsto_const_nhds ?_ ?_
    · intro L
      dsimp only
      set M := L / 2
      have h2M : 2 * M ≤ L := by omega
      have hl : (∑ j ∈ Finset.range (M + 1), negbinW N q j) * (∑ d ∈ Finset.range (M + 1), negbinW 1 q d) =
          ∑ jd ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1), negbinW N q jd.1 * negbinW 1 q jd.2 := by
        rw [Finset.sum_product, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.mul_sum]
      have hr : ∑ r ∈ Finset.range (L + 1), negbinW (N + 1) q r =
          ∑ p ∈ (Finset.range (L + 1)).sigma (fun r => Finset.range (r + 1)),
            negbinW N q p.2 * negbinW 1 q (p.1 - p.2) := by
        rw [Finset.sum_sigma]
        apply Finset.sum_congr rfl; intro r _
        exact negbinW_succ_eq N hN q r
      rw [hl, hr]
      let P := Finset.range (M + 1) ×ˢ Finset.range (M + 1)
      have himg : ∑ jd ∈ P, negbinW N q jd.1 * negbinW 1 q jd.2 =
          ∑ p ∈ P.image (fun jd => (⟨jd.1 + jd.2, jd.1⟩ : (r : ℕ) × ℕ)),
            negbinW N q p.2 * negbinW 1 q (p.1 - p.2) := by
        symm
        rw [Finset.sum_image]
        · apply Finset.sum_congr rfl; intro ⟨j, d⟩ _; simp
        · intro ⟨j1, d1⟩ _ ⟨j2, d2⟩ _ heq
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          rcases heq with ⟨hsum, rfl⟩
          have : d1 = d2 := by omega
          subst this; rfl
      rw [himg]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        rcases Finset.mem_image.mp hp with ⟨⟨j, d⟩, hjd, rfl⟩
        simp only [P, Finset.mem_product, Finset.mem_range] at hjd
        simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · intro p _ _; exact mul_nonneg (negbinW_nonneg N hq0 hq1 _) (negbinW_nonneg 1 hq0 hq1 _)
    · intro L
      exact negbinW_sum_le_one hq0 hq1 (N + 1) (by omega) L

private lemma log_negbin_ge_exp {N : ℕ} (hN : 1 ≤ N) {u : ℝ} (hu : 0 < u) :
    let r0 := Nat.floor (((N : ℝ) - 1) / (Real.exp u - 1))
    let μ := (N : ℝ) / (Real.exp u - 1)
    (N : ℝ) * (-Real.log (1 - Real.exp (-u))) + (r0 : ℝ) * u - Real.log (4 * μ + 4) ≤
      Real.log (((N - 1 + r0).choose r0 : ℕ) : ℝ) := by
  intro r0 μ
  set q := Real.exp (-u)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1q : 0 < 1 - q := by linarith
  have hexp_gt : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
  have hq_div : q / (1 - q) = 1 / (Real.exp u - 1) := by
    simp only [q, Real.exp_neg]
    have hpos : 0 < Real.exp u := by linarith
    field_simp [hpos.ne', (sub_pos.mpr hexp_gt).ne']
  have hμ_eq : μ = (N : ℝ) * q / (1 - q) := by
    simp only [μ]; rw [mul_div_assoc, hq_div]; ring
  have hμ_nn : 0 ≤ μ := by
    simp only [μ]; exact div_nonneg (Nat.cast_nonneg N) (sub_pos.mpr hexp_gt).le
  have hr0_arg : ((N : ℝ) - 1) / (Real.exp u - 1) = ((N : ℝ) - 1) * q / (1 - q) := by
    rw [mul_div_assoc, hq_div]; ring
  have hN1_nn : 0 ≤ (N : ℝ) - 1 := by
    have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN; linarith
  -- Ratio identity: (r + 1) * negbinW N q (r + 1) = (N + r) * q * negbinW N q r
  have hratio : ∀ r : ℕ, ((r : ℝ) + 1) * negbinW N q (r + 1) = ((N : ℝ) + r) * q * negbinW N q r := by
    intro r
    have hnat : (N - 1 + (r + 1)).choose (r + 1) * (r + 1) = (N - 1 + r).choose r * (N + r) := by
      have h5 : N - 1 + (r + 1) = (N - 1 + r) + 1 := by omega
      rw [h5, Nat.choose_succ_succ, Nat.add_mul, Nat.choose_succ_right_eq]
      have h6 : N - 1 + r - r = N - 1 := by omega
      rw [h6, ← Nat.mul_add]
      congr 1; omega
    have hcast : (((N - 1 + (r + 1)).choose (r + 1) : ℕ) : ℝ) * ((r : ℝ) + 1) =
        (((N - 1 + r).choose r : ℕ) : ℝ) * ((N : ℝ) + r) := by
      exact_mod_cast hnat
    unfold negbinW
    rw [pow_succ q r]
    calc ((r : ℝ) + 1) * ((((N - 1 + (r + 1)).choose (r + 1) : ℕ) : ℝ) * (q ^ r * q) * (1 - q) ^ N)
        = ((((N - 1 + (r + 1)).choose (r + 1) : ℕ) : ℝ) * ((r : ℝ) + 1)) * (q ^ r * q * (1 - q) ^ N) := by ring
      _ = ((((N - 1 + r).choose r : ℕ) : ℝ) * ((N : ℝ) + r)) * (q ^ r * q * (1 - q) ^ N) := by rw [hcast]
      _ = ((N : ℝ) + r) * q * ((((N - 1 + r).choose r : ℕ) : ℝ) * q ^ r * (1 - q) ^ N) := by ring
  -- Unimodality around r0
  have hinc : ∀ r < r0, negbinW N q r ≤ negbinW N q (r + 1) := by
    intro r hr
    have hr1 : ((r : ℝ) + 1) ≤ ((N : ℝ) - 1) * q / (1 - q) := by
      have h1 : (r + 1 : ℕ) ≤ r0 := by omega
      have h2 : ((r + 1 : ℕ) : ℝ) ≤ (r0 : ℝ) := Nat.cast_le.mpr h1
      have h3 : (r0 : ℝ) ≤ ((N : ℝ) - 1) / (Real.exp u - 1) :=
        Nat.floor_le (div_nonneg hN1_nn (sub_pos.mpr hexp_gt).le)
      push_cast at h2; rw [← hr0_arg]; linarith
    have hcoef : ((r : ℝ) + 1) ≤ ((N : ℝ) + r) * q := by
      have hmul := (le_div_iff₀ h1q).mp hr1
      linarith
    have h1 := mul_le_mul_of_nonneg_right hcoef (negbinW_nonneg N hq0.le hq1 r)
    rw [← hratio r] at h1
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hdec : ∀ r, r0 ≤ r → negbinW N q (r + 1) ≤ negbinW N q r := by
    intro r hr
    have hr1 : ((N : ℝ) - 1) * q / (1 - q) < (r : ℝ) + 1 := by
      have h1 : ((N : ℝ) - 1) / (Real.exp u - 1) < (r0 : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (r0 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
      rw [← hr0_arg]; linarith
    have hcoef : ((N : ℝ) + r) * q ≤ (r : ℝ) + 1 := by
      have hmul := (div_lt_iff₀ h1q).mp hr1
      linarith
    have h1 := mul_le_mul_of_nonneg_right hcoef (negbinW_nonneg N hq0.le hq1 r)
    rw [← hratio r] at h1
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hmax : ∀ r : ℕ, negbinW N q r ≤ negbinW N q r0 := by
    intro r
    by_cases hrr : r ≤ r0
    · have hup : ∀ d : ℕ, r + d ≤ r0 → negbinW N q r ≤ negbinW N q (r + d) := by
        intro d; induction d with
        | zero => intro _; exact le_rfl
        | succ d ih => intro hd; exact le_trans (ih (by omega)) (hinc (r + d) (by omega))
      simpa [Nat.add_sub_cancel' hrr] using hup (r0 - r) (by omega)
    · have hrr' : r0 ≤ r := by omega
      have hdn : ∀ d : ℕ, negbinW N q (r0 + d) ≤ negbinW N q r0 := by
        intro d; induction d with
        | zero => exact le_rfl
        | succ d ih => exact le_trans (hdec (r0 + d) (by omega)) ih
      simpa [Nat.add_sub_cancel' hrr'] using hdn (r - r0)
  -- Mean bound: ∑_{r=0}^L r * negbinW N q r ≤ μ
  have hmean_term : ∀ r : ℕ, ((r + 1 : ℕ) : ℝ) * negbinW N q (r + 1) = μ * negbinW (N + 1) q r := by
    intro r
    have hnat : (N - 1 + (r + 1)).choose (r + 1) * (r + 1) = (N + 1 - 1 + r).choose r * N := by
      have h1 := Nat.choose_succ_right_eq (N - 1 + (r + 1)) r
      have h2 : N - 1 + (r + 1) - r = N := by omega
      have h3 : N - 1 + (r + 1) = N + 1 - 1 + r := by omega
      rw [h2] at h1; rw [h3] at h1 ⊢; exact h1
    have hcast : (((N - 1 + (r + 1)).choose (r + 1) : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) =
        (((N + 1 - 1 + r).choose r : ℕ) : ℝ) * (N : ℝ) := by exact_mod_cast hnat
    unfold negbinW
    rw [hμ_eq, pow_succ q r, pow_succ (1 - q) N]
    calc ((r + 1 : ℕ) : ℝ) * ((((N - 1 + (r + 1)).choose (r + 1) : ℕ) : ℝ) * (q ^ r * q) * (1 - q) ^ N)
        = ((((N - 1 + (r + 1)).choose (r + 1) : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) * (q ^ r * q * (1 - q) ^ N) := by ring
      _ = ((((N + 1 - 1 + r).choose r : ℕ) : ℝ) * (N : ℝ)) * (q ^ r * q * (1 - q) ^ N) := by rw [hcast]
      _ = (N : ℝ) * q / (1 - q) * ((((N + 1 - 1 + r).choose r : ℕ) : ℝ) * q ^ r * ((1 - q) ^ N * (1 - q))) := by
          field_simp [h1q.ne']
  have hmean_le : ∀ L : ℕ, ∑ r ∈ Finset.range (L + 1), (r : ℝ) * negbinW N q r ≤ μ := by
    intro L
    cases L with
    | zero => simpa using hμ_nn
    | succ L =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      simp_rw [hmean_term, ← Finset.mul_sum]
      calc μ * ∑ r ∈ Finset.range (L + 1), negbinW (N + 1) q r
          ≤ μ * 1 := mul_le_mul_of_nonneg_left (negbinW_sum_le_one hq0.le hq1 (N + 1) (by omega) L) hμ_nn
        _ = μ := mul_one μ
  -- Markov's inequality at K = ⌊2 μ⌋ + 1
  set K : ℕ := Nat.floor (2 * μ) + 1
  have hK_gt : 2 * μ < (K : ℝ) := by
    simp only [K, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one (2 * μ)
  have hK_le : (K : ℝ) ≤ 2 * μ + 1 := by
    simp only [K, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (by linarith : 0 ≤ 2 * μ)]
  have hK_pos : (0 : ℝ) < K := by linarith
  have hhead_ge : ∀ L : ℕ, K ≤ L →
      (∑ r ∈ Finset.range (L + 1), negbinW N q r) - 1 / 2 ≤ ∑ r ∈ Finset.range (K + 1), negbinW N q r := by
    intro L hKL
    have hsplit : ∑ r ∈ Finset.range (L + 1), negbinW N q r =
        (∑ r ∈ Finset.range (K + 1), negbinW N q r) + ∑ r ∈ Finset.Ico (K + 1) (L + 1), negbinW N q r := by
      have hu : Finset.range (L + 1) = Finset.range (K + 1) ∪ Finset.Ico (K + 1) (L + 1) := by
        ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hd : Disjoint (Finset.range (K + 1)) (Finset.Ico (K + 1) (L + 1)) := by
        rw [Finset.disjoint_left]; intro r h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hu, Finset.sum_union hd]
    have htail : ∑ r ∈ Finset.Ico (K + 1) (L + 1), negbinW N q r ≤ 1 / 2 := by
      have h1 : (K : ℝ) * ∑ r ∈ Finset.Ico (K + 1) (L + 1), negbinW N q r ≤
          ∑ r ∈ Finset.Ico (K + 1) (L + 1), (r : ℝ) * negbinW N q r := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro r hr
        have hKr : (K : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (by have := (Finset.mem_Ico.mp hr).1; omega)
        exact mul_le_mul_of_nonneg_right hKr (negbinW_nonneg N hq0.le hq1 r)
      have h2 : ∑ r ∈ Finset.Ico (K + 1) (L + 1), (r : ℝ) * negbinW N q r ≤
          ∑ r ∈ Finset.range (L + 1), (r : ℝ) * negbinW N q r := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro r hr; simp only [Finset.mem_Ico, Finset.mem_range] at hr ⊢; omega
        · intro r _ _; exact mul_nonneg (Nat.cast_nonneg r) (negbinW_nonneg N hq0.le hq1 r)
      have h3 : (K : ℝ) * ∑ r ∈ Finset.Ico (K + 1) (L + 1), negbinW N q r ≤ μ :=
        le_trans h1 (le_trans h2 (hmean_le L))
      have h4 : ∑ r ∈ Finset.Ico (K + 1) (L + 1), negbinW N q r ≤ μ / (K : ℝ) :=
        (le_div_iff₀ hK_pos).mpr (by linarith)
      have h5 : μ / (K : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hK_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      linarith
    linarith
  have hsumK_ge : (1 / 2 : ℝ) ≤ ∑ r ∈ Finset.range (K + 1), negbinW N q r := by
    have hlim := (tendsto_negbinW_sum hq0.le hq1 N hN).sub (tendsto_const_nhds (x := (1 / 2 : ℝ)))
    have hev : ∀ᶠ L : ℕ in atTop,
        (∑ r ∈ Finset.range (L + 1), negbinW N q r) - 1 / 2 ≤ ∑ r ∈ Finset.range (K + 1), negbinW N q r := by
      filter_upwards [eventually_ge_atTop K] with L hKL
      exact hhead_ge L hKL
    have hle := le_of_tendsto hlim hev
    linarith
  have hw_ge : 1 / (4 * μ + 4) ≤ negbinW N q r0 := by
    have hle1 : (1 / 2 : ℝ) ≤ ((K : ℝ) + 1) * negbinW N q r0 := by
      calc (1 / 2 : ℝ) ≤ ∑ r ∈ Finset.range (K + 1), negbinW N q r := hsumK_ge
        _ ≤ ∑ _r ∈ Finset.range (K + 1), negbinW N q r0 := Finset.sum_le_sum fun r _ => hmax r
        _ = ((K : ℝ) + 1) * negbinW N q r0 := by simp [Finset.sum_const, nsmul_eq_mul]
    have hle2 : ((K : ℝ) + 1) * negbinW N q r0 ≤ (2 * μ + 2) * negbinW N q r0 :=
      mul_le_mul_of_nonneg_right (by linarith) (negbinW_nonneg N hq0.le hq1 r0)
    have hle3 : 1 ≤ (4 * μ + 4) * negbinW N q r0 := by linarith
    exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hchoose_ge : (1 / (1 - q)) ^ N * Real.exp ((r0 : ℝ) * u) / (4 * μ + 4) ≤
      (((N - 1 + r0).choose r0 : ℕ) : ℝ) := by
    have hden_pos : 0 < (1 - q) ^ N := pow_pos h1q N
    have hqr0 : q ^ r0 = Real.exp (-(r0 : ℝ) * u) := by
      simp only [q, ← Real.exp_nat_mul]; congr 1; ring
    have hw_eq : negbinW N q r0 = (((N - 1 + r0).choose r0 : ℕ) : ℝ) * Real.exp (-(r0 : ℝ) * u) * (1 - q) ^ N := by
      unfold negbinW; rw [hqr0]
    rw [hw_eq] at hw_ge
    have hmul := mul_le_mul_of_nonneg_right hw_ge (mul_pos (pow_pos (div_pos one_pos h1q) N) (Real.exp_pos ((r0 : ℝ) * u))).le
    have hlhs : 1 / (4 * μ + 4) * ((1 / (1 - q)) ^ N * Real.exp ((r0 : ℝ) * u)) =
        (1 / (1 - q)) ^ N * Real.exp ((r0 : ℝ) * u) / (4 * μ + 4) := by ring
    have hrhs : (((N - 1 + r0).choose r0 : ℕ) : ℝ) * Real.exp (-(r0 : ℝ) * u) * (1 - q) ^ N *
        ((1 / (1 - q)) ^ N * Real.exp ((r0 : ℝ) * u)) = (((N - 1 + r0).choose r0 : ℕ) : ℝ) := by
      have h1 : Real.exp (-(r0 : ℝ) * u) * Real.exp ((r0 : ℝ) * u) = 1 := by
        rw [← Real.exp_add]; simp
      have h2 : (1 - q) ^ N * (1 / (1 - q)) ^ N = 1 := by
        rw [← mul_pow, mul_one_div_cancel h1q.ne', one_pow]
      calc (((N - 1 + r0).choose r0 : ℕ) : ℝ) * Real.exp (-(r0 : ℝ) * u) * (1 - q) ^ N *
            ((1 / (1 - q)) ^ N * Real.exp ((r0 : ℝ) * u))
          = (((N - 1 + r0).choose r0 : ℕ) : ℝ) * (Real.exp (-(r0 : ℝ) * u) * Real.exp ((r0 : ℝ) * u)) *
            ((1 - q) ^ N * (1 / (1 - q)) ^ N) := by ring
        _ = (((N - 1 + r0).choose r0 : ℕ) : ℝ) := by rw [h1, h2]; ring
    linarith
  have hlog := Real.log_le_log (by positivity) hchoose_ge
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_pow, Real.log_div one_ne_zero h1q.ne', Real.log_one, zero_sub, Real.log_exp] at hlog
  exact hlog

/-! ### Part 7: Asymptotic upper & lower bounds -/

private noncomputable def B (n : ℕ) : ℝ :=
  Real.pi * Real.sqrt (5 * (n : ℝ) * Real.log (n : ℝ) / 6)

private lemma tendsto_log_nat : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_div_nat : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simp only [pow_one, one_mul, add_zero] at h
  exact h.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_log_div_log :
    Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simp only [pow_one, one_mul, add_zero] at h
  exact h.comp tendsto_log_nat

private lemma tendsto_log_log_add_one_div_log :
    Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ) + 1) / Real.log (n : ℝ)) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
  have hshift : Tendsto (fun n : ℕ => Real.log (n : ℝ) + 1) atTop atTop :=
    tendsto_log_nat.atTop_add tendsto_const_nhds
  refine (h.comp hshift).congr (fun n => ?_)
  dsimp only [Function.comp_apply]
  rw [pow_one]
  ring_nf

private lemma tParam_props {c : ℝ} (hc : 0 < c) :
    let t : ℕ → ℝ := fun n => c * Real.pi * Real.sqrt (5 * Real.log (n : ℝ) / (24 * (n : ℝ)))
    Tendsto t atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (n : ℝ) * t n) atTop atTop ∧
    Tendsto (fun n : ℕ => Real.log (1 / t n) / Real.log (n : ℝ)) atTop (𝓝 (1 / 2)) ∧
    (∀ᶠ n : ℕ in atTop, 0 < t n ∧ t n ≤ 1 ∧ 0 < B n ∧
      (n : ℝ) * t n = (c / 2) * B n ∧
      t n * B n = (5 * c * Real.pi ^ 2 / 12) * Real.log (n : ℝ) ∧
      (t n) ^ 2 * (n : ℝ) = (5 * c ^ 2 * Real.pi ^ 2 / 24) * Real.log (n : ℝ)) := by
  intro t
  have hpi : 0 < Real.pi := Real.pi_pos
  have ht0 : Tendsto t atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 5 * Real.log (n : ℝ) / (24 * (n : ℝ))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => (5 / 24 : ℝ) * (Real.log (n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
        simpa using tendsto_log_div_nat.const_mul (5 / 24 : ℝ)
      exact h0.congr (fun n => by ring)
    have h2 := (h1.sqrt).const_mul (c * Real.pi)
    simpa [t] using h2
  have hnt_eq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * t n = (c / 2) * B n := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    simp only [t, B]
    have hsq1 : (n : ℝ) * Real.sqrt (5 * Real.log (n : ℝ) / (24 * (n : ℝ))) =
        Real.sqrt (5 * (n : ℝ) * Real.log (n : ℝ) / 24) := by
      calc (n : ℝ) * Real.sqrt (5 * Real.log (n : ℝ) / (24 * (n : ℝ)))
          = Real.sqrt ((n : ℝ) ^ 2) * Real.sqrt (5 * Real.log (n : ℝ) / (24 * (n : ℝ))) := by
            rw [Real.sqrt_sq hn_pos.le]
        _ = Real.sqrt ((n : ℝ) ^ 2 * (5 * Real.log (n : ℝ) / (24 * (n : ℝ)))) :=
            (Real.sqrt_mul (sq_nonneg _) _).symm
        _ = Real.sqrt (5 * (n : ℝ) * Real.log (n : ℝ) / 24) := by
            congr 1; field_simp [hn_pos.ne']
    have hsq2 : Real.sqrt (5 * (n : ℝ) * Real.log (n : ℝ) / 24) =
        Real.sqrt (5 * (n : ℝ) * Real.log (n : ℝ) / 6) / 2 := by
      rw [show 5 * (n : ℝ) * Real.log (n : ℝ) / 24 = (5 * (n : ℝ) * Real.log (n : ℝ) / 6) / 4 by ring,
        Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [mul_left_comm, hsq1, hsq2]; ring
  have hB_top : Tendsto B atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => 5 * (n : ℝ) * Real.log (n : ℝ) / 6) atTop atTop := by
      have h0 := (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ tendsto_log_nat).const_mul_atTop (by norm_num : (0 : ℝ) < 5 / 6)
      exact h0.congr (fun n => by ring)
    refine (tendsto_atTop_atTop_of_monotone Real.sqrt_monotone ?_).comp h1 |>.const_mul_atTop hpi
    intro b; exact ⟨b ^ 2, by rw [Real.sqrt_sq_eq_abs]; exact le_abs_self b⟩
  have hnt_top : Tendsto (fun n : ℕ => (n : ℝ) * t n) atTop atTop :=
    (hB_top.const_mul_atTop (by positivity : 0 < c / 2)).congr' (hnt_eq.mono fun _ h => h.symm)
  have hlog_inv_t : Tendsto (fun n : ℕ => Real.log (1 / t n) / Real.log (n : ℝ)) atTop (𝓝 (1 / 2)) := by
    have hconst : Tendsto (fun n : ℕ => (Real.log (1 / (c * Real.pi)) + (1 / 2) * Real.log (24 / 5)) / Real.log (n : ℝ))
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_log_nat
    have hcomb := (hconst.add (tendsto_const_nhds (x := (1 / 2 : ℝ)))).sub (tendsto_log_log_div_log.const_mul (1 / 2))
    have hlim : (0 : ℝ) + 1 / 2 - 1 / 2 * 0 = 1 / 2 := by ring
    rw [hlim] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have h1t_eq : 1 / t n = (1 / (c * Real.pi)) * Real.sqrt ((24 / 5 : ℝ) * (n : ℝ) / Real.log (n : ℝ)) := by
      simp only [t]
      rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity)]
      have hs1 : Real.sqrt (5 * Real.log (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hs2 : Real.sqrt (24 * (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hs3 : Real.sqrt (Real.log (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hlog_pos).ne'
      have hsq : Real.sqrt (24 * (n : ℝ) / 5) * Real.sqrt (5 * Real.log (n : ℝ)) =
          Real.sqrt (24 * (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
        congr 1; ring
      rw [show (24 / 5 : ℝ) * (n : ℝ) = 24 * (n : ℝ) / 5 by ring]
      field_simp [hc.ne', hpi.ne', hs1, hs2, hs3]
      linarith
    rw [h1t_eq, Real.log_mul (by positivity) (Real.sqrt_pos.mpr (by positivity)).ne',
      Real.log_sqrt (by positivity),
      Real.log_div (by positivity) hlog_pos.ne',
      Real.log_mul (by norm_num) hn_pos.ne']
    field_simp [hlog_pos.ne']; ring
  refine ⟨ht0, hnt_top, hlog_inv_t, ?_⟩
  filter_upwards [eventually_ge_atTop 3,
    eventually_atTop.mpr ((Metric.tendsto_atTop.mp ht0) 1 one_pos), hnt_eq] with n hn htsmall hnt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have htpos : 0 < t n := by
    simp only [t]; exact mul_pos (mul_pos hc hpi) (Real.sqrt_pos.mpr (by positivity))
  have ht1 : t n ≤ 1 := by
    have := (abs_lt.mp (by simpa [Real.dist_eq] using htsmall)).2; linarith
  have hBpos : 0 < B n := mul_pos hpi (Real.sqrt_pos.mpr (by positivity))
  have htB : t n * B n = (5 * c * Real.pi ^ 2 / 12) * Real.log (n : ℝ) := by
    simp only [t, B]
    have hsq : Real.sqrt (5 * Real.log (n : ℝ) / (24 * (n : ℝ))) * Real.sqrt (5 * (n : ℝ) * Real.log (n : ℝ) / 6) =
        5 * Real.log (n : ℝ) / 12 := by
      rw [← Real.sqrt_mul (by positivity)]
      have heq : 5 * Real.log (n : ℝ) / (24 * (n : ℝ)) * (5 * (n : ℝ) * Real.log (n : ℝ) / 6) =
          (5 * Real.log (n : ℝ) / 12) ^ 2 := by field_simp [hn_pos.ne']; ring
      rw [heq, Real.sqrt_sq (by positivity)]
    calc c * Real.pi * Real.sqrt (5 * Real.log (n : ℝ) / (24 * (n : ℝ))) *
          (Real.pi * Real.sqrt (5 * (n : ℝ) * Real.log (n : ℝ) / 6))
        = c * Real.pi ^ 2 * (Real.sqrt (5 * Real.log (n : ℝ) / (24 * (n : ℝ))) *
            Real.sqrt (5 * (n : ℝ) * Real.log (n : ℝ) / 6)) := by ring
      _ = c * Real.pi ^ 2 * (5 * Real.log (n : ℝ) / 12) := by rw [hsq]
      _ = (5 * c * Real.pi ^ 2 / 12) * Real.log (n : ℝ) := by ring
  have ht2n : (t n) ^ 2 * (n : ℝ) = (5 * c ^ 2 * Real.pi ^ 2 / 24) * Real.log (n : ℝ) := by
    simp only [t, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 5 * Real.log (n : ℝ) / (24 * (n : ℝ)))]
    field_simp [hn_pos.ne']
  exact ⟨htpos, ht1, hBpos, hnt, htB, ht2n⟩

private lemma upper_asymptotic {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, Real.log (OMA.S_oeis_a320238.a n : ℝ) / B n ≤ 1 + η := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set δ : ℝ := 5 * Real.pi ^ 2 * η / 96
  have hδ : 0 < δ := by positivity
  obtain ⟨K, hK1, _, hK_ub, _⟩ := exists_zeta_close hδ
  have hA_ex : ∃ A : ℝ, 0 ≤ A ∧ (2 * K : ℝ) * Real.exp (-A) ≤ δ := by
    refine ⟨max 0 (Real.log ((2 * K : ℝ) / δ)), le_max_left _ _, ?_⟩
    have h1 : Real.log ((2 * K : ℝ) / δ) ≤ max 0 (Real.log ((2 * K : ℝ) / δ)) := le_max_right _ _
    have h2 : Real.exp (-max 0 (Real.log ((2 * K : ℝ) / δ))) ≤ ((2 * K : ℝ) / δ)⁻¹ := by
      calc Real.exp (-max 0 (Real.log ((2 * K : ℝ) / δ)))
          ≤ Real.exp (-Real.log ((2 * K : ℝ) / δ)) := Real.exp_le_exp.mpr (by linarith)
        _ = ((2 * K : ℝ) / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * K)
    have h4 : (2 * K : ℝ) * ((2 * K : ℝ) / δ)⁻¹ = δ := by field_simp [hδ.ne', (by positivity : (2 * K : ℝ) ≠ 0)]
    linarith
  obtain ⟨A, hA0, hAe⟩ := hA_ex
  let t : ℕ → ℝ := fun n => 1 * Real.pi * Real.sqrt (5 * Real.log (n : ℝ) / (24 * (n : ℝ)))
  obtain ⟨_, hnt_top, hlog_inv, hprops⟩ := tParam_props (c := 1) one_pos
  set C := 5 * Real.pi ^ 2 / 12 + 2 * δ
  have hC_pos : 0 < C := by positivity
  have hlim_rhs : Tendsto (fun n : ℕ =>
      1 / 2 + (12 * C / (5 * Real.pi ^ 2)) * (Real.log (1 / t n) / Real.log (n : ℝ)) +
        (12 * (C + (2 * K + 10 : ℝ))) / (5 * Real.pi ^ 2 * Real.log (n : ℝ)))
      atTop (𝓝 (1 / 2 + (12 * C / (5 * Real.pi ^ 2)) * (1 / 2) + 0)) := by
    have h1 := (hlog_inv.const_mul (12 * C / (5 * Real.pi ^ 2))).const_add (1 / 2 : ℝ)
    have h2 : Tendsto (fun n : ℕ => (12 * (C + (2 * K + 10 : ℝ))) / (5 * Real.pi ^ 2 * Real.log (n : ℝ)))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_log_nat.const_mul_atTop (by positivity))
    exact h1.add h2
  have hlim_lt : 1 / 2 + (12 * C / (5 * Real.pi ^ 2)) * (1 / 2) + 0 < 1 + η := by
    have heq : 1 / 2 + (12 * C / (5 * Real.pi ^ 2)) * (1 / 2) + 0 = 1 + 12 * δ / (5 * Real.pi ^ 2) := by
      simp only [C]; field_simp [hpi.ne']; ring
    have heq2 : 12 * δ / (5 * Real.pi ^ 2) = η / 8 := by
      simp only [δ]; field_simp [hpi.ne']; ring
    linarith
  filter_upwards [eventually_ge_atTop 3, hprops, hnt_top.eventually_ge_atTop (A + 1),
    hlim_rhs.eventually (gt_mem_nhds hlim_lt)] with n hn hprop hntA hrhs_lt
  rcases hprop with ⟨htpos, ht1, hBpos, hnt_eq, htB, _⟩
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hub1 := a_upper_bound (by omega : 1 ≤ n) htpos
  have hub2 := (sum_log_exp_main_bounds htpos ht1 hA0 hK1 hntA).2
  have hub3 := (sum_neg_log_sub_exp_main_bounds (K := K) htpos ht1 hA0 hntA).2
  have hH_ub := (harmonic_floor_bounds htpos ht1).2
  have hH_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 (Nat.floor (1 / t n)), (1 : ℝ) / (j : ℝ) :=
    Finset.sum_nonneg fun j _ => by positivity
  have hC1 : altZeta (2 * K - 1) + (2 * K : ℝ) * Real.exp (-A) + 2 * (Real.pi ^ 2 / 6) ≤ C := by
    simp only [C]; linarith
  have hsum_le :
      (∑ m ∈ Finset.Icc 1 n, ((Nat.divisors m).card : ℝ) * Real.log (1 + Real.exp (-(m : ℝ) * t n))) +
      2 * (∑ m ∈ Finset.Icc 1 n, ((Nat.divisors m).card : ℝ) * (-Real.log (1 - Real.exp (-(m : ℝ) * t n)))) ≤
        C * ((Real.log (1 / t n) + 1) / t n) + (2 * K + 10 : ℝ) / t n := by
    have hmul := mul_le_mul hC1 (div_le_div_of_nonneg_right hH_ub htpos.le) (div_nonneg hH_nn htpos.le) hC_pos.le
    linarith [show ((2 * K + 2 : ℝ) / t n + 2 * (4 / t n)) = (2 * K + 10 : ℝ) / t n by ring]
  have hlog_le : Real.log (OMA.S_oeis_a320238.a n : ℝ) ≤
      (1 / 2) * B n + C * (Real.log (1 / t n) / t n) + (C + (2 * K + 10 : ℝ)) / t n := by
    linarith [hnt_eq, show C * ((Real.log (1 / t n) + 1) / t n) + (2 * K + 10 : ℝ) / t n =
      C * (Real.log (1 / t n) / t n) + (C + (2 * K + 10 : ℝ)) / t n by ring]
  have hdiv_le : Real.log (OMA.S_oeis_a320238.a n : ℝ) / B n ≤
      1 / 2 + (12 * C / (5 * Real.pi ^ 2)) * (Real.log (1 / t n) / Real.log (n : ℝ)) +
        (12 * (C + (2 * K + 10 : ℝ))) / (5 * Real.pi ^ 2 * Real.log (n : ℝ)) := by
    rw [div_le_iff₀ hBpos]
    have h1 : (1 / 2 + (12 * C / (5 * Real.pi ^ 2)) * (Real.log (1 / t n) / Real.log (n : ℝ)) +
        (12 * (C + (2 * K + 10 : ℝ))) / (5 * Real.pi ^ 2 * Real.log (n : ℝ))) * B n =
        (1 / 2) * B n + C * (Real.log (1 / t n) / t n) + (C + (2 * K + 10 : ℝ)) / t n := by
      have htB' : t n * B n = (5 * Real.pi ^ 2 / 12) * Real.log (n : ℝ) := by linarith [htB]
      have hB_eq : B n = (5 * Real.pi ^ 2 / 12) * Real.log (n : ℝ) / t n :=
        eq_div_of_mul_eq htpos.ne' (by linarith)
      rw [hB_eq]
      field_simp [htpos.ne', hpi.ne', hlog_pos.ne']
    linarith
  exact le_trans hdiv_le hrhs_lt.le

private lemma log_le_log_add_div {A0 x : ℝ} (hA0 : 0 < A0) (hx : 0 < x) :
    Real.log x ≤ Real.log A0 + x / A0 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hA0)
  rw [Real.log_div hx.ne' hA0.ne'] at h
  linarith

private lemma sum_divisors_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) := by
  have hre := sum_divisors_mul M (fun _ => (1 : ℝ))
  simp only [mul_one, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel] at hre
  rw [hre]
  calc ∑ j ∈ Finset.Icc 1 M, ((M / j : ℕ) : ℝ)
      ≤ ∑ j ∈ Finset.Icc 1 M, (M : ℝ) / (j : ℝ) := by
        apply Finset.sum_le_sum; intro j hj
        have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1
        rw [le_div_iff₀ hjpos]
        exact_mod_cast Nat.div_mul_le_self M j
    _ = (M : ℝ) * ∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (j : ℝ) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    _ ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (harmonic_bounds hM).2 (Nat.cast_nonneg M)

private lemma sum_divisors_div_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) / (m : ℝ) ≤ (Real.log (M : ℝ) + 1) ^ 2 := by
  have hre := sum_divisors_mul M (fun m => (1 : ℝ) / (m : ℝ))
  have hl : ∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) / (m : ℝ) =
      ∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) * ((1 : ℝ) / (m : ℝ)) := by
    apply Finset.sum_congr rfl; intro m _; ring
  rw [hl, hre]
  calc ∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 (M / j), (1 : ℝ) / ((j * k : ℕ) : ℝ)
      ≤ ∑ j ∈ Finset.Icc 1 M, ((1 : ℝ) / (j : ℝ)) * ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) := by
        apply Finset.sum_le_sum; intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        rw [Finset.mul_sum]
        calc ∑ k ∈ Finset.Icc 1 (M / j), (1 : ℝ) / ((j * k : ℕ) : ℝ)
            = ∑ k ∈ Finset.Icc 1 (M / j), (1 : ℝ) / (j : ℝ) * ((1 : ℝ) / (k : ℝ)) := by
              apply Finset.sum_congr rfl; intro k _; push_cast; ring
          _ ≤ ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (j : ℝ) * ((1 : ℝ) / (k : ℝ)) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro k hk; simp only [Finset.mem_Icc] at hk ⊢
                exact ⟨hk.1, le_trans hk.2 (Nat.div_le_self M j)⟩
              · intro k _ _; positivity
    _ = (∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (j : ℝ)) ^ 2 := by
        rw [← Finset.sum_mul, sq]
    _ ≤ (Real.log (M : ℝ) + 1) ^ 2 := by
        have hnn : 0 ≤ ∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (j : ℝ) :=
          Finset.sum_nonneg fun j _ => by positivity
        exact pow_le_pow_left₀ hnn (harmonic_bounds hM).2 2

private lemma sum_log_error_bounds {n M : ℕ} {t : ℝ} (hM1 : 1 ≤ M) (hMn : M ≤ n) (htpos : 0 < t) :
    let L := Real.log (n : ℝ) + 1
    ∑ m ∈ Finset.Icc 2 M,
        (Real.log (((Nat.divisors m).card : ℝ) + 1) +
          Real.log (4 * (2 * ((Nat.divisors m).card : ℝ) / (Real.exp ((m : ℝ) * t) - 1)) + 4)) ≤
      3 * (M : ℝ) * Real.log L + 6 * (M : ℝ) + 8 / t := by
  intro L
  have hn1 : 1 ≤ n := le_trans hM1 hMn
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn1)
  have hL_ge1 : 1 ≤ L := by simp only [L]; linarith
  have hL_pos : 0 < L := by linarith
  have hlogM_le : Real.log (M : ℝ) + 1 ≤ L := by
    simp only [L]
    linarith [Real.log_le_log (Nat.cast_pos.mpr hM1) (Nat.cast_le.mpr hMn)]
  have hsub : Finset.Icc 2 M ⊆ Finset.Icc 1 M := by
    intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
  have hcard : ((Finset.Icc 2 M).card : ℝ) ≤ (M : ℝ) := by
    have h1 : (Finset.Icc 2 M).card ≤ (Finset.Icc 1 M).card := Finset.card_le_card hsub
    have h2 : (Finset.Icc 1 M).card = M := by simp
    exact_mod_cast h1.trans_eq h2
  have h1 : ∑ m ∈ Finset.Icc 2 M, Real.log (((Nat.divisors m).card : ℝ) + 1) ≤
      (M : ℝ) * Real.log L + 2 * (M : ℝ) := by
    calc ∑ m ∈ Finset.Icc 2 M, Real.log (((Nat.divisors m).card : ℝ) + 1)
        ≤ ∑ m ∈ Finset.Icc 2 M, (Real.log L + (((Nat.divisors m).card : ℝ) + 1) / L) :=
          Finset.sum_le_sum fun m _ => log_le_log_add_div hL_pos (by positivity)
      _ = ((Finset.Icc 2 M).card : ℝ) * Real.log L +
          (∑ m ∈ Finset.Icc 2 M, (((Nat.divisors m).card : ℝ) + 1)) / L := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div]
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * Real.log L + ((M : ℝ) * L + (M : ℝ)) / L := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_right hcard (Real.log_nonneg hL_ge1)
          · apply div_le_div_of_nonneg_right _ hL_pos.le
            calc ∑ m ∈ Finset.Icc 2 M, (((Nat.divisors m).card : ℝ) + 1)
                ≤ ∑ m ∈ Finset.Icc 1 M, (((Nat.divisors m).card : ℝ) + 1) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
              _ = (∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ)) + (M : ℝ) := by
                  rw [Finset.sum_add_distrib]; simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
              _ ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) + (M : ℝ) := by linarith [sum_divisors_le hM1]
              _ ≤ (M : ℝ) * L + (M : ℝ) := by nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
      _ ≤ (M : ℝ) * Real.log L + 2 * (M : ℝ) := by
          have hdiv : ((M : ℝ) * L + (M : ℝ)) / L = (M : ℝ) + (M : ℝ) / L := by field_simp [hL_pos.ne']
          have hML : (M : ℝ) / L ≤ (M : ℝ) := div_le_self (Nat.cast_nonneg M) hL_ge1
          linarith
  have h2 : ∑ m ∈ Finset.Icc 2 M,
        Real.log (4 * (2 * ((Nat.divisors m).card : ℝ) / (Real.exp ((m : ℝ) * t) - 1)) + 4) ≤
      2 * (M : ℝ) * Real.log L + 4 * (M : ℝ) + 8 / t := by
    have hL2_pos : 0 < L ^ 2 := sq_pos_of_pos hL_pos
    have hlogL2 : Real.log (L ^ 2) = 2 * Real.log L := by rw [Real.log_pow]; ring
    calc ∑ m ∈ Finset.Icc 2 M,
            Real.log (4 * (2 * ((Nat.divisors m).card : ℝ) / (Real.exp ((m : ℝ) * t) - 1)) + 4)
        ≤ ∑ m ∈ Finset.Icc 2 M,
            (Real.log (L ^ 2) +
              (4 * (2 * ((Nat.divisors m).card : ℝ) / (Real.exp ((m : ℝ) * t) - 1)) + 4) / L ^ 2) := by
          apply Finset.sum_le_sum; intro m hm
          have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
          have hmt : 0 < (m : ℝ) * t := mul_pos (Nat.cast_pos.mpr hm1) htpos
          have hexp : 0 < Real.exp ((m : ℝ) * t) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hmt)
          exact log_le_log_add_div hL2_pos (by positivity)
      _ = ((Finset.Icc 2 M).card : ℝ) * (2 * Real.log L) +
          (∑ m ∈ Finset.Icc 2 M,
            (4 * (2 * ((Nat.divisors m).card : ℝ) / (Real.exp ((m : ℝ) * t) - 1)) + 4)) / L ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, hlogL2]
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (M : ℝ) * Real.log L + (8 / t * L ^ 2 + 4 * (M : ℝ)) / L ^ 2 := by
          apply add_le_add
          · have := mul_le_mul_of_nonneg_right hcard (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.log_nonneg hL_ge1))
            linarith
          · apply div_le_div_of_nonneg_right _ hL2_pos.le
            have hsum_mu : ∑ m ∈ Finset.Icc 2 M,
                  (4 * (2 * ((Nat.divisors m).card : ℝ) / (Real.exp ((m : ℝ) * t) - 1)) + 4) ≤
                8 / t * L ^ 2 + 4 * (M : ℝ) := by
              rw [Finset.sum_add_distrib]
              have hc4 : ∑ _m ∈ Finset.Icc 2 M, (4 : ℝ) ≤ 4 * (M : ℝ) := by
                simp only [Finset.sum_const, nsmul_eq_mul]; linarith
              have hmu : ∑ m ∈ Finset.Icc 2 M,
                    4 * (2 * ((Nat.divisors m).card : ℝ) / (Real.exp ((m : ℝ) * t) - 1)) ≤
                  8 / t * L ^ 2 := by
                calc ∑ m ∈ Finset.Icc 2 M,
                      4 * (2 * ((Nat.divisors m).card : ℝ) / (Real.exp ((m : ℝ) * t) - 1))
                    ≤ ∑ m ∈ Finset.Icc 2 M, (8 / t) * (((Nat.divisors m).card : ℝ) / (m : ℝ)) := by
                      apply Finset.sum_le_sum; intro m hm
                      have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
                      have hmt : 0 < (m : ℝ) * t := mul_pos (Nat.cast_pos.mpr hm1) htpos
                      have hexp_ge : (m : ℝ) * t ≤ Real.exp ((m : ℝ) * t) - 1 := by
                        linarith [Real.add_one_le_exp ((m : ℝ) * t)]
                      have hdiv : ((Nat.divisors m).card : ℝ) / (Real.exp ((m : ℝ) * t) - 1) ≤
                          ((Nat.divisors m).card : ℝ) / ((m : ℝ) * t) :=
                        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hmt hexp_ge
                      have heq0 : 4 * (2 * ((Nat.divisors m).card : ℝ) / (Real.exp ((m : ℝ) * t) - 1)) =
                          8 * (((Nat.divisors m).card : ℝ) / (Real.exp ((m : ℝ) * t) - 1)) := by ring
                      have heq : (8 / t) * (((Nat.divisors m).card : ℝ) / (m : ℝ)) =
                          8 * (((Nat.divisors m).card : ℝ) / ((m : ℝ) * t)) := by ring
                      linarith
                  _ ≤ ∑ m ∈ Finset.Icc 1 M, (8 / t) * (((Nat.divisors m).card : ℝ) / (m : ℝ)) :=
                      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
                  _ = (8 / t) * ∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) / (m : ℝ) := by
                      rw [← Finset.mul_sum]
                  _ ≤ (8 / t) * (Real.log (M : ℝ) + 1) ^ 2 :=
                      mul_le_mul_of_nonneg_left (sum_divisors_div_le hM1) (by positivity)
                  _ ≤ (8 / t) * L ^ 2 :=
                      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hM1)]) hlogM_le 2) (by positivity)
              linarith
            exact hsum_mu
      _ ≤ 2 * (M : ℝ) * Real.log L + 4 * (M : ℝ) + 8 / t := by
          have hdiv : (8 / t * L ^ 2 + 4 * (M : ℝ)) / L ^ 2 = 8 / t + 4 * (M : ℝ) / L ^ 2 := by
            field_simp [hL_pos.ne']
          have hL2_ge1 : 1 ≤ L ^ 2 := by nlinarith
          have hM4 : 4 * (M : ℝ) / L ^ 2 ≤ 4 * (M : ℝ) := div_le_self (by positivity) hL2_ge1
          linarith
  rw [Finset.sum_add_distrib]
  linarith

private lemma lower_weight_bound {M K : ℕ} {t A C_u : ℝ}
    (htpos : 0 < t) (ht1 : t ≤ 1) (hA0 : 0 ≤ A) (hK1 : 1 ≤ K)
    (hMt : A + 1 ≤ (M : ℝ) * t) (hCu_pos : 0 < C_u)
    (hCu_le : altZeta (2 * K - 1) + (6 * K : ℝ) * Real.exp (-A / 2) + 2 * (Real.pi ^ 2 / 6) ≤ C_u) :
    let k : ℕ → ℕ := fun m => Nat.floor ((((Nat.divisors m).card : ℝ) + 1) / (Real.exp ((m : ℝ) * t) + 1))
    let r : ℕ → ℕ := fun m => Nat.floor ((2 * ((Nat.divisors m).card : ℝ) - 1) / (Real.exp ((m : ℝ) * t) - 1))
    ((∑ m ∈ Finset.Icc 2 M, m * (k m + r m) : ℕ) : ℝ) ≤
      C_u * (Real.log (1 / t) / t ^ 2) + (C_u + (2 * K + 21 : ℝ)) / t ^ 2 := by
  intro k r
  have hsub : Finset.Icc 2 M ⊆ Finset.Icc 1 M := by
    intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
  have h1 : t * ((∑ m ∈ Finset.Icc 2 M, m * (k m + r m) : ℕ) : ℝ) ≤
      (∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) * ((m : ℝ) * t / (Real.exp ((m : ℝ) * t) + 1))) +
      2 * (∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) * ((m : ℝ) * t / (Real.exp ((m : ℝ) * t) - 1))) +
      (∑ m ∈ Finset.Icc 1 M, (m : ℝ) * t / (Real.exp ((m : ℝ) * t) + 1)) := by
    have hstep1 : t * ((∑ m ∈ Finset.Icc 2 M, m * (k m + r m) : ℕ) : ℝ) ≤
        ∑ m ∈ Finset.Icc 2 M,
          (((Nat.divisors m).card : ℝ) * ((m : ℝ) * t / (Real.exp ((m : ℝ) * t) + 1)) +
            2 * (((Nat.divisors m).card : ℝ) * ((m : ℝ) * t / (Real.exp ((m : ℝ) * t) - 1))) +
            (m : ℝ) * t / (Real.exp ((m : ℝ) * t) + 1)) := by
      push_cast
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro m hm
      have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
      have hmt : 0 < (m : ℝ) * t := mul_pos (Nat.cast_pos.mpr hm1) htpos
      have hexp : 0 < Real.exp ((m : ℝ) * t) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hmt)
      have hd1 : 1 ≤ (Nat.divisors m).card :=
        Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩⟩
      have hd1r : (1 : ℝ) ≤ ((Nat.divisors m).card : ℝ) := Nat.one_le_cast.mpr hd1
      have hk_le : (k m : ℝ) ≤ (((Nat.divisors m).card : ℝ) + 1) / (Real.exp ((m : ℝ) * t) + 1) :=
        Nat.floor_le (by positivity)
      have hr_le : (r m : ℝ) ≤ (2 * ((Nat.divisors m).card : ℝ) - 1) / (Real.exp ((m : ℝ) * t) - 1) :=
        Nat.floor_le (div_nonneg (by linarith) hexp.le)
      have hr_le2 : (r m : ℝ) ≤ 2 * ((Nat.divisors m).card : ℝ) / (Real.exp ((m : ℝ) * t) - 1) :=
        le_trans hr_le (div_le_div_of_nonneg_right (by linarith) hexp.le)
      have hmul := mul_le_mul_of_nonneg_left (add_le_add hk_le hr_le2) (by positivity : 0 ≤ t * (m : ℝ))
      have heq1 : t * ((m : ℝ) * ((k m : ℝ) + (r m : ℝ))) = t * (m : ℝ) * ((k m : ℝ) + (r m : ℝ)) := by ring
      have heq2 : t * (m : ℝ) *
            ((((Nat.divisors m).card : ℝ) + 1) / (Real.exp ((m : ℝ) * t) + 1) +
              2 * ((Nat.divisors m).card : ℝ) / (Real.exp ((m : ℝ) * t) - 1)) =
          ((Nat.divisors m).card : ℝ) * ((m : ℝ) * t / (Real.exp ((m : ℝ) * t) + 1)) +
            2 * (((Nat.divisors m).card : ℝ) * ((m : ℝ) * t / (Real.exp ((m : ℝ) * t) - 1))) +
            (m : ℝ) * t / (Real.exp ((m : ℝ) * t) + 1) := by ring
      linarith
    have hstep2 : ∑ m ∈ Finset.Icc 2 M,
          (((Nat.divisors m).card : ℝ) * ((m : ℝ) * t / (Real.exp ((m : ℝ) * t) + 1)) +
            2 * (((Nat.divisors m).card : ℝ) * ((m : ℝ) * t / (Real.exp ((m : ℝ) * t) - 1))) +
            (m : ℝ) * t / (Real.exp ((m : ℝ) * t) + 1)) ≤
        ∑ m ∈ Finset.Icc 1 M,
          (((Nat.divisors m).card : ℝ) * ((m : ℝ) * t / (Real.exp ((m : ℝ) * t) + 1)) +
            2 * (((Nat.divisors m).card : ℝ) * ((m : ℝ) * t / (Real.exp ((m : ℝ) * t) - 1))) +
            (m : ℝ) * t / (Real.exp ((m : ℝ) * t) + 1)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro m hm _
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmt : 0 < (m : ℝ) * t := mul_pos (Nat.cast_pos.mpr hm1) htpos
      have hexp : 0 < Real.exp ((m : ℝ) * t) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hmt)
      positivity
    have hcomb := le_trans hstep1 hstep2
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hcomb
    exact hcomb
  have h2 := (sum_u_div_exp_main_bounds htpos ht1 hA0 hK1 hMt).2
  have h3 := (sum_u_div_exp_sub_one_main_bounds (K := K) htpos ht1 hA0 hMt).2
  have hH_ub := (harmonic_floor_bounds htpos ht1).2
  have hH_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 (Nat.floor (1 / t)), (1 : ℝ) / (j : ℝ) :=
    Finset.sum_nonneg fun j _ => by positivity
  have hmain_ub :
      (∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) * ((m : ℝ) * t / (Real.exp ((m : ℝ) * t) + 1))) +
      2 * (∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) * ((m : ℝ) * t / (Real.exp ((m : ℝ) * t) - 1))) ≤
        C_u * ((Real.log (1 / t) + 1) / t) + (2 * K + 20 : ℝ) / t := by
    have := mul_le_mul hCu_le (div_le_div_of_nonneg_right hH_ub htpos.le) (div_nonneg hH_nn htpos.le) hCu_pos.le
    linarith [show (2 * K + 4 : ℝ) / t + 2 * (8 / t) = (2 * K + 20 : ℝ) / t by ring]
  have hrem_ub : ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * t / (Real.exp ((m : ℝ) * t) + 1) ≤ 1 / t := by
    calc ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * t / (Real.exp ((m : ℝ) * t) + 1)
        ≤ ∑ m ∈ Finset.Icc 1 M, (t * (m : ℝ)) * Real.exp (-((1 : ℕ) : ℝ) * t * (m : ℝ)) := by
          apply Finset.sum_le_sum; intro m _
          have hle : (1 : ℝ) / (Real.exp ((m : ℝ) * t) + 1) ≤ Real.exp (-((m : ℝ) * t)) := by
            rw [Real.exp_neg, one_div]
            exact inv_anti₀ (Real.exp_pos _) (by linarith)
          have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (m : ℝ) * t)
          push_cast
          have : -1 * t * (m : ℝ) = -((m : ℝ) * t) := by ring
          rw [this]
          calc (m : ℝ) * t / (Real.exp ((m : ℝ) * t) + 1)
              = (m : ℝ) * t * (1 / (Real.exp ((m : ℝ) * t) + 1)) := by ring
            _ ≤ (m : ℝ) * t * Real.exp (-((m : ℝ) * t)) := hmul
            _ = t * (m : ℝ) * Real.exp (-((m : ℝ) * t)) := by ring
      _ ≤ 1 / (((1 : ℕ) : ℝ) ^ 2 * t) :=
          (arith_geom_sum_exp_bounds (a := t) (A := 0) htpos (r := 1) (M := M) le_rfl (by positivity)).2
      _ = 1 / t := by push_cast; ring
  rw [← mul_le_mul_iff_right₀ htpos]
  have heq : t * (C_u * (Real.log (1 / t) / t ^ 2) + (C_u + (2 * K + 21 : ℝ)) / t ^ 2) =
      C_u * ((Real.log (1 / t) + 1) / t) + (2 * K + 20 : ℝ) / t + 1 / t := by
    field_simp [htpos.ne']; ring
  linarith

private lemma lower_log_a_bound {n M K : ℕ} {t A C_l : ℝ}
    (hn : 1 ≤ n) (hM1 : 1 ≤ M) (hMn : M ≤ n)
    (htpos : 0 < t) (ht1 : t ≤ 1) (hA0 : 0 ≤ A) (hK1 : 1 ≤ K)
    (hMt : A + 1 ≤ (M : ℝ) * t) (hM_le_real : (M : ℝ) ≤ (A + 2) / t)
    (hCl_log : C_l ≤ (altZeta (2 * K) - (2 * K : ℝ) * Real.exp (-A)) +
      2 * (zeta2 (2 * K) - (2 * K : ℝ) * Real.exp (-A)))
    (hCl_u : C_l ≤ (altZeta (2 * K) - (6 * K : ℝ) * Real.exp (-A / 2)) +
      2 * (zeta2 (2 * K) - (6 * K : ℝ) * Real.exp (-A / 2)))
    (hCl_pos : 0 < C_l)
    (hweight_le : ∑ m ∈ Finset.Icc 2 M,
      m * (Nat.floor ((((Nat.divisors m).card : ℝ) + 1) / (Real.exp ((m : ℝ) * t) + 1)) +
        Nat.floor ((2 * ((Nat.divisors m).card : ℝ) - 1) / (Real.exp ((m : ℝ) * t) - 1))) ≤ n) :
    2 * C_l * (Real.log (1 / t) / t) -
      (12 * (K : ℝ) + 2 * (A + 2) ^ 2 + Real.pi ^ 2 / 6 + 6 * (A + 2) + 8) / t -
      3 * (A + 2) * (Real.log (Real.log (n : ℝ) + 1) / t) -
      (4 + 2 * Real.log (3 / t)) ≤
    Real.log (OMA.S_oeis_a320238.a n : ℝ) := by
  let k : ℕ → ℕ := fun m => Nat.floor ((((Nat.divisors m).card : ℝ) + 1) / (Real.exp ((m : ℝ) * t) + 1))
  let r : ℕ → ℕ := fun m => Nat.floor ((2 * ((Nat.divisors m).card : ℝ) - 1) / (Real.exp ((m : ℝ) * t) - 1))
  have ha_ge := a_ge_prod_choose_negbin hn hM1 hMn k r hweight_le
  have hterm_pos : ∀ m ∈ Finset.Icc 2 M,
      0 < (((Nat.divisors m).card.choose (k m) : ℕ) : ℝ) ∧
        0 < (((2 * (Nat.divisors m).card - 1 + r m).choose (r m) : ℕ) : ℝ) := by
    intro m hm
    have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
    have hmt : 0 < (m : ℝ) * t := mul_pos (Nat.cast_pos.mpr hm1) htpos
    have hk_le : k m ≤ (Nat.divisors m).card := (log_choose_ge_exp (Nat.divisors m).card hmt).1
    exact ⟨Nat.cast_pos.mpr (Nat.choose_pos hk_le),
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left _ _))⟩
  have hprod_pos : (0 : ℝ) < ∏ m ∈ Finset.Icc 2 M,
      ((((Nat.divisors m).card.choose (k m) : ℕ) : ℝ) *
        (((2 * (Nat.divisors m).card - 1 + r m).choose (r m) : ℕ) : ℝ)) :=
    Finset.prod_pos fun m hm => mul_pos (hterm_pos m hm).1 (hterm_pos m hm).2
  have hlog_a : ∑ m ∈ Finset.Icc 2 M,
        (Real.log (((Nat.divisors m).card.choose (k m) : ℕ) : ℝ) +
          Real.log (((2 * (Nat.divisors m).card - 1 + r m).choose (r m) : ℕ) : ℝ)) ≤
      Real.log (OMA.S_oeis_a320238.a n : ℝ) := by
    have hcast : (∏ m ∈ Finset.Icc 2 M,
        ((((Nat.divisors m).card.choose (k m) : ℕ) : ℝ) *
          (((2 * (Nat.divisors m).card - 1 + r m).choose (r m) : ℕ) : ℝ))) ≤
        (OMA.S_oeis_a320238.a n : ℝ) := by exact_mod_cast ha_ge
    have hlog := Real.log_le_log hprod_pos hcast
    rw [Real.log_prod (fun m hm => (mul_pos (hterm_pos m hm).1 (hterm_pos m hm).2).ne')] at hlog
    refine le_trans (le_of_eq ?_) hlog
    apply Finset.sum_congr rfl; intro m hm
    rw [Real.log_mul (hterm_pos m hm).1.ne' (hterm_pos m hm).2.ne']
  have hsum_modes : ∑ m ∈ Finset.Icc 2 M,
        (((Nat.divisors m).card : ℝ) * Real.log (1 + Real.exp (-(m : ℝ) * t)) +
          2 * ((Nat.divisors m).card : ℝ) * (-Real.log (1 - Real.exp (-(m : ℝ) * t))) +
          ((k m : ℝ) + (r m : ℝ)) * ((m : ℝ) * t) -
          (Real.log (((Nat.divisors m).card : ℝ) + 1) +
            Real.log (4 * (2 * ((Nat.divisors m).card : ℝ) / (Real.exp ((m : ℝ) * t) - 1)) + 4))) ≤
      Real.log (OMA.S_oeis_a320238.a n : ℝ) := by
    refine le_trans (Finset.sum_le_sum fun m hm => ?_) hlog_a
    have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
    have hmt : 0 < (m : ℝ) * t := mul_pos (Nat.cast_pos.mpr hm1) htpos
    have hd1 : 1 ≤ (Nat.divisors m).card :=
      Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩⟩
    have hbin := (log_choose_ge_exp (Nat.divisors m).card hmt).2
    have hneg := log_negbin_ge_exp (N := 2 * (Nat.divisors m).card) (by omega) hmt
    simp only [Nat.cast_mul, Nat.cast_ofNat, ← neg_mul] at hbin hneg
    have hkm : k m = Nat.floor ((((Nat.divisors m).card : ℝ) + 1) / (Real.exp ((m : ℝ) * t) + 1)) := rfl
    have hrm : r m = Nat.floor ((2 * ((Nat.divisors m).card : ℝ) - 1) / (Real.exp ((m : ℝ) * t) - 1)) := rfl
    rw [← hkm] at hbin
    rw [← hrm] at hneg
    rw [add_mul]
    linarith
  have hIcc_split : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hH_lb := (harmonic_floor_bounds htpos ht1).1
  have hlog1t_nn : 0 ≤ Real.log (1 / t) / t :=
    div_nonneg (Real.log_nonneg ((one_le_div htpos).mpr ht1)) htpos.le
  -- Bound the m = 1 terms
  have hm1_log1 : Real.log (1 + Real.exp (-t)) ≤ 1 := by
    have h1 : Real.log (1 + Real.exp (-t)) ≤ Real.exp (-t) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.exp (-t))]
    have h2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hm1_log2 : -Real.log (1 - Real.exp (-t)) ≤ Real.log (3 / t) := by
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    have hexp_le : Real.exp t ≤ 3 := by
      have h1 : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.mpr ht1
      have h2 := Real.exp_one_lt_d9
      linarith
    have h1m_ge : t / 3 ≤ 1 - Real.exp (-t) := by
      have h1 : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
      have heq : 1 - Real.exp (-t) = (Real.exp t - 1) / Real.exp t := by
        rw [Real.exp_neg]; field_simp [hexp_pos.ne']
      rw [heq, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hexp_pos]
      nlinarith
    have hlog := Real.log_le_log (by positivity : 0 < t / 3) h1m_ge
    rw [Real.log_div htpos.ne' (by norm_num : (3 : ℝ) ≠ 0)] at hlog
    rw [Real.log_div (by norm_num : (3 : ℝ) ≠ 0) htpos.ne']
    linarith
  have hm1_u1 : t / (Real.exp t + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Real.add_one_le_exp t]
  have hm1_u2 : t / (Real.exp t - 1) ≤ 1 := by
    have hexp_gt : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr htpos)
    rw [div_le_one hexp_gt]; linarith [Real.add_one_le_exp t]
  -- Piece A: log sum over m in Icc 2 M
  have hpieceA : C_l * (Real.log (1 / t) / t) - (6 * (K : ℝ)) / t - (1 + 2 * Real.log (3 / t)) ≤
      ∑ m ∈ Finset.Icc 2 M,
        (((Nat.divisors m).card : ℝ) * Real.log (1 + Real.exp (-(m : ℝ) * t)) +
          2 * ((Nat.divisors m).card : ℝ) * (-Real.log (1 - Real.exp (-(m : ℝ) * t)))) := by
    have hsum1 := (sum_log_exp_main_bounds htpos ht1 hA0 hK1 hMt).1
    have hsum2 := (sum_neg_log_sub_exp_main_bounds (K := K) htpos ht1 hA0 hMt).1
    have hcomb1 : C_l * (Real.log (1 / t) / t) - (6 * (K : ℝ)) / t ≤
        (∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) * Real.log (1 + Real.exp (-(m : ℝ) * t))) +
        2 * (∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) * (-Real.log (1 - Real.exp (-(m : ℝ) * t)))) := by
      have h1 := mul_le_mul hCl_log (div_le_div_of_nonneg_right hH_lb htpos.le) hlog1t_nn (by linarith)
      linarith [show (2 * K : ℝ) / t + 2 * ((2 * K : ℝ) / t) = (6 * (K : ℝ)) / t by ring]
    have hrew : (∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) * Real.log (1 + Real.exp (-(m : ℝ) * t))) +
        2 * (∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) * (-Real.log (1 - Real.exp (-(m : ℝ) * t)))) =
        (Real.log (1 + Real.exp (-t)) + 2 * (-Real.log (1 - Real.exp (-t)))) +
        ∑ m ∈ Finset.Icc 2 M,
          (((Nat.divisors m).card : ℝ) * Real.log (1 + Real.exp (-(m : ℝ) * t)) +
            2 * ((Nat.divisors m).card : ℝ) * (-Real.log (1 - Real.exp (-(m : ℝ) * t)))) := by
      rw [hIcc_split, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_add_distrib]
      have hmul2 : ∑ m ∈ Finset.Icc 2 M,
            2 * ((Nat.divisors m).card : ℝ) * (-Real.log (1 - Real.exp (-(m : ℝ) * t))) =
          2 * ∑ m ∈ Finset.Icc 2 M,
            ((Nat.divisors m).card : ℝ) * (-Real.log (1 - Real.exp (-(m : ℝ) * t))) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
      rw [hmul2]
      simp only [Nat.divisors_one, Finset.card_singleton, Nat.cast_one, neg_mul, one_mul]
      ring
    linarith
  -- Piece B: weight sum ∑_{m=2}^M (k m + r m) * (m * t)
  have hpieceB : C_l * (Real.log (1 / t) / t) - (6 * (K : ℝ)) / t - 3 -
        2 * (A + 2) ^ 2 / t - Real.pi ^ 2 / (6 * t) ≤
      ∑ m ∈ Finset.Icc 2 M, ((k m : ℝ) + (r m : ℝ)) * ((m : ℝ) * t) := by
    have hstep1 :
        (∑ m ∈ Finset.Icc 2 M,
          (((Nat.divisors m).card : ℝ) * ((m : ℝ) * t / (Real.exp ((m : ℝ) * t) + 1)) +
            2 * ((Nat.divisors m).card : ℝ) * ((m : ℝ) * t / (Real.exp ((m : ℝ) * t) - 1)))) -
        (∑ m ∈ Finset.Icc 2 M, 2 * ((m : ℝ) * t)) -
        (∑ m ∈ Finset.Icc 2 M, (m : ℝ) * t / (Real.exp ((m : ℝ) * t) - 1)) ≤
        ∑ m ∈ Finset.Icc 2 M, ((k m : ℝ) + (r m : ℝ)) * ((m : ℝ) * t) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum; intro m hm
      have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
      have hmt : 0 < (m : ℝ) * t := mul_pos (Nat.cast_pos.mpr hm1) htpos
      have hexp : 0 < Real.exp ((m : ℝ) * t) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hmt)
      have hk_gt : ((Nat.divisors m).card : ℝ) / (Real.exp ((m : ℝ) * t) + 1) - 1 ≤ (k m : ℝ) := by
        have h1 : (((Nat.divisors m).card : ℝ) + 1) / (Real.exp ((m : ℝ) * t) + 1) - 1 < (k m : ℝ) := by
          linarith [Nat.lt_floor_add_one ((((Nat.divisors m).card : ℝ) + 1) / (Real.exp ((m : ℝ) * t) + 1))]
        have h2 : ((Nat.divisors m).card : ℝ) / (Real.exp ((m : ℝ) * t) + 1) ≤
            (((Nat.divisors m).card : ℝ) + 1) / (Real.exp ((m : ℝ) * t) + 1) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        linarith
      have hr_gt : (2 * ((Nat.divisors m).card : ℝ) - 1) / (Real.exp ((m : ℝ) * t) - 1) - 1 ≤ (r m : ℝ) := by
        linarith [Nat.lt_floor_add_one ((2 * ((Nat.divisors m).card : ℝ) - 1) / (Real.exp ((m : ℝ) * t) - 1))]
      have hmul := mul_le_mul_of_nonneg_right (add_le_add hk_gt hr_gt) hmt.le
      have heq : (((Nat.divisors m).card : ℝ) / (Real.exp ((m : ℝ) * t) + 1) - 1 +
            ((2 * ((Nat.divisors m).card : ℝ) - 1) / (Real.exp ((m : ℝ) * t) - 1) - 1)) * ((m : ℝ) * t) =
          (((Nat.divisors m).card : ℝ) * ((m : ℝ) * t / (Real.exp ((m : ℝ) * t) + 1)) +
            2 * ((Nat.divisors m).card : ℝ) * ((m : ℝ) * t / (Real.exp ((m : ℝ) * t) - 1))) -
            2 * ((m : ℝ) * t) - (m : ℝ) * t / (Real.exp ((m : ℝ) * t) - 1) := by ring
      linarith
    have hmt_sum : ∑ m ∈ Finset.Icc 2 M, 2 * ((m : ℝ) * t) ≤ 2 * (A + 2) ^ 2 / t := by
      have hsub : Finset.Icc 2 M ⊆ Finset.Icc 1 M := fun m hm => by simp only [Finset.mem_Icc] at hm ⊢; omega
      calc ∑ m ∈ Finset.Icc 2 M, 2 * ((m : ℝ) * t)
          ≤ ∑ m ∈ Finset.Icc 1 M, 2 * ((m : ℝ) * t) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ ∑ _m ∈ Finset.Icc 1 M, 2 * ((M : ℝ) * t) := by
            apply Finset.sum_le_sum; intro m hm
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2) htpos.le) (by norm_num)
        _ = 2 * (M : ℝ) ^ 2 * t := by
            simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; ring
        _ ≤ 2 * ((A + 2) / t) ^ 2 * t := by
            have := pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le_real 2
            nlinarith
        _ = 2 * (A + 2) ^ 2 / t := by field_simp [htpos.ne']
    have hrem_u : ∑ m ∈ Finset.Icc 2 M, (m : ℝ) * t / (Real.exp ((m : ℝ) * t) - 1) ≤ Real.pi ^ 2 / (6 * t) := by
      have hsub : Finset.Icc 2 M ⊆ Finset.Icc 1 M := fun m hm => by simp only [Finset.mem_Icc] at hm ⊢; omega
      calc ∑ m ∈ Finset.Icc 2 M, (m : ℝ) * t / (Real.exp ((m : ℝ) * t) - 1)
          ≤ ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * t / (Real.exp ((m : ℝ) * t) - 1) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsub
            intro m hm _
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
            have hmt : 0 < (m : ℝ) * t := mul_pos (Nat.cast_pos.mpr hm1) htpos
            exact div_nonneg hmt.le (sub_pos.mpr (Real.one_lt_exp_iff.mpr hmt)).le
        _ = ∑ m ∈ Finset.Icc 1 M, (t * (m : ℝ)) / (Real.exp (t * (m : ℝ)) - 1) := by
            apply Finset.sum_congr rfl; intro m _; rw [mul_comm (m : ℝ) t]
        _ ≤ Real.pi ^ 2 / (6 * t) := sum_u_div_exp_sub_one_single_le htpos M
    have hsum1 := (sum_u_div_exp_main_bounds htpos ht1 hA0 hK1 hMt).1
    have hsum2 := (sum_u_div_exp_sub_one_main_bounds (K := K) htpos ht1 hA0 hMt).1
    have hcomb1 : C_l * (Real.log (1 / t) / t) - (6 * (K : ℝ)) / t ≤
        (∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) * ((m : ℝ) * t / (Real.exp ((m : ℝ) * t) + 1))) +
        2 * (∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) * ((m : ℝ) * t / (Real.exp ((m : ℝ) * t) - 1))) := by
      have h1 := mul_le_mul hCl_u (div_le_div_of_nonneg_right hH_lb htpos.le) hlog1t_nn (by linarith)
      linarith [show (2 * K : ℝ) / t + 2 * ((2 * K : ℝ) / t) = (6 * (K : ℝ)) / t by ring]
    have hrew : (∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) * ((m : ℝ) * t / (Real.exp ((m : ℝ) * t) + 1))) +
        2 * (∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) * ((m : ℝ) * t / (Real.exp ((m : ℝ) * t) - 1))) =
        (t / (Real.exp t + 1) + 2 * (t / (Real.exp t - 1))) +
        ∑ m ∈ Finset.Icc 2 M,
          (((Nat.divisors m).card : ℝ) * ((m : ℝ) * t / (Real.exp ((m : ℝ) * t) + 1)) +
            2 * ((Nat.divisors m).card : ℝ) * ((m : ℝ) * t / (Real.exp ((m : ℝ) * t) - 1))) := by
      rw [hIcc_split, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_add_distrib]
      have hmul2 : ∑ m ∈ Finset.Icc 2 M,
            2 * ((Nat.divisors m).card : ℝ) * ((m : ℝ) * t / (Real.exp ((m : ℝ) * t) - 1)) =
          2 * ∑ m ∈ Finset.Icc 2 M,
            ((Nat.divisors m).card : ℝ) * ((m : ℝ) * t / (Real.exp ((m : ℝ) * t) - 1)) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
      rw [hmul2]
      simp only [Nat.divisors_one, Finset.card_singleton, Nat.cast_one, one_mul]
      ring
    linarith
  -- Piece C: mode log errors
  have hpieceC : ∑ m ∈ Finset.Icc 2 M,
        (Real.log (((Nat.divisors m).card : ℝ) + 1) +
          Real.log (4 * (2 * ((Nat.divisors m).card : ℝ) / (Real.exp ((m : ℝ) * t) - 1)) + 4)) ≤
      3 * (A + 2) * (Real.log (Real.log (n : ℝ) + 1) / t) + (6 * (A + 2) + 8) / t := by
    have h1 := sum_log_error_bounds hM1 hMn htpos
    have hlogL_nn : 0 ≤ Real.log (Real.log (n : ℝ) + 1) := by
      apply Real.log_nonneg; linarith [Real.log_nonneg (Nat.one_le_cast.mpr hn)]
    have hMlog : 3 * (M : ℝ) * Real.log (Real.log (n : ℝ) + 1) ≤
        3 * (A + 2) * (Real.log (Real.log (n : ℝ) + 1) / t) := by
      have := mul_le_mul_of_nonneg_right hM_le_real hlogL_nn
      have heq : 3 * ((A + 2) / t * Real.log (Real.log (n : ℝ) + 1)) =
          3 * (A + 2) * (Real.log (Real.log (n : ℝ) + 1) / t) := by ring
      linarith
    have hM6 : 6 * (M : ℝ) ≤ 6 * (A + 2) / t := by
      have := mul_le_mul_of_nonneg_left hM_le_real (by norm_num : (0 : ℝ) ≤ 6)
      linarith [show 6 * ((A + 2) / t) = 6 * (A + 2) / t by ring]
    linarith [show 6 * (A + 2) / t + 8 / t = (6 * (A + 2) + 8) / t by ring]
  have hsum_split : ∑ m ∈ Finset.Icc 2 M,
        (((Nat.divisors m).card : ℝ) * Real.log (1 + Real.exp (-(m : ℝ) * t)) +
          2 * ((Nat.divisors m).card : ℝ) * (-Real.log (1 - Real.exp (-(m : ℝ) * t))) +
          ((k m : ℝ) + (r m : ℝ)) * ((m : ℝ) * t) -
          (Real.log (((Nat.divisors m).card : ℝ) + 1) +
            Real.log (4 * (2 * ((Nat.divisors m).card : ℝ) / (Real.exp ((m : ℝ) * t) - 1)) + 4))) =
      (∑ m ∈ Finset.Icc 2 M,
        (((Nat.divisors m).card : ℝ) * Real.log (1 + Real.exp (-(m : ℝ) * t)) +
          2 * ((Nat.divisors m).card : ℝ) * (-Real.log (1 - Real.exp (-(m : ℝ) * t))))) +
      (∑ m ∈ Finset.Icc 2 M, ((k m : ℝ) + (r m : ℝ)) * ((m : ℝ) * t)) -
      (∑ m ∈ Finset.Icc 2 M,
        (Real.log (((Nat.divisors m).card : ℝ) + 1) +
          Real.log (4 * (2 * ((Nat.divisors m).card : ℝ) / (Real.exp ((m : ℝ) * t) - 1)) + 4))) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hsum_split] at hsum_modes
  have hcomb_eq :
      (C_l * (Real.log (1 / t) / t) - (6 * (K : ℝ)) / t - (1 + 2 * Real.log (3 / t))) +
      (C_l * (Real.log (1 / t) / t) - (6 * (K : ℝ)) / t - 3 - 2 * (A + 2) ^ 2 / t - Real.pi ^ 2 / (6 * t)) -
      (3 * (A + 2) * (Real.log (Real.log (n : ℝ) + 1) / t) + (6 * (A + 2) + 8) / t) =
      2 * C_l * (Real.log (1 / t) / t) -
        (12 * (K : ℝ) + 2 * (A + 2) ^ 2 + Real.pi ^ 2 / 6 + 6 * (A + 2) + 8) / t -
        3 * (A + 2) * (Real.log (Real.log (n : ℝ) + 1) / t) -
        (4 + 2 * Real.log (3 / t)) := by ring
  linarith

private lemma lower_asymptotic {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, 1 - η ≤ Real.log (OMA.S_oeis_a320238.a n : ℝ) / B n := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set ε : ℝ := min (η / 4) (1 / 4)
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε1 : ε ≤ η / 4 := min_le_left _ _
  have hε2 : ε ≤ 1 / 4 := min_le_right _ _
  set δ : ℝ := 5 * Real.pi ^ 2 * ε / 144
  have hδ : 0 < δ := by positivity
  obtain ⟨K, hK1, hK_lb, hK_ub, hZ_lb⟩ := exists_zeta_close hδ
  have hA_ex : ∃ A : ℝ, 1 ≤ A ∧ (6 * K : ℝ) * Real.exp (-A / 2) ≤ δ := by
    refine ⟨max 1 (2 * Real.log ((6 * K : ℝ) / δ)), le_max_left _ _, ?_⟩
    have h1 : 2 * Real.log ((6 * K : ℝ) / δ) ≤ max 1 (2 * Real.log ((6 * K : ℝ) / δ)) := le_max_right _ _
    have h2 : Real.exp (-(max 1 (2 * Real.log ((6 * K : ℝ) / δ))) / 2) ≤ ((6 * K : ℝ) / δ)⁻¹ := by
      calc Real.exp (-(max 1 (2 * Real.log ((6 * K : ℝ) / δ))) / 2)
          ≤ Real.exp (-Real.log ((6 * K : ℝ) / δ)) := Real.exp_le_exp.mpr (by linarith)
        _ = ((6 * K : ℝ) / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 6 * K)
    have h4 : (6 * K : ℝ) * ((6 * K : ℝ) / δ)⁻¹ = δ := by field_simp [hδ.ne', (by positivity : (6 * K : ℝ) ≠ 0)]
    linarith
  obtain ⟨A, hA1, hAe⟩ := hA_ex
  have hA0 : 0 ≤ A := by linarith
  have hAe1 : (2 * K : ℝ) * Real.exp (-A) ≤ δ := by
    have h1 : Real.exp (-A) ≤ Real.exp (-A / 2) := Real.exp_le_exp.mpr (by linarith)
    nlinarith [Real.exp_pos (-A / 2)]
  set c : ℝ := 1 + ε
  have hc : 0 < c := by linarith
  let t : ℕ → ℝ := fun n => c * Real.pi * Real.sqrt (5 * Real.log (n : ℝ) / (24 * (n : ℝ)))
  obtain ⟨ht0, hnt_top, hlog_inv, hprops⟩ := tParam_props hc
  set C_u : ℝ := 5 * Real.pi ^ 2 / 12 + 2 * δ
  set C_l : ℝ := 5 * Real.pi ^ 2 / 12 - 6 * δ
  have hCu_pos : 0 < C_u := by positivity
  have hCl_pos : 0 < C_l := by
    simp only [C_l, δ]; nlinarith [sq_pos_of_pos hpi]
  have hweight_lim : Tendsto (fun n : ℕ =>
      (24 * C_u / (5 * c ^ 2 * Real.pi ^ 2)) * (Real.log (1 / t n) / Real.log (n : ℝ)) +
        (24 * (C_u + (2 * K + 21 : ℝ))) / (5 * c ^ 2 * Real.pi ^ 2 * Real.log (n : ℝ)))
      atTop (𝓝 ((24 * C_u / (5 * c ^ 2 * Real.pi ^ 2)) * (1 / 2) + 0)) := by
    have h1 := hlog_inv.const_mul (24 * C_u / (5 * c ^ 2 * Real.pi ^ 2))
    have h2 : Tendsto (fun n : ℕ =>
        (24 * (C_u + (2 * K + 21 : ℝ))) / (5 * c ^ 2 * Real.pi ^ 2 * Real.log (n : ℝ)))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_log_nat.const_mul_atTop (by positivity))
    exact h1.add h2
  have hweight_lt1 : (24 * C_u / (5 * c ^ 2 * Real.pi ^ 2)) * (1 / 2) + 0 < 1 := by
    have heq : (24 * C_u / (5 * c ^ 2 * Real.pi ^ 2)) * (1 / 2) + 0 = (1 + ε / 6) / (1 + ε) ^ 2 := by
      simp only [C_u, δ, c]; field_simp [hpi.ne', hc.ne']; ring
    rw [heq, div_lt_one (by positivity)]
    nlinarith
  set E_const : ℝ := (12 * (K : ℝ) + 2 * (A + 2) ^ 2 + Real.pi ^ 2 / 6 + 6 * (A + 2) + 8) * 12 / (5 * c * Real.pi ^ 2)
  set S_const : ℝ := (3 * (A + 2)) * 12 / (5 * c * Real.pi ^ 2)
  have hlog_div_B : Tendsto (fun n : ℕ => Real.log (n : ℝ) / B n) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ => (6 / 5 : ℝ) * (Real.log (n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_log_div_nat.const_mul (6 / 5 : ℝ)
    have hsq2 := (hsq.sqrt).div_const Real.pi
    rw [Real.sqrt_zero, zero_div] at hsq2
    refine hsq2.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    simp only [B]
    calc Real.sqrt ((6 / 5 : ℝ) * (Real.log (n : ℝ) / (n : ℝ))) / Real.pi
        = Real.sqrt (Real.log (n : ℝ) ^ 2 / (5 * (n : ℝ) * Real.log (n : ℝ) / 6)) / Real.pi := by
          congr 2; field_simp [hn_pos.ne', hlog_pos.ne']
      _ = (Real.sqrt (Real.log (n : ℝ) ^ 2) / Real.sqrt (5 * (n : ℝ) * Real.log (n : ℝ) / 6)) / Real.pi := by
          rw [Real.sqrt_div (sq_nonneg _)]
      _ = Real.log (n : ℝ) / (Real.pi * Real.sqrt (5 * (n : ℝ) * Real.log (n : ℝ) / 6)) := by
          rw [Real.sqrt_sq hlog_pos.le]; ring
  have hinv_B : Tendsto (fun n : ℕ => (1 : ℝ) / B n) atTop (𝓝 0) := by
    have hB_top : Tendsto B atTop atTop := by
      have h1 : Tendsto (fun n : ℕ => 5 * (n : ℝ) * Real.log (n : ℝ) / 6) atTop atTop := by
        have h0 := (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ tendsto_log_nat).const_mul_atTop (by norm_num : (0 : ℝ) < 5 / 6)
        exact h0.congr (fun n => by ring)
      exact (tendsto_atTop_atTop_of_monotone Real.sqrt_monotone (fun b => ⟨b ^ 2, by rw [Real.sqrt_sq_eq_abs]; exact le_abs_self b⟩)).comp h1 |>.const_mul_atTop hpi
    exact tendsto_const_nhds.div_atTop hB_top
  have hm1_div_B : Tendsto (fun n : ℕ => (4 + 2 * Real.log (3 / t n)) / B n) atTop (𝓝 0) := by
    have hcomb : Tendsto (fun n : ℕ =>
        (4 + 2 * Real.log 3) * ((1 : ℝ) / B n) + 2 * (Real.log (1 / t n) / Real.log (n : ℝ)) * (Real.log (n : ℝ) / B n))
        atTop (𝓝 ((4 + 2 * Real.log 3) * 0 + 2 * (1 / 2) * 0)) :=
      (hinv_B.const_mul (4 + 2 * Real.log 3)).add ((hlog_inv.const_mul 2).mul hlog_div_B)
    have hzero : (4 + 2 * Real.log 3) * 0 + 2 * (1 / 2) * 0 = (0 : ℝ) := by ring
    rw [hzero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 3, hprops] with n hn hprop
    have htpos : 0 < t n := hprop.1
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlog3t : Real.log (3 / t n) = Real.log 3 + Real.log (1 / t n) := by
      rw [show 3 / t n = 3 * (1 / t n) by ring, Real.log_mul (by norm_num) (by positivity)]
    rw [hlog3t]
    field_simp [hlog_pos.ne']
    ring
  have hlb_lim : Tendsto (fun n : ℕ =>
      (24 * C_l / (5 * c * Real.pi ^ 2)) * (Real.log (1 / t n) / Real.log (n : ℝ)) -
        E_const / Real.log (n : ℝ) -
        S_const * (Real.log (Real.log (n : ℝ) + 1) / Real.log (n : ℝ)) -
        (4 + 2 * Real.log (3 / t n)) / B n)
      atTop (𝓝 ((24 * C_l / (5 * c * Real.pi ^ 2)) * (1 / 2) - 0 - 0 - 0)) := by
    have h1 := hlog_inv.const_mul (24 * C_l / (5 * c * Real.pi ^ 2))
    have h2 : Tendsto (fun n : ℕ => E_const / Real.log (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_nat
    have h3 : Tendsto (fun n : ℕ => S_const * (Real.log (Real.log (n : ℝ) + 1) / Real.log (n : ℝ)))
        atTop (𝓝 0) := by
      simpa using tendsto_log_log_add_one_div_log.const_mul S_const
    exact ((h1.sub h2).sub h3).sub hm1_div_B
  have hlb_gt : 1 - η < (24 * C_l / (5 * c * Real.pi ^ 2)) * (1 / 2) - 0 - 0 - 0 := by
    have heq : (24 * C_l / (5 * c * Real.pi ^ 2)) * (1 / 2) - 0 - 0 - 0 = (1 - ε / 2) / (1 + ε) := by
      simp only [C_l, δ, c]; field_simp [hpi.ne', hc.ne']; ring
    rw [heq, lt_div_iff₀ hc]
    nlinarith
  filter_upwards [eventually_ge_atTop 3, hprops, hnt_top.eventually_ge_atTop (A + 2),
    hweight_lim.eventually (gt_mem_nhds hweight_lt1),
    hlb_lim.eventually (lt_mem_nhds hlb_gt)] with n hn hprop hntA2 hwt_lt hlb_gt_n
  rcases hprop with ⟨htpos, ht1, hBpos, hnt_eq, htB, ht2n⟩
  change 0 < t n at htpos
  change t n ≤ 1 at ht1
  change (n : ℝ) * t n = (c / 2) * B n at hnt_eq
  change t n * B n = (5 * c * Real.pi ^ 2 / 12) * Real.log (n : ℝ) at htB
  change (t n) ^ 2 * (n : ℝ) = (5 * c ^ 2 * Real.pi ^ 2 / 24) * Real.log (n : ℝ) at ht2n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  set M : ℕ := Nat.floor ((A + 2) / t n)
  have hM_le_real : (M : ℝ) ≤ (A + 2) / t n := Nat.floor_le (by positivity)
  have hM_gt_real : (A + 2) / t n - 1 < (M : ℝ) := by
    linarith [Nat.lt_floor_add_one ((A + 2) / t n)]
  have hMt : A + 1 ≤ (M : ℝ) * t n := by
    have h1 := mul_lt_mul_of_pos_right hM_gt_real htpos
    have h2 : ((A + 2) / t n - 1) * t n = A + 2 - t n := by
      rw [sub_mul, div_mul_cancel₀ _ htpos.ne', one_mul]
    linarith
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ (M : ℝ) := by
      have h1 : (A + 1) / t n ≤ (M : ℝ) := (div_le_iff₀ htpos).mpr hMt
      have h2 : (1 : ℝ) ≤ (A + 1) / t n := (one_le_div htpos).mpr (by linarith)
      linarith
    exact_mod_cast this
  have hMn : M ≤ n := by
    have : (M : ℝ) ≤ (n : ℝ) := by
      have h1 : (A + 2) / t n ≤ (n : ℝ) := (div_le_iff₀ htpos).mpr hntA2
      linarith
    exact Nat.cast_le.mp this
  have hweight_le : ∑ m ∈ Finset.Icc 2 M,
      m * (Nat.floor ((((Nat.divisors m).card : ℝ) + 1) / (Real.exp ((m : ℝ) * t n) + 1)) +
        Nat.floor ((2 * ((Nat.divisors m).card : ℝ) - 1) / (Real.exp ((m : ℝ) * t n) - 1))) ≤ n := by
    have hCu_le : altZeta (2 * K - 1) + (6 * K : ℝ) * Real.exp (-A / 2) + 2 * (Real.pi ^ 2 / 6) ≤ C_u := by
      simp only [C_u]; linarith
    have hcomb := lower_weight_bound htpos ht1 hA0 hK1 hMt hCu_pos hCu_le
    have hdiv_n : (C_u * (Real.log (1 / t n) / (t n) ^ 2) +
          (C_u + (2 * K + 21 : ℝ)) / (t n) ^ 2) / (n : ℝ) =
        (24 * C_u / (5 * c ^ 2 * Real.pi ^ 2)) * (Real.log (1 / t n) / Real.log (n : ℝ)) +
          (24 * (C_u + (2 * K + 21 : ℝ))) / (5 * c ^ 2 * Real.pi ^ 2 * Real.log (n : ℝ)) := by
      have ht2_eq : (t n) ^ 2 = (5 * c ^ 2 * Real.pi ^ 2 / 24) * Real.log (n : ℝ) / (n : ℝ) :=
        eq_div_of_mul_eq hn_pos.ne' ht2n
      rw [ht2_eq]
      field_simp [hn_pos.ne', hlog_pos.ne', hc.ne', hpi.ne']
    have hle_n : C_u * (Real.log (1 / t n) / (t n) ^ 2) +
        (C_u + (2 * K + 21 : ℝ)) / (t n) ^ 2 ≤ (n : ℝ) := by
      rw [← div_le_one hn_pos, hdiv_n]
      exact hwt_lt.le
    have hreal : ((∑ m ∈ Finset.Icc 2 M,
        m * (Nat.floor ((((Nat.divisors m).card : ℝ) + 1) / (Real.exp ((m : ℝ) * t n) + 1)) +
          Nat.floor ((2 * ((Nat.divisors m).card : ℝ) - 1) / (Real.exp ((m : ℝ) * t n) - 1))) : ℕ) : ℝ) ≤ (n : ℝ) :=
      le_trans hcomb hle_n
    exact_mod_cast hreal
  have hcomb_lb : 2 * C_l * (Real.log (1 / t n) / t n) -
        (12 * (K : ℝ) + 2 * (A + 2) ^ 2 + Real.pi ^ 2 / 6 + 6 * (A + 2) + 8) / t n -
        3 * (A + 2) * (Real.log (Real.log (n : ℝ) + 1) / t n) -
        (4 + 2 * Real.log (3 / t n)) ≤
      Real.log (OMA.S_oeis_a320238.a n : ℝ) :=
    lower_log_a_bound (by omega) hM1 hMn htpos ht1 hA0 hK1 hMt hM_le_real
      (by simp only [C_l]; linarith) (by simp only [C_l]; linarith) hCl_pos hweight_le
  have hdiv_ge : (24 * C_l / (5 * c * Real.pi ^ 2)) * (Real.log (1 / t n) / Real.log (n : ℝ)) -
        E_const / Real.log (n : ℝ) -
        S_const * (Real.log (Real.log (n : ℝ) + 1) / Real.log (n : ℝ)) -
        (4 + 2 * Real.log (3 / t n)) / B n ≤
      Real.log (OMA.S_oeis_a320238.a n : ℝ) / B n := by
    rw [le_div_iff₀ hBpos]
    have hB_eq : B n = (5 * c * Real.pi ^ 2 / 12) * Real.log (n : ℝ) / t n :=
      eq_div_of_mul_eq htpos.ne' (by linarith)
    have hlhs : ((24 * C_l / (5 * c * Real.pi ^ 2)) * (Real.log (1 / t n) / Real.log (n : ℝ)) -
          E_const / Real.log (n : ℝ) -
          S_const * (Real.log (Real.log (n : ℝ) + 1) / Real.log (n : ℝ)) -
          (4 + 2 * Real.log (3 / t n)) / B n) * B n =
        2 * C_l * (Real.log (1 / t n) / t n) -
          (12 * (K : ℝ) + 2 * (A + 2) ^ 2 + Real.pi ^ 2 / 6 + 6 * (A + 2) + 8) / t n -
          3 * (A + 2) * (Real.log (Real.log (n : ℝ) + 1) / t n) -
          (4 + 2 * Real.log (3 / t n)) := by
      have hterm4 : (4 + 2 * Real.log (3 / t n)) / B n * B n = 4 + 2 * Real.log (3 / t n) :=
        div_mul_cancel₀ _ hBpos.ne'
      rw [sub_mul, hterm4, hB_eq]
      simp only [E_const, S_const]
      field_simp [htpos.ne', hlog_pos.ne', hc.ne', hpi.ne']
      ring
    linarith
  exact le_trans hlb_gt_n.le hdiv_ge

private theorem main_proof :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => Real.log (OMA.S_oeis_a320238.a n : ℝ))
      (fun n : ℕ => Real.pi * Real.sqrt (5 * (n : ℝ) * Real.log (n : ℝ) / 6)) := by
  have hB_ne : ∀ᶠ n : ℕ in atTop, B n ≠ 0 := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hBpos : 0 < B n := mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))
    exact hBpos.ne'
  change Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => Real.log (OMA.S_oeis_a320238.a n : ℝ)) B
  rw [Asymptotics.isEquivalent_iff_tendsto_one hB_ne]
  rw [Metric.tendsto_atTop]
  intro η hη
  have hup := upper_asymptotic (η := η / 2) (by linarith)
  have hlo := lower_asymptotic (η := η / 2) (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hup.and hlo)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hu, hl⟩ := hN n hn
  rw [Pi.div_apply, Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end OMA.S_oeis_a320238_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a320238.main :=
  OMA.S_oeis_a320238_Proof.main_proof
