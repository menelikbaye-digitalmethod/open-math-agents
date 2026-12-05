import OMAStatements.S_mo_421137

/-!
MathOverflow 421137: the answer is no. Take `c = ρ = 1` and `a_n = 1 + b_n`, where `b` is
supported on the lacunary positions `N j = 2 * 64^j` with `b (N j) = 16^j`. Then
`A(z) = 1/(1 - z) + B(z)` with `B(z) = ∑ 16^j z^(N j)`.

* Using `n r^n (1 - r) ≤ 1`, every spike satisfies `16^j r^(N j) (1 - r) ≤ 4^(-j)/2`, which gives
  `(1 - s) B(s) → 0` as `s ↑ 1` (lemma `tendsto_E`); this is (ii), and (i) follows by comparing the
  partial sums with `B(1 - 1/(2(n+1)))`.
* At `z_k = (1 - η^2) + iη` with `η = 8^(-k)/2` we have `1/2 ≤ |z_k|^(N k) ≤ 9/10`, so the `k`-th
  spike dominates `B(z_k)` and `|1 - z_k| |B(z_k)| ≥ η 16^k/4 = 2^k/8 → ∞`, while `A(z_k)` ~
  `1/(1 - z_k)` would force `|1 - z_k| |B(z_k)| ≤ 1/2`. Since `z_k → 1` inside the disc
  (tangentially), the complex asymptotics fail.
-/

namespace OMA.MO421137

open Filter Topology Asymptotics

/-- Positions of the spikes. -/
def N (j : ℕ) : ℕ := 2 * 64 ^ j

lemma N_inj : Function.Injective N := fun i j h =>
  Nat.pow_right_injective (by norm_num : 2 ≤ 64) (by simpa [N] using h)

/-- Spike heights `16^j` placed at the positions `N j`. -/
noncomputable def b : ℕ → ℝ := Function.extend N (fun j => (16 : ℝ) ^ j) 0

lemma b_N (j : ℕ) : b (N j) = 16 ^ j := N_inj.extend_apply _ _ _

lemma b_eq_zero {n : ℕ} (h : n ∉ Set.range N) : b n = 0 := Function.extend_apply' _ _ _ h

lemma b_nonneg (n : ℕ) : 0 ≤ b n := by
  by_cases h : n ∈ Set.range N
  · obtain ⟨j, rfl⟩ := h
    rw [b_N]
    positivity
  · rw [b_eq_zero h]

/-- The counterexample sequence. -/
noncomputable def a (n : ℕ) : ℝ := 1 + b n

lemma pow_mul_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) : (n : ℝ) * r ^ n * (1 - r) ≤ 1 := by
  have h1 : (n : ℝ) * r ^ n ≤ ∑ i ∈ Finset.range n, r ^ i := by
    simpa using Finset.card_nsmul_le_sum (Finset.range n) (fun i => r ^ i) (r ^ n)
      fun i hi => pow_le_pow_of_le_one hr0 hr1 (Finset.mem_range.1 hi).le
  have h2 := geom_sum_mul r n
  nlinarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hr1), pow_nonneg hr0 n]

lemma spike_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (j : ℕ) :
    (1 - r) * ((16 : ℝ) ^ j * r ^ N j) ≤ (1 / 4) ^ j / 2 := by
  have h := pow_mul_le hr0 hr1 (N j)
  have h16 : (16 : ℝ) ^ j = (1 / 4) ^ j * 64 ^ j := by rw [← mul_pow]; norm_num
  simp only [N, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  rw [h16, N]
  have : (0 : ℝ) ≤ (1 / 4) ^ j := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h this]

variable {𝕜 : Type*} [RCLike 𝕜]

lemma summable_spike {z : 𝕜} (hz : ‖z‖ < 1) : Summable fun j => (16 : 𝕜) ^ j * z ^ N j := by
  refine Summable.of_norm_bounded (((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num)).div_const 2).div_const (1 - ‖z‖)) fun j => ?_
  rw [norm_mul, norm_pow, norm_pow, RCLike.norm_ofNat, le_div_iff₀ (by linarith)]
  linarith [spike_le (norm_nonneg z) hz.le j]

lemma tsum_a {z : 𝕜} (hz : ‖z‖ < 1) :
    Summable (fun n => (a n : 𝕜) * z ^ n) ∧
      ∑' n, (a n : 𝕜) * z ^ n = (1 - z)⁻¹ + ∑' j, (16 : 𝕜) ^ j * z ^ N j := by
  have hcomp : (fun n => (b n : 𝕜) * z ^ n) ∘ N = fun j => (16 : 𝕜) ^ j * z ^ N j := by
    funext j
    simp [b_N, map_ofNat]
  have hz0 : ∀ n ∉ Set.range N, (b n : 𝕜) * z ^ n = 0 := fun n hn => by simp [b_eq_zero hn]
  have hs : Summable fun n => (b n : 𝕜) * z ^ n :=
    (N_inj.summable_iff hz0).1 (hcomp ▸ summable_spike hz)
  have he : ∑' n, (b n : 𝕜) * z ^ n = ∑' j, (16 : 𝕜) ^ j * z ^ N j := by
    rw [← hcomp, ← N_inj.tsum_eq fun n hn => by_contra fun h => hn (hz0 n h)]
    rfl
  have hg := summable_geometric_of_norm_lt_one hz
  have hfun : (fun n => (a n : 𝕜) * z ^ n) = fun n => z ^ n + (b n : 𝕜) * z ^ n := by
    funext n
    simp only [a]
    push_cast
    ring
  rw [hfun]
  exact ⟨hg.add hs, by rw [hg.tsum_add hs, tsum_geometric_of_norm_lt_one hz, he]⟩

lemma tendsto_E :
    Tendsto (fun s : ℝ => (1 - s) * ∑' j, (16 : ℝ) ^ j * s ^ N j) (𝓝[<] 1) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 4 : ℝ) < 1)
  set C := ∑ j ∈ Finset.range K, (16 : ℝ) ^ j
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨min 1 (ε / 2 / (C + 1)), by positivity, fun s hs hd => ?_⟩
  rw [Set.mem_Iio] at hs
  rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith), lt_min_iff,
    lt_div_iff₀ (by linarith)] at hd
  have hs0 : 0 < s := by linarith [hd.1]
  have hsn : ‖s‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hs0]; exact hs
  have hsum := summable_spike hsn
  have hsplit : ∑ j ∈ Finset.range K, (16 : ℝ) ^ j * s ^ N j +
      ∑' i, (16 : ℝ) ^ (i + K) * s ^ N (i + K) = ∑' j, (16 : ℝ) ^ j * s ^ N j :=
    hsum.sum_add_tsum_nat_add K
  have h1 : ∑ j ∈ Finset.range K, (16 : ℝ) ^ j * s ^ N j ≤ C :=
    Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (by positivity) (pow_le_one₀ hs0.le hs.le)
  have hgeo := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
  have h2 : (1 - s) * ∑' i, (16 : ℝ) ^ (i + K) * s ^ N (i + K) ≤ (1 / 4) ^ K * (2 / 3) := by
    rw [← tsum_mul_left]
    calc ∑' i, (1 - s) * ((16 : ℝ) ^ (i + K) * s ^ N (i + K))
        ≤ ∑' i, (1 / 4 : ℝ) ^ K / 2 * (1 / 4) ^ i := by
          refine Summable.tsum_le_tsum (fun i => ?_)
            (((summable_nat_add_iff K).2 hsum).mul_left _) (hgeo.mul_left _)
          calc _ ≤ (1 / 4 : ℝ) ^ (i + K) / 2 := spike_le hs0.le hs.le _
            _ = _ := by rw [pow_add]; ring
      _ = (1 / 4) ^ K * (2 / 3) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          ring
  have hB0 : 0 ≤ ∑' j, (16 : ℝ) ^ j * s ^ N j := tsum_nonneg fun j => by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by linarith) hB0), ← hsplit, mul_add]
  have h3 : (1 - s) * ∑ j ∈ Finset.range K, (16 : ℝ) ^ j * s ^ N j ≤ (1 - s) * C :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  nlinarith [hd.2]

/-- The tangential points. -/
noncomputable def η (k : ℕ) : ℝ := 1 / 2 * (1 / 8) ^ k

/-- `z k = (1 - η^2) + i η` tends to `1` tangentially. -/
noncomputable def z (k : ℕ) : ℂ := ((1 - η k ^ 2 : ℝ) : ℂ) + (η k : ℂ) * Complex.I

lemma η_pos (k : ℕ) : 0 < η k := by unfold η; positivity

lemma η_le (k : ℕ) : η k ≤ 1 / 2 := by
  unfold η
  have : (1 / 8 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

lemma Nη (k : ℕ) : (N k : ℝ) * η k ^ 2 = 1 / 2 := by
  have : (((1 : ℝ) / 8) ^ k) ^ 2 * 64 ^ k = 1 := by
    rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]
    norm_num
  simp only [N, η, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  linear_combination (1 / 2 : ℝ) * this

lemma normSq_z (k : ℕ) : ‖z k‖ ^ 2 = 1 - η k ^ 2 + η k ^ 4 := by
  rw [Complex.sq_norm, z, ← Complex.mk_eq_add_mul_I, Complex.normSq_mk]
  ring

lemma norm_z_lt (k : ℕ) : ‖z k‖ < 1 := by
  have h := normSq_z k
  have hη := η_pos k
  have hη1 := η_le k
  have h4 : η k ^ 4 < η k ^ 2 := by
    have hp := pow_pos hη 2
    have h2 : η k ^ 2 ≤ 1 / 4 := by nlinarith
    have : η k ^ 4 = η k ^ 2 * η k ^ 2 := by ring
    nlinarith [mul_le_mul_of_nonneg_left h2 hp.le]
  by_contra hc
  have := one_le_pow₀ (n := 2) (not_lt.1 hc)
  linarith

lemma one_sub_z (k : ℕ) : η k ≤ ‖1 - z k‖ := by
  have := Complex.abs_im_le_norm (1 - z k)
  simp only [z, Complex.sub_im, Complex.one_im, Complex.add_im, Complex.ofReal_im,
    Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im] at this
  rw [show (0 : ℝ) - (0 + (η k * 1 + 0 * 0)) = -η k by ring, abs_neg,
    abs_of_pos (η_pos k)] at this
  exact this

lemma pow_bounds (k : ℕ) : 1 / 2 ≤ ‖z k‖ ^ N k ∧ ‖z k‖ ^ N k ≤ 9 / 10 := by
  have h := normSq_z k
  have hη := η_pos k
  have hη1 := η_le k
  have hNη := Nη k
  set r := ‖z k‖
  set e := η k
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r ^ N k ≤ 1 := pow_le_one₀ hr0 (norm_z_lt k).le
  have hsq : (r ^ N k) ^ 2 = (r ^ 2) ^ N k := by rw [← pow_mul, ← pow_mul, mul_comm]
  have he2 : e ^ 2 ≤ 1 / 4 := by nlinarith
  constructor
  · have hl : (1 - e ^ 2) ^ N k ≤ (r ^ 2) ^ N k :=
      pow_le_pow_left₀ (by linarith) (by nlinarith [pow_pos hη 4]) _
    have hb := one_add_mul_le_pow (show -2 ≤ -e ^ 2 by linarith) (N k)
    rw [← sub_eq_add_neg] at hb
    nlinarith [pow_nonneg hr0 (N k)]
  · obtain ⟨x, hx⟩ : ∃ x : ℝ, x = e ^ 2 / 2 := ⟨_, rfl⟩
    have hx0 : 0 ≤ x := by rw [hx]; positivity
    have hx1 : x ≤ 1 := by rw [hx]; linarith
    have he4 : e ^ 4 ≤ e ^ 2 / 2 := by
      have : e ^ 4 = e ^ 2 * e ^ 2 := by ring
      nlinarith [pow_pos hη 2]
    have hu : (r ^ 2) ^ N k ≤ (1 - x) ^ N k :=
      pow_le_pow_left₀ (by positivity) (by rw [hx]; linarith) _
    have hb := one_add_mul_le_pow (show -2 ≤ x by linarith) (N k)
    have hp : (1 - x) ^ N k * (1 + x) ^ N k ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (by nlinarith) (by nlinarith)
    have hNx : (N k : ℝ) * x = 1 / 4 := by rw [hx]; linear_combination hNη / 2
    have h45 : (1 - x) ^ N k ≤ 4 / 5 := by
      have : (0 : ℝ) ≤ (1 - x) ^ N k := pow_nonneg (by linarith) _
      nlinarith
    nlinarith [pow_nonneg hr0 (N k)]

lemma tail_le (k i : ℕ) :
    ‖(16 : ℂ) ^ (i + (k + 1)) * z k ^ N (i + (k + 1))‖ ≤ 16 ^ k * (1 / 30) ^ (i + 1) := by
  rw [norm_mul, norm_pow, norm_pow, RCLike.norm_ofNat]
  obtain ⟨-, hu⟩ := pow_bounds k
  have hN : N (i + (k + 1)) = N k * 64 ^ (i + 1) := by
    simp only [N]; rw [show i + (k + 1) = k + (i + 1) by ring, pow_add]; ring
  have hle : 64 * (i + 1) ≤ 64 ^ (i + 1) := by
    rw [pow_succ']
    have := Nat.lt_pow_self (n := i) (a := 64) (by norm_num)
    omega
  have h1 : ‖z k‖ ^ N (i + (k + 1)) ≤ (1 / 500) ^ (i + 1) := by
    rw [hN, pow_mul]
    calc (‖z k‖ ^ N k) ^ 64 ^ (i + 1) ≤ (9 / 10 : ℝ) ^ 64 ^ (i + 1) :=
          pow_le_pow_left₀ (by positivity) hu _
      _ ≤ (9 / 10) ^ (64 * (i + 1)) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
      _ = ((9 / 10) ^ 64) ^ (i + 1) := pow_mul _ _ _
      _ ≤ (1 / 500) ^ (i + 1) := pow_le_pow_left₀ (by positivity) (by norm_num) _
  calc (16 : ℝ) ^ (i + (k + 1)) * ‖z k‖ ^ N (i + (k + 1))
      ≤ 16 ^ (i + (k + 1)) * (1 / 500) ^ (i + 1) := by gcongr
    _ = 16 ^ k * (16 / 500) ^ (i + 1) := by
        rw [show i + (k + 1) = k + (i + 1) by ring, pow_add, div_pow, div_pow, one_pow]
        ring
    _ ≤ 16 ^ k * (1 / 30) ^ (i + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)

lemma B_lower (k : ℕ) : 16 ^ k / 4 ≤ ‖∑' j, (16 : ℂ) ^ j * z k ^ N j‖ := by
  have hsum := summable_spike (norm_z_lt k)
  have hsplit := hsum.sum_add_tsum_nat_add (k + 1)
  rw [Finset.sum_range_succ] at hsplit
  rw [← hsplit]
  set T := ∑' i, (16 : ℂ) ^ (i + (k + 1)) * z k ^ N (i + (k + 1))
  set S := ∑ j ∈ Finset.range k, (16 : ℂ) ^ j * z k ^ N j
  have hk : 16 ^ k / 2 ≤ ‖(16 : ℂ) ^ k * z k ^ N k‖ := by
    rw [norm_mul, norm_pow, norm_pow, RCLike.norm_ofNat]
    have := (pow_bounds k).1
    have : (0 : ℝ) < 16 ^ k := by positivity
    nlinarith
  have hS : ‖S‖ ≤ 16 ^ k / 15 := by
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∑ j ∈ Finset.range k, ‖(16 : ℂ) ^ j * z k ^ N j‖ ≤
        ∑ j ∈ Finset.range k, (16 : ℝ) ^ j := Finset.sum_le_sum fun j _ => by
      rw [norm_mul, norm_pow, norm_pow, RCLike.norm_ofNat]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) (norm_z_lt k).le)
    rw [geom_sum_eq (by norm_num)] at h1
    linarith
  have hT : ‖T‖ ≤ 16 ^ k / 29 := by
    have hgeo := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 30) (by norm_num)
    have hmaj : Summable fun i : ℕ => (16 : ℝ) ^ k * (1 / 30) ^ (i + 1) := by
      exact (hgeo.mul_left ((16 : ℝ) ^ k * (1 / 30))).congr fun i => by ring
    refine (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (tail_le k) hmaj)).trans ?_
    refine (Summable.tsum_le_tsum (tail_le k) (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (tail_le k) hmaj) hmaj).trans (le_of_eq ?_)
    rw [tsum_congr fun i => (by ring : (16 : ℝ) ^ k * (1 / 30) ^ (i + 1) =
      (16 ^ k * (1 / 30)) * (1 / 30) ^ i), tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  have e : (16 : ℂ) ^ k * z k ^ N k = S + (16 : ℂ) ^ k * z k ^ N k + T - S - T := by ring
  have h1 := norm_sub_le (S + (16 : ℂ) ^ k * z k ^ N k + T - S) T
  have h2 := norm_sub_le (S + (16 : ℂ) ^ k * z k ^ N k + T) S
  rw [← e] at h1
  have := hk.trans (h1.trans (add_le_add h2 le_rfl))
  have h16 : (0 : ℝ) < 16 ^ k := by positivity
  linarith

end OMA.MO421137

open Filter Topology Asymptotics OMA.MO421137 in
theorem OMA.solution : type_of% @OMA.S_mo_421137.main := by
  intro h
  have hreal : ∀ s : ℝ, 0 ≤ s → s < 1 → Summable (fun n => a n * s ^ n) ∧
      ∑' n, a n * s ^ n = (1 - s)⁻¹ + ∑' j, (16 : ℝ) ^ j * s ^ N j := fun s hs0 hs1 =>
    tsum_a (𝕜 := ℝ) (by rw [Real.norm_eq_abs, abs_of_nonneg hs0]; exact hs1)
  -- (ii)
  have hii : (fun s : ℝ => ∑' n, a n * s ^ n) ~[𝓝[<] 1] (fun s : ℝ => 1 / (1 - s) ^ (1 : ℝ)) := by
    unfold IsEquivalent
    rw [isLittleO_iff]
    intro c hc
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1),
      (tendsto_order.1 tendsto_E).2 c hc] with s hs hE
    obtain ⟨hs0, hs1⟩ := hs
    have hB0 : 0 ≤ ∑' j, (16 : ℝ) ^ j * s ^ N j := tsum_nonneg fun j => by positivity
    simp only [Pi.sub_apply, Real.rpow_one, (hreal s hs0.le hs1).2, one_div, add_sub_cancel_left,
      norm_inv, Real.norm_eq_abs, abs_of_pos (sub_pos.2 hs1), abs_of_nonneg hB0]
    rw [← div_eq_mul_inv, le_div_iff₀ (sub_pos.2 hs1), mul_comm]
    exact hE.le
  -- (i)
  have hi : (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), a k) ~[atTop]
      (fun n : ℕ => 1 * (n : ℝ) ^ (1 : ℝ) / Real.Gamma (1 + 1)) := by
    unfold IsEquivalent
    rw [isLittleO_iff]
    intro c hc
    have hsn : Tendsto (fun n : ℕ => 1 - 1 / (2 * ((n : ℝ) + 1))) atTop (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have : Tendsto (fun n : ℕ => 1 / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
          refine tendsto_const_nhds.div_atTop ?_
          exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
            (by norm_num)
        simpa using tendsto_const_nhds.sub this
      · simp only [Set.mem_Iio, sub_lt_self_iff]
        positivity
    filter_upwards [hsn.eventually ((tendsto_order.1 tendsto_E).2 (c / 16) (by positivity)),
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / c + 1)] with n hE hn
    set s := 1 - 1 / (2 * ((n : ℝ) + 1))
    have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have h1s : 1 - s = 1 / (2 * ((n : ℝ) + 1)) := by ring
    have hs1 : s < 1 := by rw [sub_lt_self_iff]; positivity
    have hs0 : 0 ≤ s := by
      rw [sub_nonneg, div_le_one (by positivity)]
      linarith
    obtain ⟨hsum, -⟩ := hreal s hs0 hs1
    have hbsum := (tsum_a (𝕜 := ℝ) (z := s)
      (by rw [Real.norm_eq_abs, abs_of_nonneg hs0]; exact hs1)).1
    -- partial sums of `b` against `B(s)`
    obtain ⟨hbs, hbe⟩ : Summable (fun k => b k * s ^ k) ∧
        ∑' k, b k * s ^ k = ∑' j, (16 : ℝ) ^ j * s ^ N j := by
      have hsn' : ‖s‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hs0]; exact hs1
      have h2 := (tsum_a (𝕜 := ℝ) hsn').2
      have h3 := summable_geometric_of_lt_one hs0 hs1
      have hb' : Summable (fun k => b k * s ^ k) := by
        have := (tsum_a (𝕜 := ℝ) hsn').1.sub h3
        refine this.congr fun k => ?_
        simp only [a, RCLike.ofReal_real_eq_id, id]
        ring
      refine ⟨hb', ?_⟩
      have : ∑' n, a n * s ^ n = ∑' n, s ^ n + ∑' k, b k * s ^ k := by
        rw [← h3.tsum_add hb']
        congr 1
        funext k
        simp only [a]
        ring
      have h2' : ∑' n, a n * s ^ n = (1 - s)⁻¹ + ∑' j, (16 : ℝ) ^ j * s ^ N j := h2
      rw [this, tsum_geometric_of_lt_one hs0 hs1] at h2'
      linarith
    have hpow : ∀ k ∈ Finset.range (n + 1), (1 / 2 : ℝ) ≤ s ^ k := fun k hk => by
      have hb := one_add_mul_le_pow (show -2 ≤ -(1 / (2 * ((n : ℝ) + 1))) by
        have : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith) (n + 1)
      rw [mul_neg, ← sub_eq_add_neg] at hb
      have : (n + 1 : ℕ) * (1 / (2 * ((n : ℝ) + 1))) = 1 / 2 := by
        push_cast; field_simp
      calc (1 / 2 : ℝ) = 1 - (n + 1 : ℕ) * (1 / (2 * ((n : ℝ) + 1))) := by rw [this]; norm_num
        _ ≤ s ^ (n + 1) := hb
        _ ≤ s ^ k := pow_le_pow_of_le_one hs0 hs1.le (by simp at hk; omega)
    have hS : ∑ k ∈ Finset.range (n + 1), b k ≤ 2 * ∑' j, (16 : ℝ) ^ j * s ^ N j := by
      rw [← hbe, ← tsum_mul_left]
      calc ∑ k ∈ Finset.range (n + 1), b k ≤ ∑ k ∈ Finset.range (n + 1), 2 * (b k * s ^ k) :=
            Finset.sum_le_sum fun k hk => by nlinarith [hpow k hk, b_nonneg k]
        _ ≤ _ := (hbs.mul_left 2).sum_le_tsum _ fun k _ => by
            have := b_nonneg k; have := pow_nonneg hs0 k; positivity
    have hB : ∑' j, (16 : ℝ) ^ j * s ^ N j ≤ c / 16 * (2 * ((n : ℝ) + 1)) := by
      have := hE.le
      rw [h1s, one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)] at this
      exact this
    have hS0 : 0 ≤ ∑ k ∈ Finset.range (n + 1), b k := Finset.sum_nonneg fun k _ => b_nonneg k
    have heq : ∑ k ∈ Finset.range (n + 1), a k - (n : ℝ) = 1 + ∑ k ∈ Finset.range (n + 1), b k := by
      simp only [a, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring
    simp only [Pi.sub_apply, Real.norm_eq_abs, Real.rpow_one, one_add_one_eq_two,
      Real.Gamma_two, div_one, one_mul, heq, abs_of_nonneg hn0,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + ∑ k ∈ Finset.range (n + 1), b k)]
    have hcn : 2 ≤ c * n := by
      have := mul_le_mul_of_nonneg_left hn hc.le
      rw [mul_add, mul_div_cancel₀ _ hc.ne', mul_one] at this
      linarith
    have hn1 : (1 : ℝ) ≤ n := by have : 0 ≤ 2 / c := by positivity
                                 linarith
    have := le_mul_of_one_le_right hc.le hn1
    linarith
  have h3 := h 1 1 one_pos one_pos a (fun n => by have := b_nonneg n; unfold a; linarith)
    (fun s hs0 hs1 => (hreal s hs0 hs1).1) hi
    (by simpa using hii)
  -- (iii) along `z k`
  have hzt : Tendsto z atTop (𝓝[Metric.ball 0 1] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
    · have hη : Tendsto η atTop (𝓝 0) := by
        have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8)
          (by norm_num)).const_mul (1 / 2 : ℝ)
        rw [mul_zero] at this
        exact this
      have hc : Continuous fun t : ℝ => ((1 - t ^ 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
        fun_prop
      have hzc : z = (fun t : ℝ => ((1 - t ^ 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) ∘ η := rfl
      rw [hzc]
      convert (hc.tendsto 0).comp hη using 2
      simp
    · rw [mem_ball_zero_iff]
      exact norm_z_lt k
  obtain ⟨k, hk, hk3⟩ := ((hzt.eventually (h3.isLittleO.def (by norm_num : (0 : ℝ) < 1 / 2))).and
    (eventually_ge_atTop 3)).exists
  have hz1 : (1 : ℂ) - z k ≠ 0 := by
    intro h0
    have := one_sub_z k
    rw [h0, norm_zero] at this
    linarith [η_pos k]
  have hA : ∑' n, (a n : ℂ) * z k ^ n = (1 - z k)⁻¹ + ∑' j, (16 : ℂ) ^ j * z k ^ N j :=
    (tsum_a (norm_z_lt k)).2
  simp only [Pi.sub_apply] at hk
  rw [show ((1 : ℝ) : ℂ) / (1 - z k) ^ ((1 : ℝ) : ℂ) = (1 - z k)⁻¹ by simp, hA,
    add_sub_cancel_left, norm_inv] at hk
  have hn := norm_pos_iff.2 hz1
  have hB := B_lower k
  have hηz := one_sub_z k
  have h8 : η k * (16 ^ k / 4) = 2 ^ k / 8 := by
    unfold η
    have : (1 / 8 : ℝ) ^ k * 16 ^ k = 2 ^ k := by rw [← mul_pow]; norm_num
    linear_combination (1 / 8 : ℝ) * this
  have h2k : (8 : ℝ) ≤ 2 ^ k := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk3
  have : ‖1 - z k‖ * ‖∑' j, (16 : ℂ) ^ j * z k ^ N j‖ ≤ 1 / 2 := by
    rw [← le_div_iff₀' hn]
    calc _ ≤ 1 / 2 * ‖1 - z k‖⁻¹ := hk
      _ = _ := by ring
  have hprod : η k * (16 ^ k / 4) ≤ ‖1 - z k‖ * ‖∑' j, (16 : ℂ) ^ j * z k ^ N j‖ :=
    mul_le_mul hηz hB (by positivity) (norm_nonneg _)
  linarith
