import OMAStatements.S_mo_426693
import Mathlib

-- Let a ≥ 1, t + a t^a = 1, κ = t^a, so 1 - a κ = t. With weights w k = n^k/k! · D(ak) and u = k/n,
-- H k = ∏_{i<a} (1 - (ak+i)/n)₊, one has the Stein-type identity w (k+1) (k+1)/n = w k H k, whence
--   ∑ w u (u - κ) = ∑ w H (u + 1/n - κ).
-- Since H ≈ h(u) = (1 - a u)₊^a is decreasing in u with h(κ) = κ, this gives ∑ w (u - κ)² ≤ ((1+a²)/n) ∑ w.
-- The ratio is the w-average of g k = ∏_{i<b} (1 - (ak+i)/n)₊, and |g - t^b| ≤ a b |u - κ| + b²/n.

namespace OMA.MO426693

open Finset Filter Topology OMA.S_mo_426693

noncomputable def pr (n : ℕ) (j : ℕ) : ℝ := max (1 - (j : ℝ) / n) 0

lemma pr_nonneg (n j : ℕ) : 0 ≤ pr n j := le_max_right _ _

lemma pr_le_one (n j : ℕ) : pr n j ≤ 1 := by
  unfold pr
  apply max_le _ zero_le_one
  have : (0 : ℝ) ≤ (j : ℝ) / n := by positivity
  linarith

lemma dp_eq (n j : ℕ) : distinctProb n j = ∏ i ∈ range j, pr n i := rfl

lemma dp_add (n j b : ℕ) : distinctProb n (j + b) = distinctProb n j * ∏ i ∈ range b, pr n (j + i) := by
  rw [dp_eq, dp_eq, prod_range_add]

lemma dp_nonneg (n j : ℕ) : 0 ≤ distinctProb n j := prod_nonneg fun i _ => pr_nonneg n i

lemma dp_zero {n j : ℕ} (hn : 0 < n) (h : n < j) : distinctProb n j = 0 := by
  rw [dp_eq]
  refine prod_eq_zero (mem_range.2 h) ?_
  unfold pr
  have : (n : ℝ) ≠ 0 := by positivity
  rw [div_self this]; simp

/-- products of numbers in `[0,1]` are Lipschitz -/
lemma prod_lip (m : ℕ) (x y : ℕ → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    (hy0 : ∀ i, 0 ≤ y i) (hy1 : ∀ i, y i ≤ 1) :
    |∏ i ∈ range m, x i - ∏ i ∈ range m, y i| ≤ ∑ i ∈ range m, |x i - y i| := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, prod_range_succ, sum_range_succ]
    have hX1 : ∏ i ∈ range m, x i ≤ 1 := prod_le_one (fun i _ => hx0 i) fun i _ => hx1 i
    have hX0 : 0 ≤ ∏ i ∈ range m, x i := prod_nonneg fun i _ => hx0 i
    have e : (∏ i ∈ range m, x i) * x m - (∏ i ∈ range m, y i) * y m =
        (∏ i ∈ range m, x i) * (x m - y m) + (∏ i ∈ range m, x i - ∏ i ∈ range m, y i) * y m := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hX0, abs_of_nonneg (hy0 m)]
    have h1 := mul_le_mul_of_nonneg_right hX1 (abs_nonneg (x m - y m))
    have h2 := mul_le_mul_of_nonneg_left (hy1 m) (abs_nonneg (∏ i ∈ range m, x i - ∏ i ∈ range m, y i))
    linarith

section

variable (a n : ℕ)

noncomputable def w (k : ℕ) : ℝ := (n : ℝ) ^ k / (k.factorial : ℝ) * distinctProb n (a * k)
noncomputable def H (k : ℕ) : ℝ := ∏ i ∈ range a, pr n (a * k + i)
noncomputable def u (k : ℕ) : ℝ := (k : ℝ) / n

variable {a n}

lemma w_nonneg (k : ℕ) : 0 ≤ w a n k := mul_nonneg (by positivity) (dp_nonneg _ _)

lemma w_zero (ha : 1 ≤ a) (hn : 0 < n) {k : ℕ} (h : n < k) : w a n k = 0 := by
  unfold w
  rw [dp_zero hn (lt_of_lt_of_le h (Nat.le_mul_of_pos_left k ha)), mul_zero]

lemma stein (hn : 0 < n) (k : ℕ) : w a n (k + 1) * u n (k + 1) = w a n k * H a n k := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  unfold w H u
  rw [Nat.mul_succ, dp_add, Nat.factorial_succ]
  push_cast
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- the summed identity -/
lemma stein_sum (ha : 1 ≤ a) (hn : 0 < n) (F : ℕ → ℝ) :
    ∑ k ∈ range (n + 1), w a n k * u n k * F k = ∑ k ∈ range (n + 1), w a n k * H a n k * F (k + 1) := by
  rw [sum_range_succ', sum_range_succ (fun k => w a n k * H a n k * F (k + 1))]
  have h0 : w a n 0 * u n 0 * F 0 = 0 := by simp [u]
  have h1 : w a n n * H a n n = 0 := by
    rw [← stein hn, w_zero ha hn (Nat.lt_succ_self n), zero_mul]
  rw [h0, h1, zero_mul]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [stein hn]

variable {t : ℝ}

lemma u_nonneg (k : ℕ) : 0 ≤ u n k := by unfold u; positivity

lemma pr_lip (hn : 0 < n) (ht : 0 ≤ t) (κ : ℝ) (hκ : 1 - a * κ = t) (k i : ℕ) :
    |pr n (a * k + i) - t| ≤ a * |u n k - κ| + (i : ℝ) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : |pr n (a * k + i) - t| ≤ |(1 - ((a * k + i : ℕ) : ℝ) / n) - t| := by
    unfold pr
    have := abs_max_sub_max_le_abs (1 - ((a * k + i : ℕ) : ℝ) / n) t 0
    rwa [max_eq_left ht] at this
  refine h1.trans ?_
  have e : (1 - ((a * k + i : ℕ) : ℝ) / n) - t = -(a * (u n k - κ)) + -((i : ℝ) / n) := by
    unfold u
    push_cast
    rw [← hκ]
    field_simp
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_neg, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ a from Nat.cast_nonneg a),
    abs_of_nonneg (show (0 : ℝ) ≤ (i : ℝ) / n by positivity)]

/-- pointwise inequality -/
lemma pointwise (ha : 1 ≤ a) (hn : 0 < n) (ht : 0 < t) (heq : t + a * t ^ a = 1) (k : ℕ)
    (hk : k ≤ n) : (u n k - t ^ a) ^ 2 ≤ (u n k - H a n k) * (u n k - t ^ a) + (a : ℝ) ^ 2 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set κ := t ^ a with hκd
  have hκ : 1 - a * κ = t := by linarith
  have hκ0 : 0 < κ := pow_pos ht a
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hκ1 : κ ≤ 1 := by nlinarith
  have hu0 := u_nonneg (n := n) k
  have hu1 : u n k ≤ 1 := by
    unfold u; rw [div_le_one hn']; exact_mod_cast hk
  -- `h = (1 - a u)₊^a`
  set q := max (1 - a * u n k) 0 with hq
  have hq0 : 0 ≤ q := le_max_right _ _
  have hq1 : q ≤ 1 := max_le (by nlinarith) zero_le_one
  have hprq : ∀ i, |pr n (a * k + i) - q| ≤ (i : ℝ) / n := by
    intro i
    have h1 := abs_max_sub_max_le_abs (1 - ((a * k + i : ℕ) : ℝ) / n) (1 - a * u n k) 0
    refine h1.trans (le_of_eq ?_)
    have e : (1 - ((a * k + i : ℕ) : ℝ) / n) - (1 - a * u n k) = -((i : ℝ) / n) := by
      unfold u; push_cast; field_simp; ring
    rw [e, abs_neg, abs_of_nonneg (by positivity)]
  have hH : |H a n k - q ^ a| ≤ (a : ℝ) ^ 2 / n := by
    have h1 := prod_lip a (fun i => pr n (a * k + i)) (fun _ => q) (fun i => pr_nonneg _ _)
      (fun i => pr_le_one _ _) (fun _ => hq0) fun _ => hq1
    rw [prod_const, card_range] at h1
    refine h1.trans ?_
    have h2 : ∑ i ∈ range a, |pr n (a * k + i) - q| ≤ ∑ _i ∈ range a, (a : ℝ) / n := by
      refine sum_le_sum fun i hi => (hprq i).trans ?_
      have : (i : ℝ) ≤ a := by exact_mod_cast (mem_range.1 hi).le
      gcongr
    refine h2.trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]; ring
  -- monotonicity of `h`
  have hmono : 0 ≤ (κ - q ^ a) * (u n k - κ) := by
    rcases le_total κ (u n k) with h | h
    · have hqt : q ≤ t := max_le (by nlinarith) ht.le
      have : q ^ a ≤ κ := pow_le_pow_left₀ hq0 hqt a
      exact mul_nonneg (by linarith) (by linarith)
    · have hqt : t ≤ q := le_trans (by nlinarith) (le_max_left _ _)
      have : κ ≤ q ^ a := pow_le_pow_left₀ ht.le hqt a
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have habs : |u n k - κ| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have h3 : |(q ^ a - H a n k) * (u n k - κ)| ≤ (a : ℝ) ^ 2 / n := by
    rw [abs_mul, abs_sub_comm]
    calc _ ≤ (a : ℝ) ^ 2 / n * 1 := mul_le_mul hH habs (abs_nonneg _) (by positivity)
      _ = _ := mul_one _
  have h4 := (abs_le.1 h3).1
  nlinarith

/-- variance bound -/
lemma variance (ha : 1 ≤ a) (hn : 0 < n) (ht : 0 < t) (heq : t + a * t ^ a = 1) :
    ∑ k ∈ range (n + 1), w a n k * (u n k - t ^ a) ^ 2 ≤
      (1 + (a : ℝ) ^ 2) / n * ∑ k ∈ range (n + 1), w a n k := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := stein_sum ha hn (fun k => u n k - t ^ a)
  have h2 : ∑ k ∈ range (n + 1), w a n k * ((u n k - H a n k) * (u n k - t ^ a)) =
      ∑ k ∈ range (n + 1), w a n k * H a n k * (1 / n) := by
    have e : ∀ k, w a n k * ((u n k - H a n k) * (u n k - t ^ a)) =
        w a n k * u n k * (u n k - t ^ a) - w a n k * H a n k * (u n k - t ^ a) := fun k => by ring
    simp only [e]
    rw [sum_sub_distrib, h1, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    have : u n (k + 1) = u n k + 1 / n := by unfold u; push_cast; ring
    rw [this]; ring
  have hHle : ∀ k, H a n k ≤ 1 := fun k => prod_le_one (fun i _ => pr_nonneg _ _) fun i _ => pr_le_one _ _
  calc _ ≤ ∑ k ∈ range (n + 1), w a n k * ((u n k - H a n k) * (u n k - t ^ a) + (a : ℝ) ^ 2 / n) :=
        sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
          (pointwise ha hn ht heq k (by have := mem_range.1 hk; omega)) (w_nonneg k)
    _ = ∑ k ∈ range (n + 1), w a n k * H a n k * (1 / n) +
        ∑ k ∈ range (n + 1), w a n k * ((a : ℝ) ^ 2 / n) := by
        rw [← h2, ← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
    _ ≤ ∑ k ∈ range (n + 1), w a n k * (1 / n) + ∑ k ∈ range (n + 1), w a n k * ((a : ℝ) ^ 2 / n) := by
        gcongr with k _
        have := mul_le_mul_of_nonneg_left (hHle k) (w_nonneg (a := a) (n := n) k)
        linarith
    _ = _ := by rw [← sum_mul, ← sum_mul]; ring

lemma series_eq (ha : 1 ≤ a) (hn : 0 < n) (b : ℕ) :
    series n a b = ∑ k ∈ range (n + 1), w a n k * ∏ i ∈ range b, pr n (a * k + i) := by
  unfold series
  rw [tsum_eq_sum (s := range (n + 1))]
  · refine sum_congr rfl fun k _ => ?_
    rw [dp_add, w]; ring
  · intro k hk
    have hk' : n < k := by
      by_contra h; exact hk (mem_range.2 (by omega))
    have h1 := w_zero ha hn hk'
    rw [dp_add, ← mul_assoc]
    change w a n k * _ = 0
    rw [h1, zero_mul]

lemma w_sum_pos (hn : 0 < n) : 0 < ∑ k ∈ range (n + 1), w a n k := by
  refine sum_pos' (fun k _ => w_nonneg k) ⟨0, mem_range.2 (by omega), ?_⟩
  simp [w, dp_eq]

/-- quantitative estimate -/
lemma estimate (ha : 1 ≤ a) (hn : 0 < n) (ht : 0 < t) (heq : t + a * t ^ a = 1) (b : ℕ) :
    |series n a b / series n a 0 - t ^ b| ≤
      (a * b * (2 + (a : ℝ) ^ 2) / 2) * (1 / Real.sqrt n) + (b : ℝ) ^ 2 * (1 / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  have hsq2 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn'.le
  set W := ∑ k ∈ range (n + 1), w a n k with hW
  have hWpos : 0 < W := w_sum_pos hn
  have hκ : 1 - a * t ^ a = t := by linarith
  have ht1 : t ≤ 1 := by
    have : 0 ≤ (a : ℝ) * t ^ a := by positivity
    linarith
  have h0 : series n a 0 = W := by
    rw [series_eq ha hn]; simp [hW]
  have hg : ∀ k, |∏ i ∈ range b, pr n (a * k + i) - t ^ b| ≤ a * b * |u n k - t ^ a| + (b : ℝ) ^ 2 / n := by
    intro k
    have h1 := prod_lip b (fun i => pr n (a * k + i)) (fun _ => t) (fun i => pr_nonneg _ _)
      (fun i => pr_le_one _ _) (fun _ => ht.le) fun _ => ht1
    rw [prod_const, card_range] at h1
    refine h1.trans ?_
    have h2 : ∑ i ∈ range b, |pr n (a * k + i) - t| ≤ ∑ _i ∈ range b, (a * |u n k - t ^ a| + (b : ℝ) / n) := by
      refine sum_le_sum fun i hi => (pr_lip hn ht.le _ hκ k i).trans ?_
      have : (i : ℝ) ≤ b := by exact_mod_cast (mem_range.1 hi).le
      gcongr
    refine h2.trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]; ring
  have hamgm : ∀ x : ℝ, |x| ≤ (x ^ 2 * Real.sqrt n + 1 / Real.sqrt n) / 2 := by
    intro x
    have h1 : 0 ≤ (|x| * Real.sqrt n - 1) ^ 2 / Real.sqrt n := by positivity
    have h2 : (|x| * Real.sqrt n - 1) ^ 2 / Real.sqrt n =
        x ^ 2 * Real.sqrt n + 1 / Real.sqrt n - 2 * |x| := by
      have : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      rw [this]
      field_simp
      ring
    linarith
  have hE : ∑ k ∈ range (n + 1), w a n k * |u n k - t ^ a| ≤ (2 + (a : ℝ) ^ 2) / 2 * (1 / Real.sqrt n) * W := by
    have hv := variance ha hn ht heq
    calc _ ≤ ∑ k ∈ range (n + 1), w a n k * (((u n k - t ^ a) ^ 2 * Real.sqrt n + 1 / Real.sqrt n) / 2) :=
          sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hamgm _) (w_nonneg k)
      _ = Real.sqrt n / 2 * ∑ k ∈ range (n + 1), w a n k * (u n k - t ^ a) ^ 2 + 1 / Real.sqrt n / 2 * W := by
          rw [hW, mul_sum, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun k _ => by ring
      _ ≤ Real.sqrt n / 2 * ((1 + (a : ℝ) ^ 2) / n * W) + 1 / Real.sqrt n / 2 * W := by gcongr
      _ = _ := by
          have : Real.sqrt n / n = 1 / Real.sqrt n := by
            rw [div_eq_div_iff hn'.ne' hsq.ne', hsq2, one_mul]
          calc _ = (1 + (a : ℝ) ^ 2) / 2 * (Real.sqrt n / n) * W + 1 / Real.sqrt n / 2 * W := by ring
            _ = _ := by rw [this]; ring
  rw [h0, series_eq ha hn]
  have e : (∑ k ∈ range (n + 1), w a n k * ∏ i ∈ range b, pr n (a * k + i)) / W - t ^ b =
      (∑ k ∈ range (n + 1), w a n k * (∏ i ∈ range b, pr n (a * k + i) - t ^ b)) / W := by
    simp only [mul_sub]
    rw [sum_sub_distrib, ← sum_mul, ← hW, sub_div, mul_div_cancel_left₀ _ hWpos.ne']
  rw [e, abs_div, abs_of_pos hWpos, div_le_iff₀ hWpos]
  calc _ ≤ ∑ k ∈ range (n + 1), |w a n k * (∏ i ∈ range b, pr n (a * k + i) - t ^ b)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range (n + 1), w a n k * (a * b * |u n k - t ^ a| + (b : ℝ) ^ 2 / n) := by
        refine sum_le_sum fun k _ => ?_
        rw [abs_mul, abs_of_nonneg (w_nonneg k)]
        exact mul_le_mul_of_nonneg_left (hg k) (w_nonneg k)
    _ = a * b * ∑ k ∈ range (n + 1), w a n k * |u n k - t ^ a| + (b : ℝ) ^ 2 / n * W := by
        rw [hW, mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun k _ => by ring
    _ ≤ a * b * ((2 + (a : ℝ) ^ 2) / 2 * (1 / Real.sqrt n) * W) + (b : ℝ) ^ 2 / n * W := by gcongr
    _ = _ := by ring

end

end OMA.MO426693

open OMA.MO426693 OMA.S_mo_426693 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_426693.main := by
  intro a b
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · refine ⟨1, one_pos, by simp, fun s _ hs => by simpa using hs, ?_⟩
    have hs : ∀ n : ℕ, series (n + 1) 0 b / series (n + 1) 0 0 = distinctProb (n + 1) b := by
      intro n
      have h1 : ∀ c, series (n + 1) 0 c =
          (∑' k : ℕ, ((n + 1 : ℕ) : ℝ) ^ k / (k.factorial : ℝ)) * distinctProb (n + 1) c := by
        intro c
        unfold series
        simp only [zero_mul, zero_add]
        rw [tsum_mul_right]
      have h2 : (∑' k : ℕ, ((n + 1 : ℕ) : ℝ) ^ k / (k.factorial : ℝ)) ≠ 0 := by
        have : Real.exp ((n + 1 : ℕ) : ℝ) = ∑' k : ℕ, ((n + 1 : ℕ) : ℝ) ^ k / (k.factorial : ℝ) := by
          rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        rw [← this]; exact (Real.exp_pos _).ne'
      have h3 : distinctProb (n + 1) 0 = 1 := by simp [dp_eq]
      rw [h1, h1, h3, mul_one, mul_div_cancel_left₀ _ h2]
    simp only [hs, one_pow]
    have hlim : ∀ i : ℕ, Tendsto (fun n : ℕ => pr (n + 1) i) atTop (𝓝 1) := by
      intro i
      have h1 : Tendsto (fun n : ℕ => (i : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        (tendsto_const_div_atTop_nhds_zero_nat (i : ℝ)).comp (tendsto_add_atTop_nat 1)
      have h2 : Tendsto (fun n : ℕ => max (1 - (i : ℝ) / ((n + 1 : ℕ) : ℝ)) 0) atTop (𝓝 (max (1 - 0) 0)) :=
        (tendsto_const_nhds.sub h1).max tendsto_const_nhds
      rw [sub_zero, max_eq_left zero_le_one] at h2
      exact h2
    have := tendsto_finsetProd (Finset.range b) fun i _ => hlim i
    simpa [dp_eq] using this
  · -- the root
    have hcont : Continuous fun s : ℝ => s + (a : ℝ) * s ^ a := by fun_prop
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    obtain ⟨t, ht, heq⟩ := intermediate_value_Icc (zero_le_one (α := ℝ)) hcont.continuousOn
      (show (1 : ℝ) ∈ Set.Icc _ _ by
        constructor
        · simp [ha.ne']
        · simp)
    have ht0 : 0 < t := by
      rcases ht.1.eq_or_lt with h | h
      · exfalso
        rw [← h] at heq
        simp [ha.ne'] at heq
      · exact h
    refine ⟨t, ht0, heq, fun s hs hs1 => ?_, ?_⟩
    · have hmono : ∀ x y : ℝ, 0 < x → x < y → x + (a : ℝ) * x ^ a < y + (a : ℝ) * y ^ a := by
        intro x y hx hxy
        have : x ^ a ≤ y ^ a := pow_le_pow_left₀ hx.le hxy.le a
        nlinarith
      rcases lt_trichotomy s t with h | h | h
      · have := hmono s t hs h; simp only at heq; linarith
      · exact h
      · have := hmono t s ht0 h; simp only at heq; linarith
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      have h1 : Tendsto (fun n : ℕ => (a * b * (2 + (a : ℝ) ^ 2) / 2) * (1 / Real.sqrt ((n + 1 : ℕ) : ℝ))
          + (b : ℝ) ^ 2 * (1 / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
        have hn : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
        have h2 : Tendsto (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
          simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hn
        have h3 : Tendsto (fun n : ℕ => 1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
          simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hn)
        have := (h3.const_mul (a * b * (2 + (a : ℝ) ^ 2) / 2)).add (h2.const_mul ((b : ℝ) ^ 2))
        simpa using this
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h1
      rw [Real.norm_eq_abs]
      exact estimate ha (Nat.succ_pos n) ht0 heq b
