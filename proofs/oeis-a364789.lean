import OMAStatements.S_oeis_a364789
import Mathlib

/-!
# Benford's law for n^(n^2)

The base ten logarithm of the n-th term is n^2 log10 n.  Weyl sums of A n^2 log n are handled by two
van der Corput differencing steps: the second difference of x^2 log x is
2 r s log n + 3 r s + o(1), and the means of n^(i g) have modulus tending to 1/|1 + i g|.
-/

open Finset Filter Topology

namespace Benf

noncomputable def avg (u : ℕ → ℂ) (N : ℕ) : ℂ := (∑ n ∈ range N, u n) / N

noncomputable def ex (x : ℝ) : ℂ := Complex.exp (x * Complex.I)

lemma ex_norm (x : ℝ) : ‖ex x‖ = 1 := Complex.norm_exp_ofReal_mul_I x
lemma ex_add (x y : ℝ) : ex (x + y) = ex x * ex y := by unfold ex; rw [← Complex.exp_add]; congr 1; push_cast; ring
lemma ex_conj (x : ℝ) : (starRingEnd ℂ) (ex x) = ex (-x) := by
  unfold ex; rw [← Complex.exp_conj]; congr 1; simp
lemma ex_cont : Continuous ex := by unfold ex; fun_prop

/-! ### van der Corput -/

lemma shift_sum (u : ℕ → ℂ) (hu : ∀ n, ‖u n‖ ≤ 1) (N h : ℕ) : ‖∑ n ∈ range N, u (n + h) - ∑ n ∈ range N, u n‖ ≤ 2 * h := by
  induction h with
  | zero => simp
  | succ h ih =>
    have e : ∑ n ∈ range N, u (n + (h + 1)) - ∑ n ∈ range N, u (n + h) = u (N + h) - u h := by
      have := Finset.sum_range_sub (fun n => u (n + h)) N
      rw [zero_add] at this
      rw [← this, ← sum_sub_distrib]
      exact sum_congr rfl fun n _ => by rw [show n + 1 + h = n + (h + 1) by ring]
    have e2 : ∑ n ∈ range N, u (n + (h + 1)) - ∑ n ∈ range N, u n = (u (N + h) - u h) + (∑ n ∈ range N, u (n + h) - ∑ n ∈ range N, u n) := by rw [← e]; ring
    rw [e2]
    have h1 := norm_sub_le (u (N + h)) (u h)
    have h2 := hu (N + h)
    have h3 := hu h
    refine (norm_add_le _ _).trans ?_
    push_cast
    linarith

noncomputable def corr (u : ℕ → ℂ) (h n : ℕ) : ℂ := u (n + h) * (starRingEnd ℂ) (u n)

lemma corr_norm (u : ℕ → ℂ) (hu : ∀ n, ‖u n‖ ≤ 1) (h n : ℕ) : ‖corr u h n‖ ≤ 1 := by
  unfold corr; rw [norm_mul, RCLike.norm_conj]; exact mul_le_one₀ (hu _) (norm_nonneg _) (hu _)

lemma pair_sum (u : ℕ → ℂ) (hu : ∀ n, ‖u n‖ ≤ 1) (N H a b : ℕ) (ha : a < H) (hb : b < H) :
    ‖∑ n ∈ range N, u (n + a) * (starRingEnd ℂ) (u (n + b))‖ ≤ ‖∑ n ∈ range N, corr u (max a b - min a b) n‖ + 2 * H := by
  have key : ∀ a b : ℕ, b ≤ a → a < H → ‖∑ n ∈ range N, u (n + a) * (starRingEnd ℂ) (u (n + b))‖ ≤ ‖∑ n ∈ range N, corr u (a - b) n‖ + 2 * H := by
    intro a b hba ha
    have e : ∑ n ∈ range N, u (n + a) * (starRingEnd ℂ) (u (n + b)) = ∑ n ∈ range N, corr u (a - b) (n + b) := by
      refine sum_congr rfl fun n _ => ?_
      unfold corr; rw [show n + b + (a - b) = n + a by omega]
    have h1 := shift_sum (corr u (a - b)) (corr_norm u hu _) N b
    rw [e]
    have h2 := norm_add_le (∑ n ∈ range N, corr u (a - b) (n + b) - ∑ n ∈ range N, corr u (a - b) n) (∑ n ∈ range N, corr u (a - b) n)
    rw [sub_add_cancel] at h2
    have h3 : (b:ℝ) ≤ H := by exact_mod_cast (by omega : b ≤ H)
    linarith
  rcases le_total b a with h | h
  · rw [max_eq_left h, min_eq_right h]; exact key a b h ha
  · rw [max_eq_right h, min_eq_left h]
    have := key b a h hb
    have e : ∑ n ∈ range N, u (n + a) * (starRingEnd ℂ) (u (n + b)) = (starRingEnd ℂ) (∑ n ∈ range N, u (n + b) * (starRingEnd ℂ) (u (n + a))) := by
      rw [map_sum]; refine sum_congr rfl fun n _ => ?_
      rw [map_mul, Complex.conj_conj, mul_comm]
    rw [e, RCLike.norm_conj]; exact this

/-- The van der Corput inequality. -/
lemma vdc (u : ℕ → ℂ) (hu : ∀ n, ‖u n‖ ≤ 1) (N H : ℕ) (hH : 1 ≤ H) :
    (H:ℝ) ^ 2 * (‖∑ n ∈ range N, u n‖) ^ 2 ≤ 2 * (N * (H * N + 2 * H * ∑ h ∈ Ico 1 H, ‖∑ n ∈ range N, corr u h n‖ + 2 * (H:ℝ) ^ 3)) + 8 * (H:ℝ) ^ 4 := by
  set S := ∑ n ∈ range N, u n with hS
  set D := ∑ n ∈ range N, ∑ h ∈ range H, u (n + h) with hD
  have h1 : ‖(H:ℂ) * S - D‖ ≤ 2 * (H:ℝ) ^ 2 := by
    have e : (H:ℂ) * S - D = ∑ h ∈ range H, (S - ∑ n ∈ range N, u (n + h)) := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, hD, sum_comm]
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ h ∈ range H, (2 * (H:ℝ)) := by
          refine sum_le_sum fun h hh => ?_
          rw [norm_sub_rev]
          refine (shift_sum u hu N h).trans ?_
          have : (h:ℝ) ≤ H := by exact_mod_cast (mem_range.1 hh).le
          linarith
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  have h2 : ‖D‖ ^ 2 ≤ N * ∑ n ∈ range N, ‖∑ h ∈ range H, u (n + h)‖ ^ 2 := by
    have := sum_mul_sq_le_sq_mul_sq (range N) (fun _ => (1:ℝ)) (fun n => ‖∑ h ∈ range H, u (n + h)‖)
    simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at this
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) this
  have h3 : ∑ n ∈ range N, ‖∑ h ∈ range H, u (n + h)‖ ^ 2 ≤ H * N + 2 * H * ∑ h ∈ Ico 1 H, ‖∑ n ∈ range N, corr u h n‖ + 2 * (H:ℝ) ^ 3 := by
    have e : ((∑ n ∈ range N, ‖∑ h ∈ range H, u (n + h)‖ ^ 2 : ℝ) : ℂ) = ∑ a ∈ range H, ∑ b ∈ range H, ∑ n ∈ range N, u (n + a) * (starRingEnd ℂ) (u (n + b)) := by
      push_cast
      have : ∀ n ∈ range N, ((‖∑ h ∈ range H, u (n + h)‖ : ℂ)) ^ 2 = ∑ a ∈ range H, ∑ b ∈ range H, u (n + a) * (starRingEnd ℂ) (u (n + b)) := by
        intro n _
        rw [← Complex.mul_conj', map_sum, sum_mul_sum]
      rw [sum_congr rfl this, sum_comm]
      refine sum_congr rfl fun a _ => sum_comm
    have e2 : ∑ n ∈ range N, ‖∑ h ∈ range H, u (n + h)‖ ^ 2 = ‖((∑ n ∈ range N, ‖∑ h ∈ range H, u (n + h)‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
    rw [e2, e]
    have hc0 : ‖∑ n ∈ range N, corr u 0 n‖ ≤ N := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ n ∈ range N, (1:ℝ) := sum_le_sum fun n _ => corr_norm u hu 0 n
        _ = N := by simp
    set C : ℕ → ℝ := fun h => ‖∑ n ∈ range N, corr u h n‖ with hC
    have hC0 : ∀ h, 0 ≤ C h := fun h => norm_nonneg _
    have row : ∀ a ∈ range H, ∑ b ∈ range H, C (max a b - min a b) ≤ N + 2 * ∑ h ∈ Ico 1 H, C h := by
      intro a ha
      rw [mem_range] at ha
      have s1 : range H = range a ∪ ({a} ∪ Ico (a + 1) H) := by
        ext x; simp only [mem_range, mem_union, mem_singleton, mem_Ico]; omega
      rw [s1, sum_union (by rw [disjoint_left]; intro x h1 h2; simp only [mem_range, mem_union, mem_singleton, mem_Ico] at h1 h2; omega),
        sum_union (by rw [disjoint_left]; intro x h1 h2; simp only [mem_singleton, mem_Ico] at h1 h2; omega), sum_singleton]
      have p1 : ∑ b ∈ range a, C (max a b - min a b) ≤ ∑ h ∈ Ico 1 H, C h := by
        have : ∑ b ∈ range a, C (max a b - min a b) = ∑ h ∈ (range a).image (fun b => a - b), C h := by
          rw [sum_image (by intro x hx y hy hxy; simp only [coe_range, Set.mem_Iio] at hx hy; simp only at hxy; omega)]
          refine sum_congr rfl fun b hb => ?_
          rw [mem_range] at hb
          rw [max_eq_left hb.le, min_eq_right hb.le]
        rw [this]
        refine sum_le_sum_of_subset_of_nonneg ?_ fun h _ _ => hC0 h
        intro h hh; simp only [mem_image, mem_range, mem_Ico] at hh ⊢; omega
      have p2 : ∑ b ∈ Ico (a + 1) H, C (max a b - min a b) ≤ ∑ h ∈ Ico 1 H, C h := by
        have : ∑ b ∈ Ico (a + 1) H, C (max a b - min a b) = ∑ h ∈ (Ico (a + 1) H).image (fun b => b - a), C h := by
          rw [sum_image (by intro x hx y hy hxy; simp only [coe_Ico, Set.mem_Ico] at hx hy; simp only at hxy; omega)]
          refine sum_congr rfl fun b hb => ?_
          rw [mem_Ico] at hb
          rw [max_eq_right (by omega), min_eq_left (by omega)]
        rw [this]
        refine sum_le_sum_of_subset_of_nonneg ?_ fun h _ _ => hC0 h
        intro h hh; simp only [mem_image, mem_Ico] at hh ⊢; omega
      have p0 : C (max a a - min a a) ≤ N := by rw [max_self, min_self, Nat.sub_self]; exact hc0
      linarith
    calc _ ≤ ∑ a ∈ range H, ∑ b ∈ range H, ‖∑ n ∈ range N, u (n + a) * (starRingEnd ℂ) (u (n + b))‖ :=
          (norm_sum_le _ _).trans (sum_le_sum fun a _ => norm_sum_le _ _)
      _ ≤ ∑ a ∈ range H, ∑ b ∈ range H, (C (max a b - min a b) + 2 * H) :=
          sum_le_sum fun a ha => sum_le_sum fun b hb => pair_sum u hu N H a b (mem_range.1 ha) (mem_range.1 hb)
      _ = ∑ a ∈ range H, (∑ b ∈ range H, C (max a b - min a b) + 2 * H * H) := by
          refine sum_congr rfl fun a _ => ?_
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ ∑ a ∈ range H, (N + 2 * ∑ h ∈ Ico 1 H, C h + 2 * H * H) := sum_le_sum fun a ha => by have := row a ha; linarith
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  have hHr : (0:ℝ) ≤ H := by positivity
  have h4 : (H:ℝ) * ‖S‖ ≤ ‖D‖ + 2 * (H:ℝ) ^ 2 := by
    have : ‖(H:ℂ) * S‖ ≤ ‖(H:ℂ) * S - D‖ + ‖D‖ := by
      have := norm_add_le ((H:ℂ) * S - D) D; rwa [sub_add_cancel] at this
    rw [norm_mul, Complex.norm_natCast] at this
    linarith
  have h5 : (H:ℝ) ^ 2 * ‖S‖ ^ 2 ≤ 2 * ‖D‖ ^ 2 + 8 * (H:ℝ) ^ 4 := by
    have h6 : ((H:ℝ) * ‖S‖) ^ 2 ≤ (‖D‖ + 2 * (H:ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
    nlinarith [sq_nonneg (‖D‖ - 2 * (H:ℝ) ^ 2)]
  have h7 : ‖D‖ ^ 2 ≤ N * (H * N + 2 * H * ∑ h ∈ Ico 1 H, ‖∑ n ∈ range N, corr u h n‖ + 2 * (H:ℝ) ^ 3) := h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  linarith

/-- The limiting form. -/
theorem vdc_lim (u : ℕ → ℂ) (hu : ∀ n, ‖u n‖ ≤ 1) (δ : ℕ → ℝ) (hδ : ∀ h, 1 ≤ h → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ‖avg (corr u h) N‖ ≤ δ h + ε)
    (hsum : Tendsto (fun H : ℕ => (∑ h ∈ Ico 1 H, δ h) / H) atTop (𝓝 0)) : Tendsto (avg u) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  have e1 := hsum.eventually (gt_mem_nhds (show (0:ℝ) < ε ^ 2 / 32 by positivity))
  obtain ⟨H, hH1, hH2, hH3⟩ := (e1.and ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (32 / ε ^ 2 + 1)).and (eventually_ge_atTop 1))).exists
  have hHr : (0:ℝ) < H := by exact_mod_cast hH3
  rw [div_lt_iff₀ hHr] at hH1
  have hall : ∀ᶠ N : ℕ in atTop, ∀ h ∈ Ico 1 H, ‖avg (corr u h) N‖ ≤ δ h + ε ^ 2 / 32 := by
    rw [Filter.eventually_all_finset]
    intro h hh
    exact hδ h (mem_Ico.1 hh).1 _ (by positivity)
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (hall.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (64 * (H:ℝ) ^ 2 / ε ^ 2 + 64 * H / ε ^ 2 + 1)))
  refine ⟨N0 + 1, fun N hN => ?_⟩
  obtain ⟨h1, h2⟩ := hN0 N (by omega)
  have hNr : (0:ℝ) < N := by have : 0 ≤ 64 * (H:ℝ) ^ 2 / ε ^ 2 + 64 * H / ε ^ 2 := by positivity
                             linarith
  rw [dist_zero_right]
  have hv := vdc u hu N H hH3
  have hcs : ∑ h ∈ Ico 1 H, ‖∑ n ∈ range N, corr u h n‖ ≤ N * (ε ^ 2 / 32 * H + ε ^ 2 / 32 * H) := by
    calc _ ≤ ∑ h ∈ Ico 1 H, (N:ℝ) * (δ h + ε ^ 2 / 32) := by
          refine sum_le_sum fun h hh => ?_
          have := h1 h hh
          unfold avg at this
          rw [norm_div, Complex.norm_natCast, div_le_iff₀ hNr] at this
          linarith
      _ = N * (∑ h ∈ Ico 1 H, δ h + (Ico 1 H).card * (ε ^ 2 / 32)) := by rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ hNr.le
          have : ((Ico 1 H).card : ℝ) ≤ H := by rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le H 1
          have : ((Ico 1 H).card : ℝ) * (ε ^ 2 / 32) ≤ H * (ε ^ 2 / 32) := mul_le_mul_of_nonneg_right this (by positivity)
          linarith
  unfold avg
  rw [norm_div, Complex.norm_natCast, div_lt_iff₀ hNr]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  have hHε : 32 ≤ ε ^ 2 * H := by
    have : 32 / ε ^ 2 ≤ (H:ℝ) := by linarith
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have hN1 : 64 * (H:ℝ) ^ 2 ≤ ε ^ 2 * N := by
    have a1 : 0 ≤ 64 * (H:ℝ) / ε ^ 2 := by positivity
    have : 64 * (H:ℝ) ^ 2 / ε ^ 2 ≤ N := by linarith
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have hN2 : 64 * (H:ℝ) ≤ ε ^ 2 * N := by
    have a1 : 0 ≤ 64 * (H:ℝ) ^ 2 / ε ^ 2 := by positivity
    have : 64 * (H:ℝ) / ε ^ 2 ≤ N := by linarith
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have hH2' : (1:ℝ) ≤ H := by exact_mod_cast hH3
  set P := ‖∑ n ∈ range N, u n‖
  have hb : (H:ℝ) ^ 2 * P ^ 2 ≤ 2 * (N * (H * N + 2 * H * (N * (ε ^ 2 / 32 * H + ε ^ 2 / 32 * H)) + 2 * (H:ℝ) ^ 3)) + 8 * (H:ℝ) ^ 4 := by
    refine hv.trans ?_
    gcongr
  have t1 : 2 * ((N:ℝ) * (H * N)) ≤ (H:ℝ) ^ 2 * (ε ^ 2 * N ^ 2) / 16 := by
    have : 0 ≤ (H:ℝ) * (N:ℝ) ^ 2 := by positivity
    nlinarith
  have t2 : 2 * ((N:ℝ) * (2 * H * (N * (ε ^ 2 / 32 * H + ε ^ 2 / 32 * H)))) = (H:ℝ) ^ 2 * (ε ^ 2 * N ^ 2) / 4 := by ring
  have t3 : 2 * ((N:ℝ) * (2 * (H:ℝ) ^ 3)) ≤ (H:ℝ) ^ 2 * (ε ^ 2 * N ^ 2) / 16 := by
    have : 0 ≤ (H:ℝ) ^ 2 * (N:ℝ) := by positivity
    nlinarith
  have hN3 : (1:ℝ) ≤ N := by have : 0 ≤ 64 * (H:ℝ) ^ 2 / ε ^ 2 + 64 * H / ε ^ 2 := by positivity
                             linarith
  have t4 : 8 * (H:ℝ) ^ 4 ≤ (H:ℝ) ^ 2 * (ε ^ 2 * N ^ 2) / 8 := by
    have a1 : 64 * (H:ℝ) ^ 2 ≤ ε ^ 2 * N ^ 2 := by
      have : ε ^ 2 * (N:ℝ) ≤ ε ^ 2 * (N:ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      linarith
    have : 0 ≤ (H:ℝ) ^ 2 := by positivity
    nlinarith
  have hpos : 0 < (H:ℝ) ^ 2 * (ε ^ 2 * N ^ 2) := by positivity
  have hfin : (H:ℝ) ^ 2 * P ^ 2 < (H:ℝ) ^ 2 * (ε * N) ^ 2 := by rw [mul_pow]; nlinarith
  exact lt_of_mul_lt_mul_left hfin (by positivity)

/-! ### the logarithmic phase -/

lemma L_lim : Tendsto (fun n : ℕ => (n:ℝ) * Real.log (1 + 1 / n)) atTop (𝓝 1) := by
  have := Real.tendsto_mul_log_one_add_div_atTop 1
  exact this.comp tendsto_natCast_atTop_atTop

lemma Lz : Tendsto (fun n : ℕ => Real.log (1 + 1 / (n:ℝ))) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 1 + 1 / (n:ℝ)) atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
  rw [add_zero] at h
  have := (Real.continuousAt_log one_ne_zero).tendsto.comp h
  rw [Real.log_one] at this
  exact this

lemma exlim (γ : ℝ) : Tendsto (fun n : ℕ => (n:ℂ) * (ex (γ * Real.log (1 + 1 / n)) - 1)) atTop (𝓝 (γ * Complex.I)) := by
  have hd : HasDerivAt ex ((1:ℂ) * Complex.I) 0 := by
    have h1 : HasDerivAt (fun x : ℝ => (x:ℂ) * Complex.I) (1 * Complex.I) 0 := (Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const _ 
    have h2 := h1.cexp
    have e : Complex.exp (((0:ℝ):ℂ) * Complex.I) * (1 * Complex.I) = 1 * Complex.I := by simp
    rw [e] at h2
    exact h2
  rcases eq_or_ne γ 0 with h0 | h0
  · subst h0; simp [ex]
  have hsl := hd.tendsto_slope_zero
  have hy : Tendsto (fun n : ℕ => γ * Real.log (1 + 1 / (n:ℝ))) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have := Lz.const_mul γ; rwa [mul_zero] at this
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hnr : (0:ℝ) < n := by exact_mod_cast hn
      have : 0 < Real.log (1 + 1 / (n:ℝ)) := Real.log_pos (by have : 0 < 1 / (n:ℝ) := by positivity
                                                              linarith)
      exact mul_ne_zero h0 this.ne'
  have h1 := hsl.comp hy
  have h2 : Tendsto (fun n : ℕ => (((n:ℝ) * Real.log (1 + 1 / n) : ℝ) : ℂ) * γ) atTop (𝓝 (((1:ℝ):ℂ) * γ)) := ((Complex.continuous_ofReal.tendsto _).comp L_lim).mul_const _
  have h3 := h2.mul h1
  have e : ((1:ℝ):ℂ) * γ * (1 * Complex.I) = γ * Complex.I := by push_cast; ring
  rw [e] at h3
  refine h3.congr' ?_
  filter_upwards [hy.eventually self_mem_nhdsWithin] with n hn
  simp only [Function.comp, zero_add, Complex.real_smul]
  have hne : (γ * Real.log (1 + 1 / (n:ℝ)) : ℝ) ≠ 0 := hn
  have hneC : ((γ * Real.log (1 + 1 / (n:ℝ)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hne
  have ez : ex 0 = 1 := by unfold ex; simp
  rw [ez]
  generalize ex (γ * Real.log (1 + 1 / (n:ℝ))) - 1 = w
  have : (((n:ℝ) * Real.log (1 + 1 / n) : ℝ) : ℂ) * γ = (n:ℂ) * ((γ * Real.log (1 + 1 / (n:ℝ)) : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.ofReal_inv, mul_assoc, ← mul_assoc _ _ w, mul_inv_cancel₀ hneC, one_mul]

lemma log_avg (γ : ℝ) : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ‖avg (fun n => ex (γ * Real.log n)) N‖ ≤ 1 / ‖(1:ℂ) + γ * Complex.I‖ + ε := by
  intro ε hε
  have hne : (1:ℂ) + γ * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  set G : ℕ → ℂ := fun n => (n:ℂ) * ex (γ * Real.log n) / (1 + γ * Complex.I) with hG
  have hdiff : Tendsto (fun n : ℕ => ex (γ * Real.log n) - (G (n + 1) - G n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n:ℂ) * (ex (γ * Real.log (1 + 1 / n)) - 1) + ex (γ * Real.log (1 + 1 / n))) / (1 + γ * Complex.I)) atTop (𝓝 ((γ * Complex.I + 1) / (1 + γ * Complex.I))) := by
      refine ((exlim γ).add ?_).div_const _
      have h2 : Tendsto (fun n : ℕ => γ * Real.log (1 + 1 / (n:ℝ))) atTop (𝓝 0) := by have := Lz.const_mul γ; rwa [mul_zero] at this
      have h3 := (ex_cont.tendsto 0).comp h2
      have ez : ex 0 = 1 := by unfold ex; simp
      rw [ez] at h3; exact h3
    rw [add_comm (γ * Complex.I) 1, div_self hne] at h1
    have h4 : Tendsto (fun n : ℕ => (1:ℂ) - ((n:ℂ) * (ex (γ * Real.log (1 + 1 / n)) - 1) + ex (γ * Real.log (1 + 1 / n))) / (1 + γ * Complex.I)) atTop (𝓝 0) := by
      have := h1.const_sub 1; rwa [sub_self] at this
    rw [tendsto_zero_iff_norm_tendsto_zero] at h4 ⊢
    refine h4.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnr : (0:ℝ) < n := by exact_mod_cast hn
    have e1 : Real.log ((n + 1 : ℕ):ℝ) = Real.log n + Real.log (1 + 1 / n) := by
      rw [← Real.log_mul hnr.ne' (by positivity)]; congr 1; push_cast; field_simp
    have e2 : ex (γ * Real.log n) - (G (n + 1) - G n) = ex (γ * Real.log n) * (1 - ((n:ℂ) * (ex (γ * Real.log (1 + 1 / n)) - 1) + ex (γ * Real.log (1 + 1 / n))) / (1 + γ * Complex.I)) := by
      rw [hG]; simp only
      rw [e1, mul_add, ex_add]; push_cast; field_simp; ring
    rw [e2, norm_mul, ex_norm, one_mul]
  have hces := hdiff.cesaro_smul
  rw [tendsto_zero_iff_norm_tendsto_zero] at hces
  filter_upwards [hces.eventually (gt_mem_nhds hε), eventually_gt_atTop 0] with N hN hN0
  have hNr : (0:ℝ) < N := by exact_mod_cast hN0
  have hNc : (N:ℂ) ≠ 0 := by exact_mod_cast hNr.ne'
  have e : avg (fun n => ex (γ * Real.log n)) N = ((N:ℝ)⁻¹ • ∑ i ∈ range N, (ex (γ * Real.log i) - (G (i + 1) - G i))) + G N / N := by
    rw [sum_sub_distrib, Finset.sum_range_sub]
    unfold avg
    have : G 0 = 0 := by rw [hG]; simp
    rw [this, Complex.real_smul]; push_cast; field_simp; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have : ‖G N / N‖ = 1 / ‖(1:ℂ) + γ * Complex.I‖ := by
    rw [hG]; simp only
    rw [norm_div, norm_div, norm_mul, ex_norm, Complex.norm_natCast, mul_one]; field_simp
  rw [this]; linarith

/-! ### second differences of x^2 log x -/

noncomputable def Q (n : ℕ) : ℝ := (n:ℝ) ^ 2 * Real.log n
noncomputable def RR (a n : ℕ) : ℝ := ((n:ℝ) + a) ^ 2 * Real.log (1 + a / n) - a * n

lemma Q_eq (a n : ℕ) (hn : 0 < n) : Q (n + a) = ((n:ℝ) + a) ^ 2 * Real.log n + RR a n + a * n := by
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  unfold Q RR
  have e : Real.log ((n + a : ℕ):ℝ) = Real.log n + Real.log (1 + a / n) := by
    rw [← Real.log_mul hnr.ne' (by positivity)]; congr 1; push_cast; field_simp
  rw [e]; push_cast; ring

lemma RR_lim (a : ℕ) : Tendsto (RR a) atTop (𝓝 (3 * (a:ℝ) ^ 2 / 2)) := by
  have h1 : Tendsto (fun n : ℕ => (a:ℝ) ^ 4 / 2 * (1 / (n:ℝ)) + 2 * (a:ℝ) ^ 3 * (1 + a) ^ 2 * (1 / (n:ℝ))) atTop (𝓝 ((a:ℝ) ^ 4 / 2 * 0 + 2 * (a:ℝ) ^ 3 * (1 + a) ^ 2 * 0)) :=
    (tendsto_one_div_atTop_nhds_zero_nat.const_mul _).add (tendsto_one_div_atTop_nhds_zero_nat.const_mul _)
  rw [mul_zero, mul_zero, add_zero] at h1
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_ge_atTop (2 * a + 1)] with n hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hnr : (0:ℝ) < n := by linarith
  set x : ℝ := a / n with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1/2 := by
    rw [hx, div_le_iff₀ hnr]
    have : (2:ℝ) * a + 1 ≤ n := by exact_mod_cast hn
    linarith
  have hlog := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg, abs_of_nonneg hx0]; linarith) 2
  rw [sum_range_succ, sum_range_one, abs_neg, abs_of_nonneg hx0, sub_neg_eq_add] at hlog
  have hd : |Real.log (1 + x) - (x - x ^ 2 / 2)| ≤ 2 * x ^ 3 := by
    have e : Real.log (1 + x) - (x - x ^ 2 / 2) = (-x) ^ (0 + 1) / (((0:ℕ):ℝ) + 1) + (-x) ^ (1 + 1) / (((1:ℕ):ℝ) + 1) + Real.log (1 + x) := by push_cast; ring
    rw [e]
    refine hlog.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ x ^ 3 := by positivity
    norm_num
    nlinarith
  have e : RR a n - 3 * (a:ℝ) ^ 2 / 2 = -((a:ℝ) ^ 4 / 2 * (1 / (n:ℝ) ^ 2)) + ((n:ℝ) + a) ^ 2 * (Real.log (1 + x) - (x - x ^ 2 / 2)) := by
    unfold RR
    rw [← hx]
    have : ((n:ℝ) + a) ^ 2 * (x - x ^ 2 / 2) = a * n + 3 * (a:ℝ) ^ 2 / 2 - (a:ℝ) ^ 4 / 2 * (1 / (n:ℝ) ^ 2) := by
      rw [hx]; field_simp; ring
    linear_combination this
  rw [e, Real.norm_eq_abs]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_neg, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    apply one_div_le_one_div_of_le hnr; nlinarith
  · rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ((n:ℝ) + a) ^ 2)]
    have h2 : ((n:ℝ) + a) ^ 2 ≤ (n * (1 + a)) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have : (0:ℝ) ≤ a := by positivity
      nlinarith
    calc _ ≤ (n * (1 + (a:ℝ))) ^ 2 * (2 * x ^ 3) := mul_le_mul h2 hd (abs_nonneg _) (by positivity)
      _ = _ := by rw [hx]; field_simp

lemma second_diff (r s : ℕ) : Tendsto (fun n : ℕ => (Q (n + s + r) - Q (n + s) - (Q (n + r) - Q n)) - 2 * r * s * Real.log n) atTop (𝓝 (3 * r * s)) := by
  have h := ((RR_lim (s + r)).sub (RR_lim s)).sub (RR_lim r)
  have e : 3 * ((s + r : ℕ):ℝ) ^ 2 / 2 - 3 * (s:ℝ) ^ 2 / 2 - 3 * (r:ℝ) ^ 2 / 2 = 3 * r * s := by push_cast; ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have e0 : Q n = (n:ℝ) ^ 2 * Real.log n := rfl
  rw [show n + s + r = n + (s + r) by ring, Q_eq (s + r) n hn, Q_eq s n hn, Q_eq r n hn, e0]
  push_cast; ring

theorem weyl_sum (A : ℝ) (hA : A ≠ 0) : Tendsto (avg (fun n => ex (A * Q n))) atTop (𝓝 0) := by
  have hA0 : 0 < |A| := abs_pos.2 hA
  set u : ℕ → ℂ := fun n => ex (A * Q n) with hu
  have hu1 : ∀ n, ‖u n‖ ≤ 1 := fun n => (ex_norm _).le
  have hc : ∀ r n, corr u r n = ex (A * (Q (n + r) - Q n)) := fun r n => by
    unfold corr; rw [hu]; simp only; rw [ex_conj, ← ex_add]; congr 1; ring
  have step : ∀ r, 1 ≤ r → Tendsto (avg (corr u r)) atTop (𝓝 0) := by
    intro r hr
    have hr0 : (0:ℝ) < r := by exact_mod_cast hr
    refine vdc_lim _ (corr_norm u hu1 r) (fun s => 1 / (2 * |A| * r) * (1 / (s:ℝ))) ?_ ?_
    · intro s hs ε hε
      have hs0 : (0:ℝ) < s := by exact_mod_cast hs
      set γ : ℝ := A * (2 * r * s) with hγ
      have hcc : ∀ n, corr (corr u r) s n = ex (A * ((Q (n + s + r) - Q (n + s) - (Q (n + r) - Q n)))) := fun n => by
        have h0 : corr (corr u r) s n = corr u r (n + s) * (starRingEnd ℂ) (corr u r n) := rfl
        rw [h0, hc, hc, ex_conj, ← ex_add]; congr 1; ring
      have hd : Tendsto (fun n => corr (corr u r) s n - ex (A * (3 * r * s)) * ex (γ * Real.log n)) atTop (𝓝 0) := by
        have h1 := (second_diff r s).const_mul A
        have h2 := (ex_cont.tendsto _).comp h1
        have h3 : Tendsto (fun n : ℕ => ex (A * ((Q (n + s + r) - Q (n + s) - (Q (n + r) - Q n)) - 2 * r * s * Real.log n)) - ex (A * (3 * r * s))) atTop (𝓝 0) := by
          have := h2.sub_const (ex (A * (3 * r * s))); rwa [sub_self] at this
        rw [tendsto_zero_iff_norm_tendsto_zero] at h3 ⊢
        refine h3.congr fun n => ?_
        rw [hcc]
        have : ex (A * (Q (n + s + r) - Q (n + s) - (Q (n + r) - Q n))) - ex (A * (3 * r * s)) * ex (γ * Real.log n) = (ex (A * ((Q (n + s + r) - Q (n + s) - (Q (n + r) - Q n)) - 2 * r * s * Real.log n)) - ex (A * (3 * r * s))) * ex (γ * Real.log n) := by
          have e5 : A * (Q (n + s + r) - Q (n + s) - (Q (n + r) - Q n)) = A * ((Q (n + s + r) - Q (n + s) - (Q (n + r) - Q n)) - 2 * r * s * Real.log n) + γ * Real.log n := by rw [hγ]; ring
          rw [e5, ex_add, sub_mul]
        rw [this, norm_mul, ex_norm, mul_one]
      have hces := hd.cesaro_smul
      rw [tendsto_zero_iff_norm_tendsto_zero] at hces
      filter_upwards [hces.eventually (gt_mem_nhds (show (0:ℝ) < ε/2 by positivity)), log_avg γ (ε/2) (by positivity), eventually_gt_atTop 0] with N h1 h2 h3
      have hNc : (N:ℂ) ≠ 0 := by exact_mod_cast h3.ne'
      have e : avg (corr (corr u r) s) N = ((N:ℝ)⁻¹ • ∑ n ∈ range N, (corr (corr u r) s n - ex (A * (3 * r * s)) * ex (γ * Real.log n))) + ex (A * (3 * r * s)) * avg (fun n => ex (γ * Real.log n)) N := by
        unfold avg
        rw [sum_sub_distrib, ← mul_sum, Complex.real_smul]; push_cast; field_simp; ring
      have hn : 1 / ‖(1:ℂ) + γ * Complex.I‖ ≤ 1 / (2 * |A| * r) * (1 / (s:ℝ)) := by
        have h4 : |γ| ≤ ‖(1:ℂ) + γ * Complex.I‖ := by
          have := Complex.abs_im_le_norm ((1:ℂ) + γ * Complex.I)
          simpa using this
        have h5 : |γ| = 2 * |A| * r * s := by rw [hγ, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * r * s)]; ring
        rw [one_div_mul_one_div, ← h5]
        exact one_div_le_one_div_of_le (by rw [h5]; positivity) h4
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, ex_norm, one_mul]
      linarith
    · have h1 : Tendsto (fun s : ℕ => 1 / (2 * |A| * r) * (1 / (s:ℝ))) atTop (𝓝 0) := by
        have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / (2 * |A| * r)); rwa [mul_zero] at this
      refine h1.cesaro.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with H hH
      rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hH]
      simp [div_eq_inv_mul]
  refine vdc_lim u hu1 (fun _ => 0) (fun h hh ε hε => ?_) (by simp)
  have := (step h hh).norm
  rw [norm_zero] at this
  filter_upwards [this.eventually (gt_mem_nhds hε)] with N hN
  linarith

/-! ### Weyl's criterion -/

section weyl
variable (x : ℕ → ℝ) (hx : ∀ k : ℤ, k ≠ 0 → Tendsto (avg (fun n => ex (2 * Real.pi * k * x n))) atTop (𝓝 0))

def Good (f : C(AddCircle (1:ℝ), ℂ)) : Prop :=
  Tendsto (avg (fun n => f (x n : AddCircle (1:ℝ)))) atTop (𝓝 (∫ y in (0:ℝ)..1, f (y : AddCircle (1:ℝ))))

include hx in
lemma good_fourier (k : ℤ) : Good x (fourier k) := by
  unfold Good
  have e : ∀ y : ℝ, (fourier k : C(AddCircle (1:ℝ), ℂ)) (y : AddCircle (1:ℝ)) = ex (2 * Real.pi * k * y) := by
    intro y
    rw [fourier_coe_apply]; unfold ex; congr 1; push_cast; ring
  simp_rw [e]
  by_cases hk : k = 0
  · subst hk
    have e0 : ∀ y : ℝ, ex (2 * Real.pi * ((0:ℤ):ℝ) * y) = 1 := by intro y; unfold ex; simp
    simp_rw [e0]
    simp only [intervalIntegral.integral_const, sub_zero, one_smul]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    unfold avg
    have : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    simp [this]
  · have hint : ∫ y in (0:ℝ)..1, ex (2 * Real.pi * k * y) = 0 := by
      have hc : (2 * Real.pi * k * Complex.I : ℂ) ≠ 0 := by
        have : (k:ℂ) ≠ 0 := by exact_mod_cast hk
        have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        simp [this, hpi]
      have e2 : ∀ y : ℝ, ex (2 * Real.pi * k * y) = Complex.exp ((2 * Real.pi * k * Complex.I) * y) := by
        intro y; unfold ex; congr 1; push_cast; ring
      simp_rw [e2]
      rw [integral_exp_mul_complex hc]
      have e3 : Complex.exp (2 * Real.pi * k * Complex.I * ((1:ℝ):ℂ)) = 1 := by
        rw [Complex.exp_eq_one_iff]; exact ⟨k, by push_cast; ring⟩
      rw [e3]; simp
    rw [hint]
    exact hx k hk

lemma avg_le (u : ℕ → ℂ) (c : ℝ) (hu : ∀ n, ‖u n‖ ≤ c) (N : ℕ) : ‖avg u N‖ ≤ c := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (hu 0)
  unfold avg
  rw [norm_div, Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simpa using hc
  rw [div_le_iff₀ (by exact_mod_cast h)]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ n ∈ range N, c := sum_le_sum fun n _ => hu n
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

lemma avg_add (u v : ℕ → ℂ) (N : ℕ) : avg (fun n => u n + v n) N = avg u N + avg v N := by
  unfold avg; rw [sum_add_distrib, add_div]

lemma cont_ii (f : C(AddCircle (1:ℝ), ℂ)) : IntervalIntegrable (fun y : ℝ => f (y : AddCircle (1:ℝ))) MeasureTheory.volume 0 1 :=
  (f.continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable _ _

include hx in
lemma good_all (f : C(AddCircle (1:ℝ), ℂ)) : Good x f := by
  have hspan : ∀ g ∈ Submodule.span ℂ (Set.range (fourier : ℤ → C(AddCircle (1:ℝ), ℂ))), Good x g := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg => obtain ⟨k, rfl⟩ := hg; exact good_fourier x hx k
    | zero => unfold Good avg; simp
    | add g h _ _ hg hh =>
      unfold Good at *
      have := hg.add hh
      rw [← intervalIntegral.integral_add (cont_ii g) (cont_ii h)] at this
      refine this.congr fun N => ?_
      rw [← avg_add]; rfl
    | smul c g _ hg =>
      unfold Good at *
      have := hg.const_mul c
      rw [← intervalIntegral.integral_const_mul] at this
      refine this.congr fun N => ?_
      unfold avg
      rw [mul_div_assoc', mul_sum]; rfl
  have hf : f ∈ (Submodule.span ℂ (Set.range (fourier : ℤ → C(AddCircle (1:ℝ), ℂ)))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]; trivial
  unfold Good
  rw [Metric.tendsto_atTop']
  intro ε hε
  have hf' : f ∈ closure ((Submodule.span ℂ (Set.range (fourier : ℤ → C(AddCircle (1:ℝ), ℂ)))) : Set C(AddCircle (1:ℝ), ℂ)) := hf
  obtain ⟨g, hg, hgf⟩ := Metric.mem_closure_iff.1 hf' (ε/3) (by positivity)
  have hgood := hspan g hg
  unfold Good at hgood
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop'.1 hgood (ε/3) (by positivity)
  have hpt : ∀ y, ‖f y - g y‖ ≤ ε/3 := fun y => by
    rw [← dist_eq_norm]; exact (ContinuousMap.dist_apply_le_dist y).trans hgf.le
  refine ⟨N0, fun N hN => ?_⟩
  have h1 := hN0 N hN
  rw [dist_eq_norm] at h1 ⊢
  have h2 : ‖avg (fun n => f (x n : AddCircle (1:ℝ))) N - avg (fun n => g (x n : AddCircle (1:ℝ))) N‖ ≤ ε/3 := by
    have e : avg (fun n => f (x n : AddCircle (1:ℝ))) N - avg (fun n => g (x n : AddCircle (1:ℝ))) N = avg (fun n => f (x n : AddCircle (1:ℝ)) - g (x n : AddCircle (1:ℝ))) N := by
      unfold avg; rw [sum_sub_distrib, sub_div]
    rw [e]; exact avg_le _ _ (fun n => hpt _) N
  have h3 : ‖(∫ y in (0:ℝ)..1, g (y : AddCircle (1:ℝ))) - ∫ y in (0:ℝ)..1, f (y : AddCircle (1:ℝ))‖ ≤ ε/3 := by
    rw [← intervalIntegral.integral_sub (cont_ii g) (cont_ii f)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := ε/3) (f := fun y : ℝ => g (y : AddCircle (1:ℝ)) - f (y : AddCircle (1:ℝ))) (fun y _ => by rw [norm_sub_rev]; exact hpt _)
    simpa using this
  have e : avg (fun n => f (x n : AddCircle (1:ℝ))) N - ∫ y in (0:ℝ)..1, f (y : AddCircle (1:ℝ)) = (avg (fun n => f (x n : AddCircle (1:ℝ))) N - avg (fun n => g (x n : AddCircle (1:ℝ))) N) + (avg (fun n => g (x n : AddCircle (1:ℝ))) N - ∫ y in (0:ℝ)..1, g (y : AddCircle (1:ℝ))) + ((∫ y in (0:ℝ)..1, g (y : AddCircle (1:ℝ))) - ∫ y in (0:ℝ)..1, f (y : AddCircle (1:ℝ))) := by ring
  rw [e]
  have a1 := norm_add_le ((avg (fun n => f (x n : AddCircle (1:ℝ))) N - avg (fun n => g (x n : AddCircle (1:ℝ))) N) + (avg (fun n => g (x n : AddCircle (1:ℝ))) N - ∫ y in (0:ℝ)..1, g (y : AddCircle (1:ℝ)))) ((∫ y in (0:ℝ)..1, g (y : AddCircle (1:ℝ))) - ∫ y in (0:ℝ)..1, f (y : AddCircle (1:ℝ)))
  have a2 := norm_add_le (avg (fun n => f (x n : AddCircle (1:ℝ))) N - avg (fun n => g (x n : AddCircle (1:ℝ))) N) (avg (fun n => g (x n : AddCircle (1:ℝ))) N - ∫ y in (0:ℝ)..1, g (y : AddCircle (1:ℝ)))
  linarith

include hx in
lemma good_real (g : ℝ → ℝ) (hg : Continuous g) (h01 : g 0 = g 1) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, g (Int.fract (x n))) / N) atTop (𝓝 (∫ y in (0:ℝ)..1, g y)) := by
  have : Fact ((0:ℝ) < 1) := ⟨one_pos⟩
  set G : AddCircle (1:ℝ) → ℂ := AddCircle.liftIco 1 0 (fun y => ((g y : ℝ) : ℂ)) with hG
  have hGc : Continuous G := by
    refine AddCircle.liftIco_continuous (by rw [zero_add, h01]) ?_
    exact (Complex.continuous_ofReal.comp hg).continuousOn
  have hval : ∀ y : ℝ, G (y : AddCircle (1:ℝ)) = ((g (Int.fract y) : ℝ) : ℂ) := by
    intro y
    have h1 : (y : AddCircle (1:ℝ)) = ((Int.fract y : ℝ) : AddCircle (1:ℝ)) := by
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      exact ⟨⌊y⌋, by rw [zsmul_eq_mul, mul_one, Int.self_sub_fract]⟩
    rw [h1, hG, AddCircle.liftIco_coe_apply]
    rw [zero_add]; exact ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩
  have h := good_all x hx ⟨G, hGc⟩
  unfold Good at h
  simp only [ContinuousMap.coe_mk, hval] at h
  have hint : ∫ y in (0:ℝ)..1, ((g (Int.fract y) : ℝ) : ℂ) = ((∫ y in (0:ℝ)..1, g y : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
    beta_reduce
    rw [Int.fract_eq_self.2 ⟨hy.1.le, hy.2⟩]
  rw [hint] at h
  have h2 := (Complex.continuous_re.tendsto _).comp h
  rw [Complex.ofReal_re] at h2
  refine h2.congr fun N => ?_
  simp only [Function.comp]
  unfold avg
  rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]

lemma int_bd (g : ℝ → ℝ) (hg : Continuous g) (h1 : ∀ y, 0 ≤ y → y ≤ 1 → g y ≤ 1) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (h0 : ∀ y ∈ Set.Icc a b, g y = 0) :
    ∫ y in (0:ℝ)..1, g y ≤ 1 - (b - a) := by
  have hi : ∀ c d : ℝ, IntervalIntegrable g MeasureTheory.volume c d := fun c d => hg.intervalIntegrable c d
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a 1), ← intervalIntegral.integral_add_adjacent_intervals (hi a b) (hi b 1)]
  have i2 : ∫ y in a..b, g y = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun y hy => h0 y (by rwa [Set.uIcc_of_le hab] at hy))]
    simp
  have i1 : ∫ y in (0:ℝ)..a, g y ≤ ∫ y in (0:ℝ)..a, (1:ℝ) := intervalIntegral.integral_mono_on ha (hi 0 a) (by simp) fun y hy => h1 y hy.1 (by linarith [hy.2])
  have i3 : ∫ y in b..1, g y ≤ ∫ y in b..1, (1:ℝ) := intervalIntegral.integral_mono_on hb (hi b 1) (by simp) fun y hy => h1 y (by linarith [hy.1]) hy.2
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at i1 i3
  rw [i2]; linarith

include hx in
lemma upper_freq (P : ℝ → Prop) [DecidablePred P] (g : ℝ → ℝ) (hg : Continuous g) (h01 : g 0 = g 1) (hP : ∀ y, 0 ≤ y → y < 1 → P y → 1 ≤ g y) (hpos : ∀ y, 0 ≤ g y) (c ε : ℝ) (hε : 0 < ε)
    (hc : ∫ y in (0:ℝ)..1, g y ≤ c) : ∀ᶠ N : ℕ in atTop, (((range N).filter (fun n => P (Int.fract (x n)))).card : ℝ) / N ≤ c + ε := by
  have h := (good_real x hx g hg h01).eventually (gt_mem_nhds (show (∫ y in (0:ℝ)..1, g y) < c + ε by linarith))
  filter_upwards [h] with N hN
  refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) hN.le
  rw [card_filter, Nat.cast_sum]
  refine sum_le_sum fun n _ => ?_
  split_ifs with hp
  · push_cast; exact hP _ (Int.fract_nonneg _) (Int.fract_lt_one _) hp
  · push_cast; exact hpos _

include hx in
theorem freq (L : ℝ) (h0 : 0 ≤ L) (h1 : L < 1) : Tendsto (fun N : ℕ => (((range N).filter (fun n => Int.fract (x n) ≤ L)).card : ℝ) / N) atTop (𝓝 L) := by
  classical
  rw [Metric.tendsto_atTop']
  intro η hη
  set ε : ℝ := min ((1 - L) / 2) (η / 8) with hε
  have hε0 : 0 < ε := by rw [hε]; exact lt_min (by linarith) (by linarith)
  have hε1 : ε ≤ (1 - L) / 2 := min_le_left _ _
  have hε2 : ε ≤ η / 8 := min_le_right _ _
  have up : ∀ᶠ N : ℕ in atTop, (((range N).filter (fun n => Int.fract (x n) ≤ L)).card : ℝ) / N ≤ (L + 2 * ε) + ε := by
    refine upper_freq x hx (fun y => y ≤ L) (fun y => max 0 (max (min 1 (1 - (y - L) / ε)) (1 - (1 - y) / ε))) (by fun_prop) ?_ ?_ (fun y => le_max_left _ _) _ _ hε0 ?_
    · have a1 : (1:ℝ) ≤ 1 - (0 - L) / ε := by have : 0 ≤ L / ε := by positivity
                                              have e : (0 - L) / ε = -(L / ε) := by ring
                                              rw [e]; linarith
      have a2 : 1 - ((1:ℝ) - 0) / ε ≤ 1 := by have : 0 ≤ ((1:ℝ) - 0) / ε := by positivity
                                              linarith
      rw [min_eq_left a1, max_eq_left a2, sub_self, zero_div, sub_zero, max_eq_right zero_le_one]
      rw [max_eq_right (min_le_left _ _), max_eq_right zero_le_one]
    · intro y _ _ hy
      refine le_max_of_le_right (le_max_of_le_left (le_min le_rfl ?_))
      have : (y - L) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε0.le
      linarith
    · have := int_bd (fun y => max 0 (max (min 1 (1 - (y - L) / ε)) (1 - (1 - y) / ε))) (by fun_prop) ?_ (L + ε) (1 - ε) (by linarith) (by linarith) (by linarith) ?_
      · linarith
      · intro y hy0 hy1
        have : 0 ≤ (1 - y) / ε := div_nonneg (by linarith) hε0.le
        exact max_le zero_le_one (max_le (min_le_left _ _) (by linarith))
      · intro y hy
        have b1 : 1 - (y - L) / ε ≤ 0 := by rw [sub_nonpos, le_div_iff₀ hε0]; linarith [hy.1]
        have b2 : 1 - (1 - y) / ε ≤ 0 := by rw [sub_nonpos, le_div_iff₀ hε0]; linarith [hy.2]
        exact max_eq_left (max_le ((min_le_right _ _).trans b1) b2)
  have lo : ∀ᶠ N : ℕ in atTop, (((range N).filter (fun n => L < Int.fract (x n))).card : ℝ) / N ≤ (1 - L + 2 * ε) + ε := by
    refine upper_freq x hx (fun y => L < y) (fun y => max 0 (max (min 1 (1 - (L - y) / ε)) (1 - y / ε))) (by fun_prop) ?_ ?_ (fun y => le_max_left _ _) _ _ hε0 ?_
    · have a1 : (1:ℝ) ≤ 1 - (L - 1) / ε := by have : 0 ≤ (1 - L) / ε := div_nonneg (by linarith) hε0.le
                                              have e : (L - 1) / ε = -((1 - L) / ε) := by ring
                                              rw [e]; linarith
      have a2 : 1 - (1:ℝ) / ε ≤ 1 := by have : 0 ≤ (1:ℝ) / ε := by positivity
                                        linarith
      rw [min_eq_left a1, max_eq_left a2]
      simp only [zero_div, sub_zero]
      rw [max_eq_right zero_le_one]
      rw [max_eq_right (min_le_left _ _), max_eq_right zero_le_one]
    · intro y _ _ hy
      refine le_max_of_le_right (le_max_of_le_left (le_min le_rfl ?_))
      have : (L - y) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε0.le
      linarith
    · have hle1 : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → max 0 (max (min 1 (1 - (L - y) / ε)) (1 - y / ε)) ≤ 1 := by
        intro y hy0 hy1
        have : 0 ≤ y / ε := div_nonneg hy0 hε0.le
        exact max_le zero_le_one (max_le (min_le_left _ _) (by linarith))
      by_cases hL : 2 * ε ≤ L
      · have := int_bd (fun y => max 0 (max (min 1 (1 - (L - y) / ε)) (1 - y / ε))) (by fun_prop) hle1 ε (L - ε) hε0.le (by linarith) (by linarith) ?_
        · linarith
        · intro y hy
          have b1 : 1 - (L - y) / ε ≤ 0 := by rw [sub_nonpos, le_div_iff₀ hε0]; linarith [hy.2]
          have b2 : 1 - y / ε ≤ 0 := by rw [sub_nonpos, le_div_iff₀ hε0]; linarith [hy.1]
          exact max_eq_left (max_le ((min_le_right _ _).trans b1) b2)
      · have hi : IntervalIntegrable (fun y => max 0 (max (min 1 (1 - (L - y) / ε)) (1 - y / ε))) MeasureTheory.volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable _ _
        have := intervalIntegral.integral_mono_on zero_le_one hi (by simp : IntervalIntegrable (fun _ => (1:ℝ)) MeasureTheory.volume 0 1) fun y hy => hle1 y hy.1 hy.2
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
        linarith
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (up.and lo)
  refine ⟨N0 + 1, fun N hN => ?_⟩
  obtain ⟨u1, l1⟩ := hN0 N (by omega)
  have hNr : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hc : (((range N).filter (fun n => Int.fract (x n) ≤ L)).card : ℝ) + ((range N).filter (fun n => L < Int.fract (x n))).card = N := by
    have := card_filter_add_card_filter_not (s := range N) (fun n => Int.fract (x n) ≤ L)
    simp only [not_le, card_range] at this
    exact_mod_cast this
  have hc2 : (((range N).filter (fun n => Int.fract (x n) ≤ L)).card : ℝ) / N + (((range N).filter (fun n => L < Int.fract (x n))).card : ℝ) / N = 1 := by
    rw [← add_div, hc, div_self hNr.ne']
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end weyl

end Benf

open Benf in
theorem OMA.solution : type_of% @OMA.S_oeis_a364789.main := by
  intro t ht
  have hl10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have ht0 : 0 < t := by linarith [ht.1]
  have hL0 : 0 ≤ Real.logb 10 t := Real.logb_nonneg (by norm_num) ht.1
  have hL1 : Real.logb 10 t < 1 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) ht0, Real.rpow_one]; exact ht.2
  have hx : ∀ k : ℤ, k ≠ 0 → Filter.Tendsto (avg (fun n => ex (2 * Real.pi * k * (Q n / Real.log 10)))) Filter.atTop (nhds 0) := by
    intro k hk
    have hA : 2 * Real.pi * k / Real.log 10 ≠ 0 := by
      have : (k:ℝ) ≠ 0 := by exact_mod_cast hk
      have := Real.pi_ne_zero
      positivity
    refine (weyl_sum _ hA).congr fun N => ?_
    unfold avg
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 1; ring
  refine (freq (fun n => Q n / Real.log 10) hx _ hL0 hL1).congr fun N => ?_
  congr 2
  congr 1
  ext n
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro _
  have hterm : 0 < OMA.S_oeis_a364789.term n := by
    unfold OMA.S_oeis_a364789.term
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; norm_num
    · positivity
  have hlog : Real.log (OMA.S_oeis_a364789.term n) = Q n := by
    unfold OMA.S_oeis_a364789.term Q
    push_cast
    rw [Real.log_pow, Real.log_pow]; ring
  generalize OMA.S_oeis_a364789.term n = m at hterm hlog
  have hmr : (0:ℝ) < m := by exact_mod_cast hterm
  have hlb : Q n / Real.log 10 = Real.logb 10 m := by rw [← hlog]; rfl
  have hfl : ⌊Real.logb 10 (m:ℝ)⌋ = (Nat.log 10 m : ℤ) := by
    have := Real.floor_logb_natCast (b := 10) (r := (m:ℝ)) hmr.le
    have h2 := Int.log_natCast (R := ℝ) 10 m
    push_cast at this
    rw [this, h2]
  unfold OMA.S_oeis_a364789.significand
  rw [Nat.length_digits 10 m (by norm_num) hterm.ne', Nat.add_sub_cancel]
  beta_reduce
  rw [hlb, Int.fract, hfl]
  have e : Real.logb 10 m - ((Nat.log 10 m : ℤ) : ℝ) = Real.logb 10 ((m:ℝ) / 10 ^ Nat.log 10 m) := by
    rw [Real.logb_div hmr.ne' (by positivity), Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; push_cast; ring
  rw [e, Real.logb_le_logb (by norm_num) (by positivity) ht0]
