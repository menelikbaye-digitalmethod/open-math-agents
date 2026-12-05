import OMAStatements.S_mo_501598
import Mathlib
open Finset Filter Topology

namespace ChNorm

noncomputable def ex (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * x * Complex.I)

lemma ex_norm (x : ℝ) : ‖ex x‖ = 1 := by
  unfold ex
  have := Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)
  push_cast at this; exact this
lemma ex_add (x y : ℝ) : ex (x + y) = ex x * ex y := by unfold ex; rw [← Complex.exp_add]; congr 1; push_cast; ring
lemma ex_conj (x : ℝ) : (starRingEnd ℂ) (ex x) = ex (-x) := by
  unfold ex
  have e : (2 * Real.pi * x * Complex.I : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [← Complex.exp_conj, e, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1; push_cast; ring
lemma ex_zero : ex 0 = 1 := by unfold ex; simp

/-! ### van der Corput with stretched shifts -/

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

lemma pair_sum (u : ℕ → ℂ) (hu : ∀ n, ‖u n‖ ≤ 1) (N H s a b : ℕ) (ha : a < H) (hb : b < H) :
    ‖∑ n ∈ range N, u (n + a * s) * (starRingEnd ℂ) (u (n + b * s))‖ ≤ ‖∑ n ∈ range N, corr u ((max a b - min a b) * s) n‖ + 2 * H * s := by
  have key : ∀ a b : ℕ, b ≤ a → a < H → ‖∑ n ∈ range N, u (n + a * s) * (starRingEnd ℂ) (u (n + b * s))‖ ≤ ‖∑ n ∈ range N, corr u ((a - b) * s) n‖ + 2 * H * s := by
    intro a b hba ha
    have e : ∑ n ∈ range N, u (n + a * s) * (starRingEnd ℂ) (u (n + b * s)) = ∑ n ∈ range N, corr u ((a - b) * s) (n + b * s) := by
      refine sum_congr rfl fun n _ => ?_
      unfold corr
      have : n + b * s + (a - b) * s = n + a * s := by rw [add_assoc, ← add_mul]; congr 2; omega
      rw [this]
    have h1 := shift_sum (corr u ((a - b) * s)) (corr_norm u hu _) N (b * s)
    rw [e]
    have h2 := norm_add_le (∑ n ∈ range N, corr u ((a - b) * s) (n + b * s) - ∑ n ∈ range N, corr u ((a - b) * s) n) (∑ n ∈ range N, corr u ((a - b) * s) n)
    rw [sub_add_cancel] at h2
    have h3 : (b:ℝ) ≤ H := by exact_mod_cast (by omega : b ≤ H)
    have h4 : (b:ℝ) * s ≤ H * s := mul_le_mul_of_nonneg_right h3 (by positivity)
    push_cast at h1
    linarith
  rcases le_total b a with h | h
  · rw [max_eq_left h, min_eq_right h]; exact key a b h ha
  · rw [max_eq_right h, min_eq_left h]
    have := key b a h hb
    have e : ∑ n ∈ range N, u (n + a * s) * (starRingEnd ℂ) (u (n + b * s)) = (starRingEnd ℂ) (∑ n ∈ range N, u (n + b * s) * (starRingEnd ℂ) (u (n + a * s))) := by
      rw [map_sum]; refine sum_congr rfl fun n _ => ?_
      rw [map_mul, Complex.conj_conj, mul_comm]
    rw [e, RCLike.norm_conj]; exact this

lemma vdc (u : ℕ → ℂ) (hu : ∀ n, ‖u n‖ ≤ 1) (N H s : ℕ) (hH : 1 ≤ H) :
    (H:ℝ) ^ 2 * (‖∑ n ∈ range N, u n‖) ^ 2 ≤ 2 * (N * (H * N + 2 * H * ∑ h ∈ Ico 1 H, ‖∑ n ∈ range N, corr u (h * s) n‖ + 2 * (H:ℝ) ^ 3 * s)) + 8 * (H:ℝ) ^ 4 * s ^ 2 := by
  set S := ∑ n ∈ range N, u n with hS
  set D := ∑ n ∈ range N, ∑ h ∈ range H, u (n + h * s) with hD
  have h1 : ‖(H:ℂ) * S - D‖ ≤ 2 * (H:ℝ) ^ 2 * s := by
    have e : (H:ℂ) * S - D = ∑ h ∈ range H, (S - ∑ n ∈ range N, u (n + h * s)) := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, hD, sum_comm]
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ h ∈ range H, (2 * (H:ℝ) * s) := by
          refine sum_le_sum fun h hh => ?_
          rw [norm_sub_rev]
          refine (shift_sum u hu N (h * s)).trans ?_
          have : (h:ℝ) ≤ H := by exact_mod_cast (mem_range.1 hh).le
          push_cast
          have := mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (α := ℝ) s)
          linarith
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  have h2 : ‖D‖ ^ 2 ≤ N * ∑ n ∈ range N, ‖∑ h ∈ range H, u (n + h * s)‖ ^ 2 := by
    have := sum_mul_sq_le_sq_mul_sq (range N) (fun _ => (1:ℝ)) (fun n => ‖∑ h ∈ range H, u (n + h * s)‖)
    simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at this
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) this
  have h3 : ∑ n ∈ range N, ‖∑ h ∈ range H, u (n + h * s)‖ ^ 2 ≤ H * N + 2 * H * ∑ h ∈ Ico 1 H, ‖∑ n ∈ range N, corr u (h * s) n‖ + 2 * (H:ℝ) ^ 3 * s := by
    have e : ((∑ n ∈ range N, ‖∑ h ∈ range H, u (n + h * s)‖ ^ 2 : ℝ) : ℂ) = ∑ a ∈ range H, ∑ b ∈ range H, ∑ n ∈ range N, u (n + a * s) * (starRingEnd ℂ) (u (n + b * s)) := by
      push_cast
      have : ∀ n ∈ range N, ((‖∑ h ∈ range H, u (n + h * s)‖ : ℂ)) ^ 2 = ∑ a ∈ range H, ∑ b ∈ range H, u (n + a * s) * (starRingEnd ℂ) (u (n + b * s)) := by
        intro n _
        rw [← Complex.mul_conj', map_sum, sum_mul_sum]
      rw [sum_congr rfl this, sum_comm]
      refine sum_congr rfl fun a _ => sum_comm
    have e2 : ∑ n ∈ range N, ‖∑ h ∈ range H, u (n + h * s)‖ ^ 2 = ‖((∑ n ∈ range N, ‖∑ h ∈ range H, u (n + h * s)‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
    rw [e2, e]
    set C : ℕ → ℝ := fun h => ‖∑ n ∈ range N, corr u (h * s) n‖ with hC
    have hC0 : ∀ h, 0 ≤ C h := fun h => norm_nonneg _
    have hc0 : C 0 ≤ N := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ n ∈ range N, (1:ℝ) := sum_le_sum fun n _ => corr_norm u hu _ n
        _ = N := by simp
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
    calc _ ≤ ∑ a ∈ range H, ∑ b ∈ range H, ‖∑ n ∈ range N, u (n + a * s) * (starRingEnd ℂ) (u (n + b * s))‖ :=
          (norm_sum_le _ _).trans (sum_le_sum fun a _ => norm_sum_le _ _)
      _ ≤ ∑ a ∈ range H, ∑ b ∈ range H, (C (max a b - min a b) + 2 * H * s) :=
          sum_le_sum fun a ha => sum_le_sum fun b hb => pair_sum u hu N H s a b (mem_range.1 ha) (mem_range.1 hb)
      _ = ∑ a ∈ range H, (∑ b ∈ range H, C (max a b - min a b) + 2 * H * H * s) := by
          refine sum_congr rfl fun a _ => ?_
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ ∑ a ∈ range H, (N + 2 * ∑ h ∈ Ico 1 H, C h + 2 * H * H * s) := sum_le_sum fun a ha => by have := row a ha; linarith
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  have hHr : (0:ℝ) ≤ H := by positivity
  have h4 : (H:ℝ) * ‖S‖ ≤ ‖D‖ + 2 * (H:ℝ) ^ 2 * s := by
    have : ‖(H:ℂ) * S‖ ≤ ‖(H:ℂ) * S - D‖ + ‖D‖ := by
      have := norm_add_le ((H:ℂ) * S - D) D; rwa [sub_add_cancel] at this
    rw [norm_mul, Complex.norm_natCast] at this
    linarith
  have h5 : (H:ℝ) ^ 2 * ‖S‖ ^ 2 ≤ 2 * ‖D‖ ^ 2 + 8 * (H:ℝ) ^ 4 * s ^ 2 := by
    have h6 : ((H:ℝ) * ‖S‖) ^ 2 ≤ (‖D‖ + 2 * (H:ℝ) ^ 2 * s) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
    nlinarith [sq_nonneg (‖D‖ - 2 * (H:ℝ) ^ 2 * s)]
  have h7 : ‖D‖ ^ 2 ≤ N * (H * N + 2 * H * ∑ h ∈ Ico 1 H, ‖∑ n ∈ range N, corr u (h * s) n‖ + 2 * (H:ℝ) ^ 3 * s) := h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  linarith

/-! ### polynomial phases -/

/-- f is a polynomial of degree at most d, with coefficient α of m^d, described by differences. -/
def IsPol {A : Type} [CommRing A] : ℕ → A → (ℕ → A) → Prop
  | 0, α, f => ∀ m, f m = α
  | d + 1, α, f => ∀ h : ℕ, IsPol d ((d + 1) * α * h) (fun m => f (m + h) - f m)

lemma pol_one {α : ℝ} {f : ℕ → ℝ} (h : IsPol 1 α f) (m : ℕ) : f m = α * m + f 0 := by
  have := h m 0
  simp only [zero_add] at this
  norm_num at this
  linarith

lemma lin_sum (β γ : ℝ) (hβ0 : 0 < |β|) (hβ : |β| ≤ 1/2) (M : ℕ) : ‖∑ m ∈ range M, ex (β * m + γ)‖ ≤ 1 / (2 * |β|) := by
  have e : ∀ m : ℕ, ex (β * m + γ) = ex γ * ex β ^ m := by
    intro m
    rw [add_comm, ex_add]
    congr 1
    unfold ex
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [e]
  rw [← mul_sum, norm_mul, ex_norm, one_mul]
  have hsin : 2 * |β| ≤ |Real.sin (Real.pi * β)| := by
    have hpi := Real.pi_pos
    have h1 : |Real.sin (Real.pi * β)| = Real.sin (Real.pi * |β|) := by
      rcases abs_cases β with ⟨e, hb⟩ | ⟨e, hb⟩
      · rw [e, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by rw [e] at hβ; nlinarith))]
      · rw [e, mul_neg, Real.sin_neg, abs_of_nonpos]
        have := Real.sin_nonneg_of_nonneg_of_le_pi (x := Real.pi * (-β)) (by nlinarith) (by rw [e] at hβ; nlinarith)
        rw [mul_neg, Real.sin_neg] at this; linarith
    rw [h1]
    have := Real.mul_le_sin (x := Real.pi * |β|) (by positivity) (by nlinarith)
    calc 2 * |β| = 2 / Real.pi * (Real.pi * |β|) := by field_simp
      _ ≤ _ := this
  have hnorm : ‖ex β - 1‖ = 2 * |Real.sin (Real.pi * β)| := by
    have := Complex.norm_exp_I_mul_ofReal_sub_one (2 * Real.pi * β)
    have e2 : Complex.exp (Complex.I * ((2 * Real.pi * β : ℝ) : ℂ)) = ex β := by unfold ex; congr 1; push_cast; ring
    rw [e2] at this
    rw [this, show 2 * Real.pi * β / 2 = Real.pi * β by ring, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hne : ex β ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hnorm
    linarith
  rw [geom_sum_eq hne, norm_div, hnorm, div_le_div_iff₀ (by linarith) (by linarith)]
  have h3 : ‖ex β ^ M - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, ex_norm, one_pow, norm_one]; norm_num
  nlinarith

lemma vdc_fin (H M P ε s : ℝ) (hH1 : 1 ≤ H) (hM : 0 < M) (hHε : 64 ≤ ε ^ 2 * H) (hHs : 64 * H ^ 2 * s ≤ ε ^ 2 * M) (hs : 0 ≤ s) (hsM : s ≤ M)
    (hb : H ^ 2 * P ^ 2 ≤ 2 * (M * (H * M + 2 * H * (H * (ε ^ 2 / 64 * M)) + 2 * H ^ 3 * s)) + 8 * H ^ 4 * s ^ 2) : H ^ 2 * P ^ 2 ≤ H ^ 2 * (ε * M) ^ 2 := by
  have t1 : 2 * (M * (H * M)) ≤ H ^ 2 * (ε ^ 2 * M ^ 2) / 32 := by
    have h0 : 0 ≤ H * M ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hHε h0
    linarith
  have t2 : 2 * (M * (2 * H * (H * (ε ^ 2 / 64 * M)))) = H ^ 2 * (ε ^ 2 * M ^ 2) / 16 := by ring
  have t3 : 2 * (M * (2 * H ^ 3 * s)) ≤ H ^ 2 * (ε ^ 2 * M ^ 2) / 16 := by
    have h5 : 64 * H * s ≤ ε ^ 2 * M := by
      refine le_trans ?_ hHs
      have : H ≤ H ^ 2 := by nlinarith
      nlinarith
    have h0 : 0 ≤ H ^ 2 * M := by positivity
    have := mul_le_mul_of_nonneg_left h5 h0
    linarith
  have t4 : 8 * H ^ 4 * s ^ 2 ≤ H ^ 2 * (ε ^ 2 * M ^ 2) / 8 := by
    have h5 : 64 * H ^ 2 * s * s ≤ ε ^ 2 * M * M := by
      calc 64 * H ^ 2 * s * s ≤ ε ^ 2 * M * s := mul_le_mul_of_nonneg_right hHs hs
        _ ≤ _ := mul_le_mul_of_nonneg_left hsM (by positivity)
    have h0 : 0 ≤ H ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left h5 h0
    linarith
  have hp : 0 ≤ H ^ 2 * (ε ^ 2 * M ^ 2) := by positivity
  rw [mul_pow]; linarith

/-- The iterated estimate with a stretch parameter. -/
lemma U_aux (d : ℕ) : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 2 ≤ K ∧ ∀ (α : ℝ) (f : ℕ → ℝ) (M s : ℕ), IsPol (d + 1) α f → 1 ≤ s →
    ((d + 1).factorial * |α|) * s ^ d ≤ 1 / K → K ≤ ((d + 1).factorial * |α|) * s ^ d * M → K * s ≤ M → ‖∑ m ∈ range M, ex (f m)‖ ≤ ε * M := by
  induction d with
  | zero =>
    intro ε hε
    refine ⟨max 2 (1 / ε), le_max_left _ _, fun α f M s hf hs h1 h2 h3 => ?_⟩
    have hK2 : (2:ℝ) ≤ max 2 (1 / ε) := le_max_left _ _
    have hKε : 1 / ε ≤ max 2 (1 / ε) := le_max_right _ _
    simp only [zero_add, Nat.factorial_one, Nat.cast_one, one_mul, pow_zero, mul_one] at h1 h2
    have hα : 0 < |α| := by
      by_contra hc
      have : |α| = 0 := le_antisymm (not_lt.1 hc) (abs_nonneg _)
      rw [this, zero_mul] at h2; linarith
    have hα2 : |α| ≤ 1/2 := h1.trans (one_div_le_one_div_of_le (by norm_num) hK2)
    have e : ∀ m, f m = α * m + f 0 := pol_one hf
    rw [sum_congr rfl fun m _ => by rw [e m]]
    refine (lin_sum α (f 0) hα hα2 M).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have h4 : 1 / ε ≤ |α| * M := hKε.trans h2
    rw [div_le_iff₀ hε] at h4
    nlinarith
  | succ d ih =>
    intro ε hε
    obtain ⟨H, hH⟩ : ∃ H : ℕ, 64 / ε ^ 2 + 1 ≤ H := exists_nat_ge _
    have hH1 : (1:ℝ) ≤ H := by have : 0 < 64 / ε ^ 2 := by positivity
                               linarith
    have hHn : 1 ≤ H := by exact_mod_cast hH1
    obtain ⟨K', hK'2, hK'⟩ := ih (ε ^ 2 / 64) (by positivity)
    set K : ℝ := K' * H + 64 * H ^ 2 / ε ^ 2 with hK
    have hKK' : K' ≤ K := by rw [hK]; have : 0 ≤ 64 * (H:ℝ) ^ 2 / ε ^ 2 := (by positivity); nlinarith
    have hKH : K' * H ≤ K := by rw [hK]; have : 0 ≤ 64 * (H:ℝ) ^ 2 / ε ^ 2 := (by positivity); linarith
    have hKε : 64 * (H:ℝ) ^ 2 ≤ ε ^ 2 * K := by
      have : 64 * (H:ℝ) ^ 2 / ε ^ 2 ≤ K := by rw [hK]; have : 0 ≤ K' * H := (by positivity); linarith
      rw [div_le_iff₀ (by positivity)] at this; linarith
    refine ⟨K, hK'2.trans hKK', fun α f M s hf hs h1 h2 h3 => ?_⟩
    have hsr : (1:ℝ) ≤ s := by exact_mod_cast hs
    have hKpos : 0 < K := by linarith
    have hMr : (0:ℝ) < M := by nlinarith
    set u : ℕ → ℂ := fun m => ex (f m) with hu
    have hu1 : ∀ n, ‖u n‖ ≤ 1 := fun n => (ex_norm _).le
    set Θ : ℝ := ((d + 1 + 1).factorial * |α|) * s ^ (d + 1) with hΘ
    have hcorr : ∀ h ∈ Ico 1 H, ‖∑ n ∈ range M, corr u (h * s) n‖ ≤ ε ^ 2 / 64 * M := by
      intro h hh
      rw [mem_Ico] at hh
      have hh1 : (1:ℝ) ≤ h := by exact_mod_cast hh.1
      have hhH : (h:ℝ) ≤ H := by exact_mod_cast hh.2.le
      have e : ∀ n, corr u (h * s) n = ex (f (n + h * s) - f n) := by
        intro n; unfold corr; rw [hu]; simp only; rw [ex_conj, ← ex_add]; congr 1
      simp_rw [e]
      have hpol := hf (h * s)
      refine hK' _ _ M s hpol hs ?_ ?_ ?_
      · have e2 : ((d + 1).factorial * |(((d + 1 : ℕ) : ℝ) + 1) * α * ((h * s : ℕ) : ℝ)|) * (s:ℝ) ^ d = Θ * h := by
          rw [hΘ, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ((d + 1 : ℕ) : ℝ) + 1), abs_of_nonneg (by positivity : (0:ℝ) ≤ ((h * s : ℕ) : ℝ)), Nat.factorial_succ (d + 1), pow_succ]
          push_cast; ring
        rw [e2]
        calc Θ * h ≤ 1 / K * H := mul_le_mul h1 hhH (by positivity) (by positivity)
          _ ≤ 1 / K' := by rw [one_div_mul_eq_div, div_le_div_iff₀ hKpos (by linarith)]; linarith
      · have e2 : ((d + 1).factorial * |(((d + 1 : ℕ) : ℝ) + 1) * α * ((h * s : ℕ) : ℝ)|) * (s:ℝ) ^ d = Θ * h := by
          rw [hΘ, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ((d + 1 : ℕ) : ℝ) + 1), abs_of_nonneg (by positivity : (0:ℝ) ≤ ((h * s : ℕ) : ℝ)), Nat.factorial_succ (d + 1), pow_succ]
          push_cast; ring
        rw [e2]
        have hΘ0 : 0 ≤ Θ := by rw [hΘ]; positivity
        calc K' ≤ K := hKK'
          _ ≤ Θ * M := h2
          _ ≤ Θ * h * M := by
              refine mul_le_mul_of_nonneg_right ?_ hMr.le
              exact le_mul_of_one_le_right hΘ0 hh1
      · exact le_trans (mul_le_mul_of_nonneg_right hKK' (by positivity)) h3
    have hv := vdc u hu1 M H s hHn
    have hcs : ∑ h ∈ Ico 1 H, ‖∑ n ∈ range M, corr u (h * s) n‖ ≤ H * (ε ^ 2 / 64 * M) := by
      calc _ ≤ ∑ h ∈ Ico 1 H, (ε ^ 2 / 64 * (M:ℝ)) := sum_le_sum hcorr
        _ = ((Ico 1 H).card : ℝ) * (ε ^ 2 / 64 * M) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le H 1
    set P := ‖∑ n ∈ range M, u n‖ with hP
    have hHε : 64 ≤ ε ^ 2 * H := by
      have : 64 / ε ^ 2 ≤ (H:ℝ) := by linarith
      rw [div_le_iff₀ (by positivity)] at this; linarith
    have hHs : 64 * (H:ℝ) ^ 2 * s ≤ ε ^ 2 * M := by
      calc 64 * (H:ℝ) ^ 2 * s ≤ ε ^ 2 * K * s := mul_le_mul_of_nonneg_right hKε (by positivity)
        _ = ε ^ 2 * (K * s) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
    have hb : (H:ℝ) ^ 2 * P ^ 2 ≤ 2 * (M * (H * M + 2 * H * (H * (ε ^ 2 / 64 * M)) + 2 * (H:ℝ) ^ 3 * s)) + 8 * (H:ℝ) ^ 4 * s ^ 2 := by
      refine hv.trans ?_
      gcongr
    have hfin : (H:ℝ) ^ 2 * P ^ 2 ≤ (H:ℝ) ^ 2 * (ε * M) ^ 2 := vdc_fin H M P ε s hH1 hMr hHε hHs (by positivity) (by nlinarith) hb
    have hfin2 := le_of_mul_le_mul_left hfin (by positivity)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hfin2

/-- Uniform bound for polynomial exponential sums. -/
theorem U (d : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ K : ℝ, 0 < K ∧ ∀ (α : ℝ) (f : ℕ → ℝ) (M : ℕ), IsPol (d + 1) α f →
    |α| ≤ 1 / K → K ≤ |α| * (M:ℝ) ^ (d + 1) → K ≤ M → ‖∑ m ∈ range M, ex (f m)‖ ≤ ε * M := by
  obtain ⟨K0, hK02, hK0⟩ := U_aux d ε hε
  set F : ℝ := ((d + 1).factorial : ℝ) with hF
  have hF1 : 1 ≤ F := by rw [hF]; exact_mod_cast Nat.factorial_pos _
  set K : ℝ := F * (2 ^ (d + 1) * K0 ^ (d + 2)) with hK
  have hK0pos : 0 < K0 := by linarith
  have hKpos : 0 < K := by rw [hK]; positivity
  have hp1 : (1:ℝ) ≤ 2 ^ (d + 1) := one_le_pow₀ (by norm_num)
  have hK0p : ∀ j, (1:ℝ) ≤ K0 ^ j := fun j => one_le_pow₀ (by linarith)
  refine ⟨K, hKpos, fun α f M hf h1 h2 h3 => ?_⟩
  have hMr : (0:ℝ) < M := lt_of_lt_of_le hKpos h3
  have hα : 0 < |α| := by
    by_contra hc
    have : |α| = 0 := le_antisymm (not_lt.1 hc) (abs_nonneg _)
    rw [this, zero_mul] at h2; linarith
  set Θ : ℝ := F * |α| with hΘ
  have hΘ0 : 0 < Θ := by positivity
  -- the least stretch with Θ s^d M ≥ K0
  have hex : ∃ s : ℕ, K0 ≤ Θ * ((s:ℝ) + 1) ^ d * M := by
    refine ⟨M, ?_⟩
    calc K0 ≤ K := by
          rw [hK]
          have : K0 ≤ K0 ^ (d + 2) := by
            calc K0 = K0 ^ 1 := (pow_one _).symm
              _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
          have h5 : K0 ^ (d + 2) ≤ 2 ^ (d + 1) * K0 ^ (d + 2) := le_mul_of_one_le_left (by positivity) hp1
          have h6 : 2 ^ (d + 1) * K0 ^ (d + 2) ≤ F * (2 ^ (d + 1) * K0 ^ (d + 2)) := le_mul_of_one_le_left (by positivity) hF1
          linarith
      _ ≤ |α| * (M:ℝ) ^ (d + 1) := h2
      _ ≤ Θ * (M:ℝ) ^ (d + 1) := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hα.le hF1) (by positivity)
      _ = Θ * (M:ℝ) ^ d * M := by rw [pow_succ]; ring
      _ ≤ _ := by gcongr; linarith
  classical
  set j := Nat.find hex with hj
  have hj1 := Nat.find_spec hex
  rw [← hj] at hj1
  refine hK0 α f M (j + 1) hf (by omega) ?_ ?_ ?_
  · push_cast
    change Θ * ((j:ℝ) + 1) ^ d ≤ 1 / K0
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0]; simp only [Nat.cast_zero, zero_add, one_pow, mul_one]
      calc Θ ≤ F * (1 / K) := mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = 1 / (2 ^ (d + 1) * K0 ^ (d + 2)) := by rw [hK]; field_simp
        _ ≤ 1 / K0 := by
            refine one_div_le_one_div_of_le hK0pos ?_
            have : K0 ≤ K0 ^ (d + 2) := by
              calc K0 = K0 ^ 1 := (pow_one _).symm
                _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
            have h5 : K0 ^ (d + 2) ≤ 2 ^ (d + 1) * K0 ^ (d + 2) := le_mul_of_one_le_left (by positivity) hp1
            linarith
    · have hmin := Nat.find_min hex (m := j - 1) (by omega)
      have hjr : (((j - 1 : ℕ) : ℝ)) + 1 = j := by exact_mod_cast Nat.sub_add_cancel hpos
      rw [hjr, not_le] at hmin
      have hj2 : ((j:ℝ) + 1) ^ d ≤ 2 ^ d * (j:ℝ) ^ d := by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ d
        have : (1:ℝ) ≤ j := by exact_mod_cast hpos
        linarith
      have h7 : Θ * ((j:ℝ) + 1) ^ d * M ≤ 2 ^ d * K0 := by
        calc Θ * ((j:ℝ) + 1) ^ d * M ≤ Θ * (2 ^ d * (j:ℝ) ^ d) * M := by gcongr
          _ = 2 ^ d * (Θ * (j:ℝ) ^ d * M) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hmin.le (by positivity)
      rw [le_div_iff₀ hK0pos]
      have h8 : 2 ^ d * K0 * K0 ≤ M := by
        refine le_trans ?_ h3
        rw [hK]
        have a1 : 2 ^ d * K0 * K0 ≤ 2 ^ (d + 1) * K0 ^ (d + 2) := by
          have b1 : (2:ℝ) ^ d ≤ 2 ^ (d + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          have b2 : K0 * K0 ≤ K0 ^ (d + 2) := by
            rw [← sq]; exact pow_le_pow_right₀ (by linarith) (by omega)
          calc 2 ^ d * K0 * K0 = 2 ^ d * (K0 * K0) := by ring
            _ ≤ _ := mul_le_mul b1 b2 (by positivity) (by positivity)
        exact a1.trans (le_mul_of_one_le_left (by positivity) hF1)
      have h9 : Θ * ((j:ℝ) + 1) ^ d * K0 * M ≤ 1 * M := by
        calc Θ * ((j:ℝ) + 1) ^ d * K0 * M = Θ * ((j:ℝ) + 1) ^ d * M * K0 := by ring
          _ ≤ 2 ^ d * K0 * K0 := mul_le_mul_of_nonneg_right h7 hK0pos.le
          _ ≤ 1 * M := by rw [one_mul]; exact h8
      exact le_of_mul_le_mul_right h9 hMr
  · push_cast; exact hj1
  · push_cast
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0]; simp only [Nat.cast_zero, zero_add, mul_one]
      refine le_trans ?_ h3
      rw [hK]
      have : K0 ≤ K0 ^ (d + 2) := by
        calc K0 = K0 ^ 1 := (pow_one _).symm
          _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
      have h5 : K0 ^ (d + 2) ≤ 2 ^ (d + 1) * K0 ^ (d + 2) := le_mul_of_one_le_left (by positivity) hp1
      have h6 : 2 ^ (d + 1) * K0 ^ (d + 2) ≤ F * (2 ^ (d + 1) * K0 ^ (d + 2)) := le_mul_of_one_le_left (by positivity) hF1
      linarith
    · have hmin := Nat.find_min hex (m := j - 1) (by omega)
      have hjr : (((j - 1 : ℕ) : ℝ)) + 1 = j := by exact_mod_cast Nat.sub_add_cancel hpos
      rw [hjr, not_le] at hmin
      have hj1r : (1:ℝ) ≤ j := by exact_mod_cast hpos
      by_contra hc
      push Not at hc
      have hjM : (M:ℝ) < K0 * (2 * j) := by
        have : K0 * ((j:ℝ) + 1) ≤ K0 * (2 * j) := mul_le_mul_of_nonneg_left (by linarith) hK0pos.le
        linarith
      have hMd : (M:ℝ) ^ d ≤ (2 * K0) ^ d * (j:ℝ) ^ d := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hMr.le (by linarith) d
      have h10 : Θ * (M:ℝ) ^ (d + 1) ≤ (2 * K0) ^ d * K0 := by
        calc Θ * (M:ℝ) ^ (d + 1) = Θ * (M:ℝ) ^ d * M := by rw [pow_succ]; ring
          _ ≤ Θ * ((2 * K0) ^ d * (j:ℝ) ^ d) * M := by gcongr
          _ = (2 * K0) ^ d * (Θ * (j:ℝ) ^ d * M) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hmin.le (by positivity)
      have h11 : K ≤ Θ * (M:ℝ) ^ (d + 1) := h2.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hα.le hF1) (by positivity))
      have h12 : (2 * K0) ^ d * K0 < K := by
        rw [hK]
        have a1 : (2 * K0) ^ d * K0 = 2 ^ d * K0 ^ (d + 1) := by rw [mul_pow, pow_succ]; ring
        rw [a1]
        have a2 : (2:ℝ) ^ d * K0 ^ (d + 1) < 2 ^ (d + 1) * K0 ^ (d + 2) := by
          have b1 : (2:ℝ) ^ d < 2 ^ (d + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
          have b2 : K0 ^ (d + 1) ≤ K0 ^ (d + 2) := pow_le_pow_right₀ (by linarith) (by omega)
          have b3 : 0 < K0 ^ (d + 1) := by positivity
          have b4 : (0:ℝ) < 2 ^ (d + 1) := by positivity
          nlinarith
        exact lt_of_lt_of_le a2 (le_mul_of_one_le_left (by positivity) hF1)
      linarith

/-! ### square waves and trigonometric polynomials -/

noncomputable def sw (x : ℝ) : ℝ := if Int.fract x < 1/2 then 1 else -1

lemma sw_abs (x : ℝ) : |sw x| = 1 := by unfold sw; split_ifs <;> simp

noncomputable def st (τ x : ℝ) : ℝ := max (-1) (min 1 (Real.sin (2 * Real.pi * x) / τ))
noncomputable def gt (τ x : ℝ) : ℝ := 2 * max 0 (2 - |Real.sin (2 * Real.pi * x)| / τ)

lemma st_abs (τ x : ℝ) : |st τ x| ≤ 1 := by
  unfold st; rw [abs_le]; exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
lemma gt_nonneg (τ x : ℝ) : 0 ≤ gt τ x := mul_nonneg (by norm_num) (le_max_left _ _)

lemma sin_fract (x : ℝ) : Real.sin (2 * Real.pi * x) = Real.sin (2 * Real.pi * Int.fract x) := by
  have : 2 * Real.pi * x = 2 * Real.pi * Int.fract x + (⌊x⌋ : ℤ) * (2 * Real.pi) := by
    have := Int.fract_add_floor x
    calc 2 * Real.pi * x = 2 * Real.pi * (Int.fract x + ⌊x⌋) := by rw [this]
      _ = _ := by ring
  rw [this, Real.sin_add_int_mul_two_pi]

lemma sw_close (τ x : ℝ) (hτ : 0 < τ) : |sw x - st τ x| ≤ gt τ x := by
  by_cases h : |Real.sin (2 * Real.pi * x)| < τ
  · have h1 : |Real.sin (2 * Real.pi * x)| / τ ≤ 1 := by rw [div_le_one hτ]; exact h.le
    have h2 : 2 ≤ gt τ x := by
      unfold gt
      have : 1 ≤ max 0 (2 - |Real.sin (2 * Real.pi * x)| / τ) := le_max_of_le_right (by linarith)
      linarith
    have h3 := abs_sub (sw x) (st τ x)
    have h4 := st_abs τ x
    rw [sw_abs] at h3
    linarith
  · push Not at h
    have hpi := Real.pi_pos
    have hf0 := Int.fract_nonneg x
    have hf1 := Int.fract_lt_one x
    have heq : sw x = st τ x := by
      unfold sw st
      split_ifs with hx
      · have hs : 0 ≤ Real.sin (2 * Real.pi * x) := by
          rw [sin_fract]; exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
        rw [abs_of_nonneg hs] at h
        have : 1 ≤ Real.sin (2 * Real.pi * x) / τ := by rw [le_div_iff₀ hτ]; linarith
        rw [min_eq_left this]; norm_num
      · push Not at hx
        have hs : Real.sin (2 * Real.pi * x) ≤ 0 := by
          rw [sin_fract]
          have := Real.sin_nonneg_of_nonneg_of_le_pi (x := 2 * Real.pi * Int.fract x - Real.pi) (by nlinarith) (by nlinarith)
          rw [Real.sin_sub_pi] at this; linarith
        rw [abs_of_nonpos hs] at h
        have h2 : Real.sin (2 * Real.pi * x) / τ ≤ -1 := by rw [div_le_iff₀ hτ]; linarith
        rw [min_eq_right (by linarith), max_eq_left h2]
    rw [heq, sub_self, abs_zero]; exact gt_nonneg τ x

lemma st_cont (τ : ℝ) : Continuous (st τ) := by unfold st; fun_prop
lemma gt_cont (τ : ℝ) : Continuous (gt τ) := by unfold gt; fun_prop
lemma st_per (τ : ℝ) : Function.Periodic (st τ) 1 := by
  intro x; unfold st
  have : 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi := by ring
  rw [this, Real.sin_add_two_pi]
lemma gt_per (τ : ℝ) : Function.Periodic (gt τ) 1 := by
  intro x; unfold gt
  have : 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi := by ring
  rw [this, Real.sin_add_two_pi]

lemma st_half (τ x : ℝ) : st τ (x + 1/2) = -st τ x := by
  unfold st
  have : 2 * Real.pi * (x + 1/2) = 2 * Real.pi * x + Real.pi := by ring
  rw [this, Real.sin_add_pi, neg_div]
  set v := Real.sin (2 * Real.pi * x) / τ
  rcases le_total v (-1) with h | h
  · rw [min_eq_right (by linarith : v ≤ 1), max_eq_left h, min_eq_left (by linarith : (1:ℝ) ≤ -v)]; norm_num
  · rcases le_total v 1 with h2 | h2
    · rw [min_eq_right h2, max_eq_right h, min_eq_right (by linarith : -v ≤ 1), max_eq_right (by linarith)]
    · rw [min_eq_left h2, min_eq_right (by linarith : -v ≤ 1), max_eq_left (by linarith : -v ≤ -1)]; norm_num

lemma st_int (τ : ℝ) : ∫ x in (0:ℝ)..1, st τ x = 0 := by
  have hi : ∀ a b, IntervalIntegrable (st τ) MeasureTheory.volume a b := fun a b => (st_cont τ).intervalIntegrable a b
  have h1 : ∫ x in (0:ℝ)..(1/2), st τ (x + 1/2) = ∫ x in (1/2:ℝ)..1, st τ x := by
    rw [intervalIntegral.integral_comp_add_right]; norm_num
  simp_rw [st_half] at h1
  rw [intervalIntegral.integral_neg] at h1
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1/2)) (hi (1/2) 1), ← h1]; ring

lemma gt_int : ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 < τ ∧ ∫ x in (0:ℝ)..1, gt τ x ≤ ε := by
  intro ε hε
  have h : Tendsto (fun n : ℕ => ∫ x in (0:ℝ)..1, gt (1 / ((n:ℝ) + 1)) x) atTop (𝓝 (∫ x in (0:ℝ)..1, (0:ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 4) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun n => (gt_cont _).aestronglyMeasurable
    · refine Eventually.of_forall fun n => Eventually.of_forall fun x _ => ?_
      rw [Real.norm_of_nonneg (gt_nonneg _ _)]
      unfold gt
      have : max 0 (2 - |Real.sin (2 * Real.pi * x)| / (1 / ((n:ℝ) + 1))) ≤ 2 := max_le (by norm_num) (by have : 0 ≤ |Real.sin (2 * Real.pi * x)| / (1 / ((n:ℝ) + 1)) := (by positivity); linarith)
      linarith
    · simp
    · have hne : ∀ᵐ x : ℝ, x ∉ ({0, 1/2, 1} : Set ℝ) := by
        refine MeasureTheory.compl_mem_ae_iff.2 ?_
        exact (Set.toFinite _).measure_zero _
      filter_upwards [hne] with x hx hmem
      rw [Set.uIoc_of_le zero_le_one] at hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
      have hsin : Real.sin (2 * Real.pi * x) ≠ 0 := by
        intro h0
        rw [Real.sin_eq_zero_iff] at h0
        obtain ⟨n, hn⟩ := h0
        have hpi := Real.pi_pos
        have hn2 : (n:ℝ) = 2 * x := by
          have : (n:ℝ) * Real.pi = 2 * x * Real.pi := by rw [hn]; ring
          exact mul_right_cancel₀ hpi.ne' this
        have a1 : (0:ℝ) < n := by rw [hn2]; linarith [hmem.1]
        have a2 : (n:ℝ) ≤ 2 := by rw [hn2]; linarith [hmem.2]
        have b1 : 0 < n := by exact_mod_cast a1
        have b2 : n ≤ 2 := by exact_mod_cast a2
        interval_cases n
        · apply hx.2.1; push_cast at hn2; linarith
        · apply hx.2.2; push_cast at hn2; linarith
      refine tendsto_const_nhds.congr' ?_
      have hp := abs_pos.2 hsin
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / |Real.sin (2 * Real.pi * x)|)] with n hn
      rw [div_le_iff₀ hp] at hn
      unfold gt
      rw [max_eq_left]
      · ring
      · rw [div_div_eq_mul_div, div_one]; nlinarith
  rw [intervalIntegral.integral_zero] at h
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds hε)).exists
  exact ⟨1 / ((n:ℝ) + 1), by positivity, hn.le⟩

noncomputable def ev (c : ℤ →₀ ℂ) (x : ℝ) : ℂ := c.sum fun h z => z * ex (h * x)

lemma trig_approx (F : ℝ → ℝ) (hF : Continuous F) (hp : Function.Periodic F 1) (η : ℝ) (hη : 0 < η) : ∃ c : ℤ →₀ ℂ, ∀ x, ‖(F x : ℂ) - ev c x‖ ≤ η := by
  have : Fact ((0:ℝ) < 1) := ⟨one_pos⟩
  set G : AddCircle (1:ℝ) → ℂ := AddCircle.liftIco 1 0 (fun y => ((F y : ℝ) : ℂ)) with hG
  have hGc : Continuous G := by
    refine AddCircle.liftIco_continuous (by have := hp 0; rw [zero_add] at this; rw [zero_add, this]) ?_
    exact (Complex.continuous_ofReal.comp hF).continuousOn
  have hval : ∀ y : ℝ, G (y : AddCircle (1:ℝ)) = ((F y : ℝ) : ℂ) := by
    intro y
    have h1 : (y : AddCircle (1:ℝ)) = ((Int.fract y : ℝ) : AddCircle (1:ℝ)) := by
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      exact ⟨⌊y⌋, by rw [zsmul_eq_mul, mul_one, Int.self_sub_fract]⟩
    have h2 : F (Int.fract y) = F y := by
      have := hp.sub_int_mul_eq ⌊y⌋ (x := y)
      rw [mul_one] at this; exact this
    rw [h1, hG, AddCircle.liftIco_coe_apply, h2]
    rw [zero_add]; exact ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩
  have hf : (⟨G, hGc⟩ : C(AddCircle (1:ℝ), ℂ)) ∈ (Submodule.span ℂ (Set.range (fourier : ℤ → C(AddCircle (1:ℝ), ℂ)))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]; trivial
  have hf' : (⟨G, hGc⟩ : C(AddCircle (1:ℝ), ℂ)) ∈ closure ((Submodule.span ℂ (Set.range (fourier : ℤ → C(AddCircle (1:ℝ), ℂ)))) : Set C(AddCircle (1:ℝ), ℂ)) := hf
  obtain ⟨g, hg, hgf⟩ := Metric.mem_closure_iff.1 hf' η hη
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hg
  refine ⟨c, fun x => ?_⟩
  have h1 : g (x : AddCircle (1:ℝ)) = ev c x := by
    rw [← hc]
    unfold ev Finsupp.sum
    rw [ContinuousMap.coe_sum, Finset.sum_apply]
    refine sum_congr rfl fun h _ => ?_
    rw [ContinuousMap.smul_apply, smul_eq_mul, fourier_coe_apply]
    congr 1; unfold ex; congr 1; push_cast; ring
  rw [← h1, ← hval x, ← dist_eq_norm]
  exact ((ContinuousMap.dist_apply_le_dist (f := ⟨G, hGc⟩) (g := g) (x : AddCircle (1:ℝ)))).trans hgf.le

lemma ex_int (h : ℤ) : ∫ x in (0:ℝ)..1, ex (h * x) = if h = 0 then 1 else 0 := by
  split_ifs with h0
  · subst h0; simp [ex_zero]
  · have hc : (2 * Real.pi * h * Complex.I : ℂ) ≠ 0 := by
      have : (h:ℂ) ≠ 0 := by exact_mod_cast h0
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [this, hpi]
    have e2 : ∀ y : ℝ, ex (h * y) = Complex.exp ((2 * Real.pi * h * Complex.I) * y) := by
      intro y; unfold ex; congr 1; push_cast; ring
    simp_rw [e2]
    rw [integral_exp_mul_complex hc]
    have e3 : Complex.exp (2 * Real.pi * h * Complex.I * ((1:ℝ):ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]; exact ⟨h, by push_cast; ring⟩
    rw [e3]; simp

lemma ex_cont : Continuous ex := by unfold ex; fun_prop

lemma ev_int (c : ℤ →₀ ℂ) : ∫ x in (0:ℝ)..1, ev c x = c 0 := by
  have hi : ∀ h ∈ c.support, IntervalIntegrable (fun x : ℝ => c h * ex (h * x)) MeasureTheory.volume 0 1 := fun h _ => by
    have : Continuous (fun x : ℝ => c h * ex (h * x)) := continuous_const.mul (ex_cont.comp (continuous_const.mul continuous_id))
    exact this.intervalIntegrable _ _
  change ∫ x in (0:ℝ)..1, ∑ h ∈ c.support, c h * ex (h * x) = c 0
  rw [intervalIntegral.integral_finsetSum hi]
  simp_rw [intervalIntegral.integral_const_mul]
  have : ∀ h ∈ c.support, c h * ∫ x in (0:ℝ)..1, ex (h * x) = if h = 0 then c 0 else 0 := by
    intro h _
    rw [ex_int]; split_ifs with h0
    · rw [h0, mul_one]
    · rw [mul_zero]
  rw [sum_congr rfl this, sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.1 h).symm

lemma ev_cont (c : ℤ →₀ ℂ) : Continuous (ev c) := by
  unfold ev Finsupp.sum
  exact continuous_finsetSum _ fun h _ => continuous_const.mul (ex_cont.comp (continuous_const.mul continuous_id))

lemma const_close (F : ℝ → ℝ) (hF : Continuous F) (c : ℤ →₀ ℂ) (η : ℝ) (h : ∀ x, ‖(F x : ℂ) - ev c x‖ ≤ η) : ‖((∫ x in (0:ℝ)..1, F x : ℝ) : ℂ) - c 0‖ ≤ η := by
  have i1 : IntervalIntegrable (fun x : ℝ => ((F x : ℝ) : ℂ)) MeasureTheory.volume 0 1 := (Complex.continuous_ofReal.comp hF).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x : ℝ => ev c x) MeasureTheory.volume 0 1 := (ev_cont c).intervalIntegrable _ _
  rw [← ev_int, ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_sub i1 i2]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := η) (f := fun x : ℝ => (F x : ℂ) - ev c x) (fun x _ => h x)
  simpa using this

lemma prod_diff (I : Finset ℕ) (a b : ℕ → ℂ) (ha : ∀ i, ‖a i‖ ≤ 2) (hb : ∀ i, ‖b i‖ ≤ 2) : ‖∏ i ∈ I, a i - ∏ i ∈ I, b i‖ ≤ 2 ^ I.card * ∑ i ∈ I, ‖a i - b i‖ := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert j I hj ih =>
    rw [prod_insert hj, prod_insert hj, sum_insert hj, card_insert_of_notMem hj]
    have e : a j * ∏ i ∈ I, a i - b j * ∏ i ∈ I, b i = a j * (∏ i ∈ I, a i - ∏ i ∈ I, b i) + (a j - b j) * ∏ i ∈ I, b i := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 : ‖∏ i ∈ I, b i‖ ≤ 2 ^ I.card := by
      rw [norm_prod]
      calc _ ≤ ∏ i ∈ I, (2:ℝ) := prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => hb i
        _ = _ := by rw [prod_const]
    have h2 : ‖a j‖ * ‖∏ i ∈ I, a i - ∏ i ∈ I, b i‖ ≤ 2 * (2 ^ I.card * ∑ i ∈ I, ‖a i - b i‖) := mul_le_mul (ha j) ih (norm_nonneg _) (by norm_num)
    have h3 : ‖a j - b j‖ * ‖∏ i ∈ I, b i‖ ≤ ‖a j - b j‖ * 2 ^ I.card := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    have h4 : 0 ≤ ‖a j - b j‖ * 2 ^ I.card := by positivity
    rw [pow_succ]
    nlinarith

/-- Products of square waves are controlled by finitely many exponential sums. -/
theorem prod_sw (k : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ H : ℕ, ∃ ε1 : ℝ, 0 < ε1 ∧ ∀ (I : Finset ℕ) (x : ℕ → ℕ → ℝ) (M : ℕ), I.Nonempty → I ⊆ range k →
    (∀ h : ℕ → ℤ, (∃ i ∈ I, h i ≠ 0) → (∀ i, |h i| ≤ H) → ‖∑ m ∈ range M, ex (∑ i ∈ I, h i * x i m)‖ ≤ ε1 * M) →
    |∑ m ∈ range M, ∏ i ∈ I, sw (x i m)| ≤ ε * M := by
  classical
  set η : ℝ := min (1/2) (ε / (2 ^ k * (k + 1) * 8)) with hη
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : η ≤ 1/2 := min_le_left _ _
  have hη2 : 2 ^ k * (k + 1) * (8 * η) ≤ ε := by
    have : η ≤ ε / (2 ^ k * (k + 1) * 8) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨τ, hτ, hgt⟩ := gt_int η hη0
  obtain ⟨c, hc⟩ := trig_approx (st τ) (st_cont τ) (st_per τ) η hη0
  obtain ⟨g, hg⟩ := trig_approx (gt τ) (gt_cont τ) (gt_per τ) η hη0
  set S := c.support.erase 0 with hS
  set T : ℝ → ℂ := fun y => ∑ h ∈ S, c h * ex (h * y) with hT
  have hTev : ∀ y, ev c y = c 0 + T y := by
    intro y
    unfold ev Finsupp.sum
    by_cases h0 : (0:ℤ) ∈ c.support
    · rw [← add_sum_erase _ _ h0]; simp [ex_zero, hT, hS]
    · have : c 0 = 0 := Finsupp.notMem_support_iff.1 h0
      rw [this, zero_add, hT, hS, erase_eq_of_notMem h0]
  have hc0 : ‖c 0‖ ≤ η := by
    have := const_close (st τ) (st_cont τ) c η hc
    rw [st_int] at this; simpa using this
  have hTclose : ∀ y, ‖((sw y : ℝ) : ℂ) - T y‖ ≤ gt τ y + 2 * η := by
    intro y
    have e : ((sw y : ℝ) : ℂ) - T y = (((sw y - st τ y : ℝ)) : ℂ) + (((st τ y : ℝ) : ℂ) - ev c y) + c 0 := by rw [hTev]; push_cast; ring
    rw [e]
    have h1 : ‖(((sw y - st τ y : ℝ)) : ℂ)‖ ≤ gt τ y := by rw [Complex.norm_real]; exact sw_close τ y hτ
    have h2 := norm_add_le (((sw y - st τ y : ℝ) : ℂ) + (((st τ y : ℝ) : ℂ) - ev c y)) (c 0)
    have h3 := norm_add_le (((sw y - st τ y : ℝ) : ℂ)) (((st τ y : ℝ) : ℂ) - ev c y)
    have h4 := hc y
    linarith
  have hT2 : ∀ y, ‖T y‖ ≤ 2 := by
    intro y
    have e : T y = ((st τ y : ℝ) : ℂ) - (((st τ y : ℝ) : ℂ) - ev c y) - c 0 := by rw [hTev]; ring
    rw [e]
    have h1 := norm_sub_le (((st τ y : ℝ) : ℂ) - (((st τ y : ℝ) : ℂ) - ev c y)) (c 0)
    have h2 := norm_sub_le ((st τ y : ℝ) : ℂ) (((st τ y : ℝ) : ℂ) - ev c y)
    have h3 : ‖((st τ y : ℝ) : ℂ)‖ ≤ 1 := by rw [Complex.norm_real]; exact st_abs τ y
    have h4 := hc y
    linarith
  set Cc : ℝ := 1 + ∑ h ∈ S, ‖c h‖ with hCc
  have hCs : 0 ≤ ∑ h ∈ S, ‖c h‖ := sum_nonneg fun _ _ => norm_nonneg _
  set Cg : ℝ := ∑ h ∈ g.support, ‖g h‖ with hCg
  have hCg0 : 0 ≤ Cg := sum_nonneg fun _ _ => norm_nonneg _
  set H : ℕ := ∑ h ∈ c.support, h.natAbs + ∑ h ∈ g.support, h.natAbs with hH
  set ε1 : ℝ := min (η / (Cg + 1)) (ε / (4 * Cc ^ k)) with hε1
  have hCc1 : 1 ≤ Cc := by rw [hCc]; linarith
  have hε10 : 0 < ε1 := by rw [hε1]; positivity
  refine ⟨H, ε1, hε10, fun I x M hI hIk hsum => ?_⟩
  have hIc : I.card ≤ k := by have := card_le_card hIk; rwa [card_range] at this
  -- one-dimensional estimate for g
  have hone : ∀ i ∈ I, ∑ m ∈ range M, gt τ (x i m) ≤ 4 * η * M := by
    intro i hi
    have h1 : ‖((∑ m ∈ range M, gt τ (x i m) : ℝ) : ℂ) - ∑ m ∈ range M, ev g (x i m)‖ ≤ η * M := by
      push_cast
      rw [← sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ m ∈ range M, η := sum_le_sum fun m _ => hg _
        _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    have h2 : ‖∑ m ∈ range M, ev g (x i m) - M * g 0‖ ≤ Cg * (ε1 * M) := by
      have e : ∑ m ∈ range M, ev g (x i m) - M * g 0 = ∑ h ∈ g.support.erase 0, g h * ∑ m ∈ range M, ex (h * x i m) := by
        have e1 : ∑ m ∈ range M, ev g (x i m) = ∑ h ∈ g.support, g h * ∑ m ∈ range M, ex (h * x i m) := by
          unfold ev Finsupp.sum
          rw [sum_comm]
          exact sum_congr rfl fun h _ => by rw [mul_sum]
        rw [e1]
        by_cases h0 : (0:ℤ) ∈ g.support
        · rw [← add_sum_erase _ _ h0]; simp [ex_zero]; ring
        · have : g 0 = 0 := Finsupp.notMem_support_iff.1 h0
          rw [this, erase_eq_of_notMem h0]; simp
      rw [e]
      refine (norm_sum_le _ _).trans ?_
      rw [hCg, sum_mul]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun h => ‖g h‖ * (ε1 * (M:ℝ))) (erase_subset 0 g.support) fun h _ _ => by positivity)
      refine sum_le_sum fun h hh => ?_
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [mem_erase] at hh
      have hb := hsum (fun j => if j = i then h else 0) ⟨i, hi, by simpa using hh.1⟩ (fun j => by
        have : h.natAbs ≤ H := by
          have : h.natAbs ≤ ∑ h ∈ g.support, h.natAbs := single_le_sum (f := fun h : ℤ => h.natAbs) (fun _ _ => Nat.zero_le _) hh.2
          omega
        split_ifs
        · rw [Int.abs_eq_natAbs]; exact_mod_cast this
        · simp)
      refine le_trans (le_of_eq ?_) hb
      congr 1
      refine sum_congr rfl fun m _ => ?_
      congr 1
      rw [sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · intro h'; exact absurd hi h'
    have h3 : ‖g 0‖ ≤ 2 * η := by
      have h4 := const_close (gt τ) (gt_cont τ) g η hg
      have h5 : ‖((∫ x in (0:ℝ)..1, gt τ x : ℝ) : ℂ)‖ ≤ η := by
        rw [Complex.norm_real, Real.norm_of_nonneg (intervalIntegral.integral_nonneg zero_le_one fun y _ => gt_nonneg τ y)]; exact hgt
      have h6 := norm_sub_norm_le (g 0) ((∫ x in (0:ℝ)..1, gt τ x : ℝ) : ℂ)
      rw [norm_sub_rev] at h6
      linarith
    have h7 : Cg * (ε1 * M) ≤ η * M := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : ε1 ≤ η / (Cg + 1) := min_le_left _ _
      rw [le_div_iff₀ (by positivity)] at this
      nlinarith
    have h8 : ‖((∑ m ∈ range M, gt τ (x i m) : ℝ) : ℂ)‖ ≤ 4 * η * M := by
      have e : ((∑ m ∈ range M, gt τ (x i m) : ℝ) : ℂ) = (((∑ m ∈ range M, gt τ (x i m) : ℝ) : ℂ) - ∑ m ∈ range M, ev g (x i m)) + (∑ m ∈ range M, ev g (x i m) - M * g 0) + M * g 0 := by ring
      rw [e]
      have a1 := norm_add_le ((((∑ m ∈ range M, gt τ (x i m) : ℝ) : ℂ) - ∑ m ∈ range M, ev g (x i m)) + (∑ m ∈ range M, ev g (x i m) - M * g 0)) (M * g 0)
      have a2 := norm_add_le (((∑ m ∈ range M, gt τ (x i m) : ℝ) : ℂ) - ∑ m ∈ range M, ev g (x i m)) (∑ m ∈ range M, ev g (x i m) - M * g 0)
      have a3 : ‖(M:ℂ) * g 0‖ ≤ 2 * η * M := by
        rw [norm_mul, Complex.norm_natCast]
        have := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) M)
        linarith
      linarith
    rw [Complex.norm_real] at h8
    exact (le_abs_self _).trans h8
  -- the main term
  have hmain : ‖∑ m ∈ range M, ∏ i ∈ I, T (x i m)‖ ≤ Cc ^ k * (ε1 * M) := by
    have e : ∀ m, ∏ i ∈ I, T (x i m) = ∑ p ∈ I.pi (fun _ => S), (∏ j ∈ I.attach, c (p j.1 j.2)) * ex (∑ i ∈ I, ((if hi : i ∈ I then p i hi else 0 : ℤ) : ℝ) * x i m) := by
      intro m
      simp only [hT]
      rw [Finset.prod_sum]
      refine sum_congr rfl fun p _ => ?_
      rw [prod_mul_distrib]
      congr 1
      have hexp : ∀ (J : Finset {i // i ∈ I}) (f : {i // i ∈ I} → ℝ), ∏ j ∈ J, ex (f j) = ex (∑ j ∈ J, f j) := by
        intro J f
        induction J using Finset.induction_on with
        | empty => simp [ex_zero]
        | insert j J hj ih => rw [prod_insert hj, sum_insert hj, ih, ex_add]
      rw [hexp]
      congr 1
      rw [← sum_attach I]
      refine sum_congr rfl fun j _ => ?_
      rw [dif_pos j.2]
    simp_rw [e]
    rw [sum_comm]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ p ∈ I.pi (fun _ => S), ‖∑ m ∈ range M, (∏ j ∈ I.attach, c (p j.1 j.2)) * ex (∑ i ∈ I, ((if hi : i ∈ I then p i hi else 0 : ℤ) : ℝ) * x i m)‖ ≤ (∏ j ∈ I.attach, ‖c (p j.1 j.2)‖) * (ε1 * M) := by
      intro p hp
      rw [Finset.mem_pi] at hp
      rw [← mul_sum, norm_mul, norm_prod]
      refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ => norm_nonneg _)
      obtain ⟨i0, hi0⟩ := hI
      refine hsum (fun i => if hi : i ∈ I then p i hi else 0) ⟨i0, hi0, ?_⟩ fun i => ?_
      · rw [dif_pos hi0]; have := hp i0 hi0; rw [hS, mem_erase] at this; exact this.1
      · split_ifs with hi
        · have h1 := hp i hi
          rw [hS, mem_erase] at h1
          have : (p i hi).natAbs ≤ ∑ h ∈ c.support, h.natAbs := single_le_sum (f := fun h : ℤ => h.natAbs) (fun _ _ => Nat.zero_le _) h1.2
          rw [Int.abs_eq_natAbs]
          exact_mod_cast (by omega : (p i hi).natAbs ≤ H)
        · simp
    refine (sum_le_sum hterm).trans ?_
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← Finset.prod_sum I (fun _ => S) (fun _ h => ‖c h‖), prod_const]
    calc (∑ h ∈ S, ‖c h‖) ^ I.card ≤ Cc ^ I.card := pow_le_pow_left₀ hCs (by rw [hCc]; linarith) _
      _ ≤ Cc ^ k := pow_le_pow_right₀ hCc1 hIc
  have hmain2 : Cc ^ k * (ε1 * M) ≤ ε / 4 * M := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : ε1 ≤ ε / (4 * Cc ^ k) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hdiff : ‖((∑ m ∈ range M, ∏ i ∈ I, sw (x i m) : ℝ) : ℂ) - ∑ m ∈ range M, ∏ i ∈ I, T (x i m)‖ ≤ 3 / 4 * ε * M := by
    push_cast
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ m ∈ range M, 2 ^ k * ∑ i ∈ I, (gt τ (x i m) + 2 * η) := by
          refine sum_le_sum fun m _ => ?_
          refine (prod_diff I (fun i => ((sw (x i m) : ℝ) : ℂ)) (fun i => T (x i m)) (fun i => by rw [Complex.norm_real, Real.norm_eq_abs, sw_abs]; norm_num) (fun i => hT2 _)).trans ?_
          refine mul_le_mul (pow_le_pow_right₀ (by norm_num) hIc) (sum_le_sum fun i _ => hTclose _) (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
      _ = 2 ^ k * ∑ i ∈ I, (∑ m ∈ range M, gt τ (x i m) + M * (2 * η)) := by
          rw [← mul_sum, sum_comm]
          congr 1
          refine sum_congr rfl fun i _ => ?_
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      _ ≤ 2 ^ k * ∑ i ∈ I, (6 * η * M) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (by positivity)
          have := hone i hi; linarith
      _ = 2 ^ k * I.card * (6 * η) * M := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ 3 / 4 * ε * M := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : (I.card : ℝ) ≤ k + 1 := by have : (I.card : ℝ) ≤ k := (by exact_mod_cast hIc); linarith
          have h2 : (2:ℝ) ^ k * I.card * (6 * η) ≤ 2 ^ k * (k + 1) * (6 * η) := by gcongr
          nlinarith
  have hfin : ‖((∑ m ∈ range M, ∏ i ∈ I, sw (x i m) : ℝ) : ℂ)‖ ≤ ε * M := by
    have := norm_add_le (((∑ m ∈ range M, ∏ i ∈ I, sw (x i m) : ℝ) : ℂ) - ∑ m ∈ range M, ∏ i ∈ I, T (x i m)) (∑ m ∈ range M, ∏ i ∈ I, T (x i m))
    rw [sub_add_cancel] at this
    linarith
  rw [Complex.norm_real] at hfin
  exact hfin

/-! ### polynomials have the difference property -/

open Polynomial in
lemma isPol_poly {A : Type} [CommRing A] (d : ℕ) : ∀ Q : Polynomial A, Q.natDegree ≤ d → IsPol d (Q.coeff d) (fun m : ℕ => Q.eval (m : A)) := by
  induction d with
  | zero =>
    intro Q hQ m
    have : Q = C (Q.coeff 0) := eq_C_of_natDegree_le_zero hQ
    conv_lhs => rw [this]
    simp
  | succ d ih =>
    intro Q hQ h
    have hc1 : (hasseDeriv (d + 1) Q).eval (h : A) = Q.coeff (d + 1) := by
      have hd : (hasseDeriv (d + 1) Q).natDegree < 1 := by have := natDegree_hasseDeriv_le Q (d + 1); omega
      rw [eval_eq_sum_range' hd, sum_range_one, hasseDeriv_coeff]; simp
    have hc0 : (hasseDeriv d Q).eval (h : A) = Q.coeff d + ((d + 1 : ℕ) : A) * Q.coeff (d + 1) * h := by
      have hd : (hasseDeriv d Q).natDegree < 2 := by have := natDegree_hasseDeriv_le Q d; omega
      rw [eval_eq_sum_range' hd, sum_range_succ, sum_range_one, hasseDeriv_coeff, hasseDeriv_coeff]
      simp [add_comm 1 d, Nat.choose_succ_self_right]
    set R := taylor (h : A) Q - Q with hR
    have hRd : R.natDegree ≤ d := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hR, coeff_sub, taylor_coeff]
      rcases Nat.eq_or_lt_of_le hN with h1 | h1
      · rw [← h1, hc1, sub_self]
      · have hz : Q.coeff N = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        have : hasseDeriv N Q = 0 := hasseDeriv_eq_zero_of_lt_natDegree Q N (by omega)
        rw [this, hz]; simp
    have hRc : R.coeff d = ((d:A) + 1) * Q.coeff (d + 1) * h := by
      rw [hR, coeff_sub, taylor_coeff, hc0]; push_cast; ring
    have := ih R hRd
    rw [hRc] at this
    have e : (fun m : ℕ => Q.eval ((m + h : ℕ) : A) - Q.eval (m : A)) = fun m : ℕ => R.eval (m : A) := by
      funext m
      rw [hR, eval_sub, taylor_eval]; push_cast; rfl
    change IsPol d _ (fun m : ℕ => Q.eval ((m + h : ℕ) : A) - Q.eval (m : A))
    rw [e]; exact this

/-! ### residues of polynomials avoid short arcs -/

lemma diam_card (S : Finset ℕ) (B : ℝ) (hB : 0 ≤ B) (h : ∀ x ∈ S, ∀ y ∈ S, |(x:ℝ) - y| ≤ B) : (S.card : ℝ) ≤ B + 1 := by
  rcases S.eq_empty_or_nonempty with h0 | hne
  · rw [h0]; simp; linarith
  set a := S.min' hne with ha
  have hsub : S ⊆ Icc a (a + ⌊B⌋₊) := by
    intro x hx
    have h1 := S.min'_le x hx
    have h2 := h x hx a (S.min'_mem hne)
    rw [← ha] at h1
    have h3 : (a:ℝ) ≤ x := by exact_mod_cast h1
    rw [abs_of_nonneg (by linarith)] at h2
    have h4 : x - a ≤ ⌊B⌋₊ := by
      refine Nat.le_floor ?_
      rw [Nat.cast_sub h1]; exact h2
    rw [mem_Icc]; omega
  have h1 := card_le_card hsub
  rw [Nat.card_Icc] at h1
  have h2 : (S.card : ℝ) ≤ ((⌊B⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : S.card ≤ ⌊B⌋₊ + 1)
  push_cast at h2
  have := Nat.floor_le hB
  linarith

open Classical in
noncomputable def Arc (P : ℕ → ℤ) (v : ℤ) (η : ℝ) (L : ℕ) : Finset ℕ := (range L).filter (fun c => (((P c + v) % (L:ℤ) : ℤ) : ℝ) < η * L)

lemma polZ_one {α : ℤ} {f : ℕ → ℤ} (h : IsPol 1 α f) (m : ℕ) : f m = α * m + f 0 := by
  have := h m 0
  simp only [zero_add] at this
  push_cast at this
  linarith

lemma arc_lin (α : ℤ) (hα : α ≠ 0) (P : ℕ → ℤ) (hP : IsPol 1 α P) (δ : ℝ) (hδ : 0 < δ) : ∃ η : ℝ, 0 < η ∧ ∃ L0 : ℕ, ∀ L ≥ L0, ∀ v : ℤ, ((Arc P v η L).card : ℝ) ≤ δ * L := by
  classical
  set a : ℝ := |(α:ℝ)| + 2 with ha
  have ha0 : 0 < a := by rw [ha]; positivity
  have hα1 : (1:ℝ) ≤ |(α:ℝ)| := by exact_mod_cast Int.one_le_abs hα
  refine ⟨δ / (2 * a), by positivity, ⌈2 * a / δ⌉₊ + 1, fun L hL v => ?_⟩
  have hLr : 2 * a / δ ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 * a / δ⌉₊ ≤ L))
  rw [div_le_iff₀ hδ] at hLr
  have hL0 : 0 < L := by omega
  have hLz : (0:ℤ) < L := by exact_mod_cast hL0
  have hLp : (0:ℝ) < L := by exact_mod_cast hL0
  set η := δ / (2 * a) with hη
  have hη0 : 0 < η := by rw [hη]; positivity
  set w : ℤ := P 0 + v with hw
  have hval : ∀ c, P c + v = α * c + w := fun c => by rw [polZ_one hP c]; ring
  set zf : ℕ → ℤ := fun c => (α * c + w) / (L:ℤ) with hzf
  -- each quotient class is short
  have hfib : ∀ z ∈ (Arc P v η L).image zf, (((Arc P v η L).filter (fun c => zf c = z)).card : ℝ) ≤ η * L + 1 := by
    intro z _
    refine diam_card _ (η * L) (by positivity) ?_
    intro x hx y hy
    rw [mem_filter, Arc, mem_filter] at hx hy
    have ex1 := Int.emod_add_mul_ediv (α * x + w) L
    have ey1 := Int.emod_add_mul_ediv (α * y + w) L
    have hx2 := hx.1.2
    have hy2 := hy.1.2
    rw [hval] at hx2 hy2
    have hx0 := Int.emod_nonneg (α * x + w) hLz.ne'
    have hy0 := Int.emod_nonneg (α * y + w) hLz.ne'
    have hxz : (α * x + w) / (L:ℤ) = z := hx.2
    have hyz : (α * y + w) / (L:ℤ) = z := hy.2
    rw [hxz] at ex1
    rw [hyz] at ey1
    set rx := (α * x + w) % (L:ℤ)
    set ry := (α * y + w) % (L:ℤ)
    have hd : α * ((x:ℤ) - y) = rx - ry := by linarith
    have hdr : (α:ℝ) * ((x:ℝ) - y) = (rx:ℝ) - ry := by exact_mod_cast hd
    have hrx : (0:ℝ) ≤ rx := by exact_mod_cast hx0
    have hry : (0:ℝ) ≤ ry := by exact_mod_cast hy0
    have h1 : |(α:ℝ)| * |(x:ℝ) - y| ≤ η * L := by
      rw [← abs_mul, hdr, abs_le]; constructor <;> linarith
    have h2 := abs_nonneg ((x:ℝ) - y)
    nlinarith
  -- few quotients
  have hquot : (((Arc P v η L).image zf).card : ℝ) ≤ a := by
    have hsub : (Arc P v η L).image zf ⊆ Icc ((min 0 (α * L) + w) / (L:ℤ)) ((max 0 (α * L) + w) / (L:ℤ)) := by
      intro z hz
      rw [mem_image] at hz
      obtain ⟨c, hc, rfl⟩ := hz
      rw [Arc, mem_filter, mem_range] at hc
      have hcL : (c:ℤ) ≤ L := by exact_mod_cast hc.1.le
      have hc0 : (0:ℤ) ≤ c := by positivity
      have b1 : min 0 (α * L) ≤ α * c := by
        rcases le_total 0 α with h | h
        · exact (min_le_left _ _).trans (by positivity)
        · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hcL h)
      have b2 : α * c ≤ max 0 (α * L) := by
        rcases le_total 0 α with h | h
        · exact (mul_le_mul_of_nonneg_left hcL h).trans (le_max_right _ _)
        · exact (mul_nonpos_of_nonpos_of_nonneg h hc0).trans (le_max_left _ _)
      rw [mem_Icc]
      exact ⟨Int.ediv_le_ediv hLz (by linarith), Int.ediv_le_ediv hLz (by linarith)⟩
    have h1 := card_le_card hsub
    rw [Int.card_Icc] at h1
    have h2 : (max 0 (α * L) + w) / (L:ℤ) - (min 0 (α * L) + w) / (L:ℤ) ≤ |α| := by
      rcases le_total 0 α with h | h
      · have e1 : max 0 (α * (L:ℤ)) = α * L := max_eq_right (by positivity)
        have e2 : min 0 (α * (L:ℤ)) = 0 := min_eq_left (by positivity)
        rw [e1, e2, zero_add, add_comm (α * (L:ℤ)) w, Int.add_mul_ediv_right _ _ hLz.ne', abs_of_nonneg h]; linarith
      · have hneg : α * (L:ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hLz.le
        have e1 : max 0 (α * (L:ℤ)) = 0 := max_eq_left hneg
        have e2 : min 0 (α * (L:ℤ)) = α * L := min_eq_right hneg
        rw [e1, e2, zero_add, add_comm (α * (L:ℤ)) w, Int.add_mul_ediv_right _ _ hLz.ne', abs_of_nonpos h]; linarith
    have h3 : (((Arc P v η L).image zf).card : ℤ) ≤ |α| + 1 := by
      have : (((max 0 (α * L) + w) / (L:ℤ) + 1 - (min 0 (α * L) + w) / (L:ℤ)).toNat : ℤ) ≤ |α| + 1 := by
        have := abs_nonneg α; omega
      have h4 : (((Arc P v η L).image zf).card : ℤ) ≤ (((max 0 (α * L) + w) / (L:ℤ) + 1 - (min 0 (α * L) + w) / (L:ℤ)).toNat : ℤ) := by exact_mod_cast h1
      linarith
    have h5 : (((Arc P v η L).image zf).card : ℝ) ≤ |(α:ℝ)| + 1 := by exact_mod_cast h3
    rw [ha]; linarith
  have hcard : ((Arc P v η L).card : ℝ) = ∑ z ∈ (Arc P v η L).image zf, (((Arc P v η L).filter (fun c => zf c = z)).card : ℝ) := by
    rw [card_eq_sum_card_image zf (Arc P v η L)]; push_cast; rfl
  rw [hcard]
  calc _ ≤ ∑ z ∈ (Arc P v η L).image zf, (η * L + 1) := sum_le_sum hfib
    _ = (((Arc P v η L).image zf).card : ℝ) * (η * L + 1) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ a * (η * L + 1) := mul_le_mul_of_nonneg_right hquot (by positivity)
    _ = δ / 2 * L + a := by rw [hη]; field_simp
    _ ≤ δ * L := by linarith

/-- The general statement, by differencing. -/
theorem arc (d : ℕ) : ∀ (α : ℤ) (P : ℕ → ℤ), α ≠ 0 → IsPol (d + 1) α P → ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ L0 : ℕ, ∀ L ≥ L0, ∀ v : ℤ, ((Arc P v η L).card : ℝ) ≤ δ * L := by
  classical
  induction d with
  | zero => intro α P hα hP δ hδ; exact arc_lin α hα P hP δ hδ
  | succ d ih =>
    intro α P hα hP δ hδ
    obtain ⟨J, hJ⟩ : ∃ J : ℕ, 4 / δ + 1 ≤ J := exists_nat_ge _
    have hJ1 : (1:ℝ) ≤ J := by have : 0 < 4 / δ := by positivity
                               linarith
    have hJn : 1 ≤ J := by exact_mod_cast hJ1
    have hJδ : 4 ≤ δ * J := by
      have : 4 / δ ≤ J := by linarith
      rw [div_le_iff₀ hδ] at this; linarith
    set δ' : ℝ := δ / (4 * J) with hδ'
    have hδ'0 : 0 < δ' := by rw [hδ']; positivity
    have hex : ∀ h ∈ Icc 1 J, ∃ η : ℝ, 0 < η ∧ ∃ L0 : ℕ, ∀ L ≥ L0, ∀ v : ℤ, ((Arc (fun m => P (m + h) - P m) v η L).card : ℝ) ≤ δ' * L := by
      intro h hh
      rw [mem_Icc] at hh
      have hne : (((d + 1 : ℕ) : ℤ) + 1) * α * (h : ℤ) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (by positivity) hα) ?_
        exact_mod_cast (by omega : h ≠ 0)
      exact ih _ _ hne (hP h) δ' hδ'0
    choose! ηf hη0 Lf hLf using hex
    have hne1 : (Icc 1 J).Nonempty := ⟨1, mem_Icc.2 ⟨le_rfl, hJn⟩⟩
    set η : ℝ := (Icc 1 J).inf' hne1 ηf / 3 with hη
    have hηpos : 0 < η := by
      rw [hη]
      refine div_pos ?_ (by norm_num)
      exact (Finset.lt_inf'_iff hne1).2 hη0
    have hηle : ∀ h ∈ Icc 1 J, 3 * η ≤ ηf h := by
      intro h hh
      rw [hη]
      have := Finset.inf'_le ηf hh
      linarith
    refine ⟨η, hηpos, (Icc 1 J).sup Lf + ⌈4 / η⌉₊ + ⌈16 / δ⌉₊ + 1, fun L hL v => ?_⟩
    have hLsup : ∀ h ∈ Icc 1 J, Lf h ≤ L := fun h hh => (Finset.le_sup (f := Lf) hh).trans (by omega)
    have hLη : 4 ≤ η * L := by
      have : (4 / η : ℝ) ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈4 / η⌉₊ ≤ L))
      rw [div_le_iff₀ hηpos] at this; linarith
    have hLδ : 16 ≤ δ * L := by
      have : (16 / δ : ℝ) ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈16 / δ⌉₊ ≤ L))
      rw [div_le_iff₀ hδ] at this; linarith
    have hLp : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    have hLz : (0:ℤ) < L := by exact_mod_cast (by omega : 0 < L)
    set B := Arc P v η L with hB
    -- isolated elements
    set Iso := B.filter (fun c => ∀ h ∈ Icc 1 J, c + h ∉ B) with hIso
    have hIsoc : (Iso.card : ℝ) ≤ L / J + 1 := by
      have : Iso.card ≤ (range (L / J + 1)).card := by
        refine card_le_card_of_injOn (fun c => c / J) ?_ ?_
        · intro c hc
          rw [mem_coe, hIso, mem_filter, hB, Arc, mem_filter, mem_range] at hc
          rw [mem_coe, mem_range]
          have := Nat.div_le_div_right (c := J) hc.1.1.le
          simp only; omega
        · intro x hx y hy hxy
          simp only at hxy
          rw [mem_coe, hIso, mem_filter] at hx hy
          by_contra hne
          have key : ∀ x y : ℕ, x ∈ B → y ∈ B → x / J = y / J → x < y → (∀ h ∈ Icc 1 J, x + h ∉ B) → False := by
            intro x y _ hy hxy hlt hi
            have h1 : y - x ≤ J := by
              have a1 := Nat.lt_div_mul_add (a := y) (b := J) hJn
              have a2 := Nat.div_mul_le_self x J
              rw [← hxy] at a1; omega
            refine hi (y - x) (mem_Icc.2 ⟨by omega, h1⟩) ?_
            rw [show x + (y - x) = y by omega]; exact hy
          rcases lt_or_gt_of_ne hne with h | h
          · exact key x y hx.1 hy.1 hxy h hx.2
          · exact key y x hy.1 hx.1 hxy.symm h hy.2
      rw [card_range] at this
      have h1 : (Iso.card : ℝ) ≤ ((L / J + 1 : ℕ) : ℝ) := by exact_mod_cast this
      have h2 : ((L / J : ℕ) : ℝ) ≤ L / J := Nat.cast_div_le
      push_cast at h1; linarith
    -- the others
    have hrest : ((B.filter (fun c => ¬ ∀ h ∈ Icc 1 J, c + h ∉ B)).card : ℝ) ≤ J * (δ' * L) := by
      have hsub : B.filter (fun c => ¬ ∀ h ∈ Icc 1 J, c + h ∉ B) ⊆ (Icc 1 J).biUnion (fun h => Arc (fun m => P (m + h) - P m) ⌈η * L⌉ (ηf h) L) := by
        intro c hc
        rw [mem_filter] at hc
        push Not at hc
        obtain ⟨hcB, h, hh, hch⟩ := hc
        rw [mem_biUnion]
        refine ⟨h, hh, ?_⟩
        rw [hB, Arc, mem_filter] at hcB hch
        rw [Arc, mem_filter]
        refine ⟨hcB.1, ?_⟩
        have r0 := Int.emod_nonneg (P c + v) hLz.ne'
        have s0 := Int.emod_nonneg (P (c + h) + v) hLz.ne'
        have e1 := Int.emod_add_mul_ediv (P c + v) L
        have e2 := Int.emod_add_mul_ediv (P (c + h) + v) L
        set r := (P c + v) % (L:ℤ) with hr
        set t := (P (c + h) + v) % (L:ℤ) with ht
        set z1 := (P c + v) / (L:ℤ)
        set z2 := (P (c + h) + v) / (L:ℤ)
        have e3 : P (c + h) - P c + ⌈η * L⌉ = (t - r + ⌈η * L⌉) + L * (z2 - z1) := by linear_combination e1 - e2
        have hrr : (r:ℝ) < η * L := hcB.2
        have htr : (t:ℝ) < η * L := hch.2
        have hce : η * L ≤ (⌈η * (L:ℝ)⌉ : ℝ) := Int.le_ceil _
        have hcu : (⌈η * (L:ℝ)⌉ : ℝ) < η * L + 1 := Int.ceil_lt_add_one _
        have hr0 : (0:ℝ) ≤ r := by exact_mod_cast r0
        have ht0 : (0:ℝ) ≤ t := by exact_mod_cast s0
        have hnn : (0:ℤ) ≤ t - r + ⌈η * (L:ℝ)⌉ := by
          have : (0:ℝ) ≤ (t:ℝ) - r + (⌈η * (L:ℝ)⌉ : ℝ) := by linarith
          exact_mod_cast this
        rw [e3, Int.add_mul_emod_self_left]
        have hle : (t - r + ⌈η * (L:ℝ)⌉) % (L:ℤ) ≤ t - r + ⌈η * (L:ℝ)⌉ := by
          have q1 := Int.emod_add_mul_ediv (t - r + ⌈η * (L:ℝ)⌉) L
          have q2 := Int.ediv_nonneg hnn hLz.le
          have q3 := mul_nonneg hLz.le q2
          linarith
        have hlr : (((t - r + ⌈η * (L:ℝ)⌉) % (L:ℤ) : ℤ) : ℝ) ≤ (t:ℝ) - r + (⌈η * (L:ℝ)⌉ : ℝ) := by exact_mod_cast hle
        have h3 := mul_le_mul_of_nonneg_right (hηle h hh) hLp.le
        linarith
      have h1 := (card_le_card hsub).trans card_biUnion_le
      have h2 : ((B.filter (fun c => ¬ ∀ h ∈ Icc 1 J, c + h ∉ B)).card : ℝ) ≤ ∑ h ∈ Icc 1 J, ((Arc (fun m => P (m + h) - P m) ⌈η * L⌉ (ηf h) L).card : ℝ) := by exact_mod_cast h1
      refine h2.trans ?_
      calc _ ≤ ∑ h ∈ Icc 1 J, δ' * L := sum_le_sum fun h hh => hLf h hh L (hLsup h hh) _
        _ = _ := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
    have hsplit : (B.card : ℝ) = (Iso.card : ℝ) + ((B.filter (fun c => ¬ ∀ h ∈ Icc 1 J, c + h ∉ B)).card : ℝ) := by
      rw [hIso]
      exact_mod_cast (card_filter_add_card_filter_not (s := B) (fun c => ∀ h ∈ Icc 1 J, c + h ∉ B)).symm
    have hJpos : (0:ℝ) < J := by linarith
    have h5 : (L:ℝ) / J ≤ δ / 4 * L := by
      rw [div_le_iff₀ hJpos]; nlinarith
    have h6 : (J:ℝ) * (δ' * L) = δ / 4 * L := by rw [hδ']; field_simp
    linarith

/-! ### the Champernowne digits -/

open OMA.S_mo_501598 (binDigits champ comp)

def AA (L : ℕ) : ℕ := 1 + ∑ l ∈ range L, l * 2 ^ (l - 1)

lemma AA_succ (L : ℕ) : AA (L + 1) = AA L + L * 2 ^ (L - 1) := by unfold AA; rw [sum_range_succ]; ring
lemma AA_closed (L : ℕ) : AA (L + 2) = L * 2 ^ (L + 1) + 2 := by
  induction L with
  | zero => simp [AA, sum_range_succ]
  | succ L ih => rw [AA_succ, ih, show L + 2 - 1 = L + 1 by omega]; ring
lemma AA_mono : Monotone AA := monotone_nat_of_le_succ fun L => by rw [AA_succ]; exact Nat.le_add_right _ _
lemma AA_lower (L : ℕ) (hL : 3 ≤ L) : 2 ^ (L - 1) ≤ AA L := by
  obtain ⟨j, rfl⟩ : ∃ j, L = j + 1 + 2 := ⟨L - 3, by omega⟩
  rw [AA_closed, show j + 1 + 2 - 1 = j + 1 + 1 by omega]
  nlinarith [Nat.zero_le (j * 2 ^ (j + 1 + 1))]
lemma AA_double (L : ℕ) (hL : 2 ≤ L) : 2 * AA L ≤ AA (L + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, L = j + 2 := ⟨L - 2, by omega⟩
  rw [show j + 2 + 1 = j + 1 + 2 by ring, AA_closed, AA_closed]
  have : 2 ≤ 2 ^ (j + 1 + 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e : 2 ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := by ring
  nlinarith
lemma AA_pow (L j : ℕ) (hL : 2 ≤ L) : 2 ^ j * AA L ≤ AA (L + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := AA_double (L + j) (by omega)
    rw [← add_assoc]
    calc 2 ^ (j + 1) * AA L = 2 * (2 ^ j * AA L) := by ring
      _ ≤ 2 * AA (L + j) := Nat.mul_le_mul_left _ ih
      _ ≤ _ := this

def FF (m : ℕ) : List ℕ := (List.range m).flatMap binDigits
lemma FF_succ (m : ℕ) : FF (m + 1) = FF m ++ binDigits m := by
  unfold FF; rw [List.range_succ, List.flatMap_append]; simp
lemma FF_pre (m j : ℕ) : ∃ R, FF (m + j) = FF m ++ R := by
  induction j with
  | zero => exact ⟨[], by simp⟩
  | succ j ih => obtain ⟨R, hR⟩ := ih; exact ⟨R ++ binDigits (m + j), by rw [← add_assoc, FF_succ, hR, List.append_assoc]⟩
lemma binDigits_len (L q : ℕ) (hL : 1 ≤ L) (hq : q < 2 ^ (L - 1)) : (binDigits (2 ^ (L - 1) + q)).length = L := by
  have hp : 0 < 2 ^ (L - 1) := by positivity
  unfold binDigits
  rw [if_neg (by omega), List.length_reverse]
  have h1 : (Nat.digits 2 (2 ^ (L - 1) + q)).length ≤ L := by
    rw [Nat.digits_length_le_iff (by norm_num)]
    have : 2 ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have h2 : L - 1 < (Nat.digits 2 (2 ^ (L - 1) + q)).length := by
    rw [Nat.lt_digits_length_iff (by norm_num)]; omega
  omega
lemma binDigits_pos (m : ℕ) : 1 ≤ (binDigits m).length := by
  unfold binDigits
  split_ifs with h
  · simp
  · rw [List.length_reverse, Nat.one_le_iff_ne_zero, Ne, List.length_eq_zero_iff, Nat.digits_eq_nil_iff_eq_zero]; exact h
lemma FF_len_ge (m : ℕ) : m ≤ (FF m).length := by
  induction m with
  | zero => simp
  | succ m ih => rw [FF_succ, List.length_append]; have := binDigits_pos m; omega
lemma FF_len_block (L : ℕ) (hL : 1 ≤ L) (h : (FF (2 ^ (L - 1))).length = AA L) (q : ℕ) (hq : q ≤ 2 ^ (L - 1)) : (FF (2 ^ (L - 1) + q)).length = AA L + L * q := by
  induction q with
  | zero => simpa using h
  | succ q ih =>
    rw [← add_assoc, FF_succ, List.length_append, ih (by omega), binDigits_len L q hL (by omega)]; ring
lemma FF_len (L : ℕ) (hL : 1 ≤ L) : (FF (2 ^ (L - 1))).length = AA L := by
  induction L, hL using Nat.le_induction with
  | base => simp [FF, AA, binDigits]
  | succ L hL ih =>
    have := FF_len_block L hL ih (2 ^ (L - 1)) le_rfl
    rw [AA_succ, ← this]
    congr 2
    rw [← two_mul, ← pow_succ']; congr 1; omega

lemma champ_eq (L q r : ℕ) (hL : 1 ≤ L) (hq : q < 2 ^ (L - 1)) (hr : r < L) :
    champ (AA L + L * q + r) = (2 ^ (L - 1) + q) / 2 ^ (L - 1 - r) % 2 := by
  set m := 2 ^ (L - 1) + q with hm
  have hp : 0 < 2 ^ (L - 1) := by positivity
  have hlen := FF_len_block L hL (FF_len L hL) q hq.le
  rw [← hm] at hlen
  have hb := binDigits_len L q hL hq
  rw [← hm] at hb
  have hmn : m ≤ AA L + L * q + r := by have := FF_len_ge m; omega
  obtain ⟨R, hR⟩ := FF_pre (m + 1) (AA L + L * q + r - m)
  rw [show m + 1 + (AA L + L * q + r - m) = AA L + L * q + r + 1 by omega, FF_succ m] at hR
  unfold champ
  change (FF (AA L + L * q + r + 1)).getD (AA L + L * q + r) 0 = _
  rw [hR, ← hlen, List.append_assoc, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left, List.getD_append _ _ _ _ (by omega)]
  unfold binDigits
  rw [if_neg (by omega)]
  have hl : (Nat.digits 2 m).length = L := by
    have := hb; unfold binDigits at this; rwa [if_neg (by omega), List.length_reverse] at this
  rw [List.getD_reverse _ (by omega), hl, Nat.getD_digits _ _ (by norm_num)]

noncomputable def sg (b : ℕ) : ℝ := 1 - 2 * b

lemma sw_bit (X e : ℕ) : sg (X / 2 ^ e % 2) = sw ((X:ℝ) / 2 ^ (e + 1)) := by
  have h1 : Int.fract ((X:ℝ) / 2 ^ (e + 1)) = ((X % 2 ^ (e + 1) : ℕ) : ℝ) / 2 ^ (e + 1) := by
    have := Int.fract_div_natCast_eq_div_natCast_mod (k := ℝ) (m := X) (n := 2 ^ (e + 1))
    push_cast at this ⊢; exact this
  have h2 := Nat.mod_pow_succ (b := 2) (k := e) (x := X)
  have hp : 0 < 2 ^ e := by positivity
  have hlt := Nat.mod_lt X hp
  have hpr : (0:ℝ) < 2 ^ e := by positivity
  unfold sw sg
  have hc : (Int.fract ((X:ℝ) / 2 ^ (e + 1)) < 1/2) ↔ X % 2 ^ (e + 1) < 2 ^ e := by
    rw [h1, div_lt_iff₀ (by positivity), show (1/2:ℝ) * 2 ^ (e + 1) = 2 ^ e by rw [pow_succ]; ring]
    rw [show (2:ℝ) ^ e = ((2 ^ e : ℕ) : ℝ) by push_cast; rfl, Nat.cast_lt]
  simp only [hc]
  rcases Nat.mod_two_eq_zero_or_one (X / 2 ^ e) with h | h
  · rw [h, if_pos (by rw [h2, h]; omega)]; simp
  · rw [h, if_neg (by rw [h2, h]; omega)]; norm_num

/-- Values in the block of `L`-bit numbers. -/
lemma block_val (L t : ℕ) (hL : 1 ≤ L) (h1 : AA L ≤ t) (h2 : t < AA (L + 1)) :
    sg (champ t) = sw (((2 ^ (L - 1) + (t - AA L) / L : ℕ) : ℝ) / 2 ^ (L - 1 - (t - AA L) % L + 1)) := by
  rw [← sw_bit]
  congr 1
  rw [AA_succ] at h2
  have hr := Nat.mod_lt (t - AA L) hL
  have hq : (t - AA L) / L < 2 ^ (L - 1) := by rw [Nat.div_lt_iff_lt_mul hL]; rw [mul_comm]; omega
  rw [← champ_eq L _ _ hL hq hr]
  congr 1
  have := Nat.div_add_mod (t - AA L) L
  omega

lemma bd_le (m x : ℕ) (hm : x ∈ binDigits m) : x ≤ 1 := by
  unfold binDigits at hm
  split_ifs at hm
  · simp at hm; omega
  · rw [List.mem_reverse] at hm
    have := Nat.digits_lt_base (by norm_num) hm; omega

lemma champ_le (t : ℕ) : champ t ≤ 1 := by
  unfold champ
  by_cases hlt : t < (((List.range (t + 1)).flatMap binDigits)).length
  · rw [List.getD_eq_getElem _ _ hlt]
    have hmem := List.getElem_mem hlt
    rw [List.mem_flatMap] at hmem
    obtain ⟨m, _, hm⟩ := hmem
    exact bd_le m _ hm
  · rw [List.getD_eq_default _ _ (by omega)]; omega

lemma sg_champ_abs (t : ℕ) : |sg (champ t)| ≤ 1 := by
  have h := champ_le t
  unfold sg
  interval_cases hc : champ t <;> norm_num

/-! ### sums along residue classes -/

lemma sig_upper (I : Finset ℕ) (h : ℕ → ℤ) (H k L : ℕ) (r : ℕ → ℕ) (Z : ℝ) (hZ : 0 < Z) (hI : I.card ≤ k) (hh : ∀ i, |h i| ≤ H)
    (hr : ∀ i ∈ I, Z * 2 ^ r i ≤ 2 ^ L) : |∑ i ∈ I, (h i : ℝ) * ((2:ℝ) ^ r i / 2 ^ L)| ≤ k * H / Z := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ i ∈ I, (H / Z : ℝ) := by
        refine sum_le_sum fun i hi => ?_
        rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (2:ℝ) ^ r i / 2 ^ L)]
        have h1 : |(h i : ℝ)| ≤ H := by exact_mod_cast hh i
        have h2 : (2:ℝ) ^ r i / 2 ^ L ≤ 1 / Z := by
          rw [div_le_div_iff₀ (by positivity) hZ]; have := hr i hi; linarith
        calc _ ≤ (H:ℝ) * (1 / Z) := mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = _ := by ring
    _ = I.card * (H / Z) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ k * (H / Z) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hI
    _ = _ := by ring

lemma sig_lower (I : Finset ℕ) (h : ℕ → ℤ) (H k L : ℕ) (r : ℕ → ℕ) (Z : ℝ) (hZ : 1 < Z) (hI : I.card ≤ k) (hh : ∀ i, |h i| ≤ H)
    (hne : ∃ i ∈ I, h i ≠ 0) (hr : ∀ i ∈ I, Z ≤ 2 ^ r i) (hgap : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Z * 2 ^ r i ≤ 2 ^ r j ∨ Z * 2 ^ r j ≤ 2 ^ r i)
    (hsm : (k * H / Z : ℝ) ≤ 1 / 2) : Z / (2 * 2 ^ L) ≤ |∑ i ∈ I, (h i : ℝ) * ((2:ℝ) ^ r i / 2 ^ L)| := by
  classical
  have hZ0 : 0 < Z := by linarith
  obtain ⟨i1, hi1, hi1'⟩ := hne
  obtain ⟨s, hs, hmax⟩ := exists_max_image (I.filter (fun i => h i ≠ 0)) r ⟨i1, mem_filter.2 ⟨hi1, hi1'⟩⟩
  rw [mem_filter] at hs
  have e : ∑ i ∈ I, (h i : ℝ) * ((2:ℝ) ^ r i / 2 ^ L) = (∑ i ∈ I, (h i : ℝ) * (2:ℝ) ^ r i) / 2 ^ L := by
    rw [sum_div]; exact sum_congr rfl fun i _ => by ring
  rw [e, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 ^ L), ← add_sum_erase _ _ hs.1]
  have hrest : |∑ i ∈ I.erase s, (h i : ℝ) * (2:ℝ) ^ r i| ≤ 1 / 2 * 2 ^ r s := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ i ∈ I.erase s, (H / Z * 2 ^ r s : ℝ) := by
          refine sum_le_sum fun i hi => ?_
          rw [mem_erase] at hi
          by_cases h0 : h i = 0
          · rw [h0]; simp; positivity
          · have hle := hmax i (mem_filter.2 ⟨hi.2, h0⟩)
            have hpw : (2:ℝ) ^ r i ≤ 2 ^ r s := pow_le_pow_right₀ (by norm_num) hle
            have hz : Z * 2 ^ r i ≤ 2 ^ r s := by
              rcases hgap i hi.2 s hs.1 hi.1 with g | g
              · exact g
              · exfalso
                have : (0:ℝ) < 2 ^ r s := by positivity
                nlinarith
            rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (2:ℝ) ^ r i)]
            have h1 : |(h i : ℝ)| ≤ H := by exact_mod_cast hh i
            calc _ ≤ (H:ℝ) * (2 ^ r s / Z) := mul_le_mul h1 (by rw [le_div_iff₀ hZ0]; linarith) (by positivity) (by positivity)
              _ = _ := by ring
      _ = (I.erase s).card * (H / Z * 2 ^ r s) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ k * (H / Z * 2 ^ r s) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (card_le_card (erase_subset _ _)).trans hI
      _ = k * H / Z * 2 ^ r s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsm (by positivity)
  have hmain : (2:ℝ) ^ r s ≤ |(h s : ℝ) * 2 ^ r s| := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (2:ℝ) ^ r s)]
    have : (1:ℝ) ≤ |(h s : ℝ)| := by exact_mod_cast Int.one_le_abs hs.2
    exact le_mul_of_one_le_left (by positivity) this
  have htri : |(h s : ℝ) * 2 ^ r s| ≤ |(h s : ℝ) * 2 ^ r s + ∑ i ∈ I.erase s, (h i : ℝ) * (2:ℝ) ^ r i| + |∑ i ∈ I.erase s, (h i : ℝ) * (2:ℝ) ^ r i| := by
    have := abs_sub ((h s : ℝ) * 2 ^ r s + ∑ i ∈ I.erase s, (h i : ℝ) * (2:ℝ) ^ r i) (∑ i ∈ I.erase s, (h i : ℝ) * (2:ℝ) ^ r i)
    rwa [add_sub_cancel_right] at this
  have hzr := hr s hs.1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hp : (0:ℝ) < 2 ^ L := by positivity
  have : Z ≤ 2 * |(h s : ℝ) * 2 ^ r s + ∑ i ∈ I.erase s, (h i : ℝ) * (2:ℝ) ^ r i| := by linarith
  nlinarith

lemma block_val' (L v r : ℕ) (hL : 1 ≤ L) (h1 : AA L ≤ v) (h2 : v < AA (L + 1)) (hr : (v - AA L) % L = r) :
    sg (champ v) = sw ((2 ^ (L - 1) + ((v:ℝ) - AA L - r) / L) * ((2:ℝ) ^ r / 2 ^ L)) := by
  rw [block_val L v hL h1 h2, hr]
  congr 1
  have hrL : r < L := hr ▸ Nat.mod_lt _ hL
  have hd := Nat.div_add_mod (v - AA L) L
  rw [hr] at hd
  have hdr : (L:ℝ) * (((v - AA L) / L : ℕ) : ℝ) + r = (v:ℝ) - AA L := by
    rw [← Nat.cast_sub h1]; exact_mod_cast hd
  have hLr : (0:ℝ) < L := by exact_mod_cast hL
  have e1 : ((v:ℝ) - AA L - r) / L = (((v - AA L) / L : ℕ) : ℝ) := by
    rw [← hdr]; field_simp; ring
  rw [e1]
  push_cast
  have e2 : (2:ℝ) ^ L = 2 ^ (L - 1 - r + 1) * 2 ^ r := by rw [← pow_add]; congr 1; omega
  rw [e2, div_eq_mul_inv]
  congr 1
  field_simp

open Polynomial in
lemma residue (p : Polynomial ℕ) (L x y r v : ℕ) (hL : 1 ≤ L) (hv : v = p.eval (L * x + y)) (h1 : AA L ≤ v)
    (hr : (r:ℤ) = ((p.eval y : ℕ) - (AA L : ℤ)) % L) : (v - AA L) % L = r := by
  have hz : ((L:ℤ)) ∣ ((v:ℤ) - (p.eval y : ℕ)) := by
    have h := Polynomial.sub_dvd_eval_sub ((L * x + y : ℕ) : ℤ) (y : ℤ) (p.map (Nat.castRingHom ℤ))
    rw [eval_natCast_map, eval_natCast_map] at h
    simp only [Nat.cast_id] at h
    rw [← hv] at h
    refine dvd_trans ?_ h
    push_cast; exact ⟨x, by ring⟩
  have : (((v - AA L) % L : ℕ) : ℤ) = r := by
    rw [hr]; push_cast [Nat.cast_sub h1]
    obtain ⟨w, hw⟩ := hz
    rw [show (v:ℤ) - AA L = ((p.eval y : ℕ) - (AA L : ℤ)) + L * w by linear_combination hw, Int.add_mul_emod_self_left]
  exact_mod_cast this

open Polynomial in
lemma coeff_lin (p : Polynomial ℝ) (l b : ℝ) (hl : l ≠ 0) : (p.comp (C l * X + C b)).coeff p.natDegree = p.leadingCoeff * l ^ p.natDegree := by
  have h1 : (C l * X + C b).natDegree = 1 := natDegree_linear hl
  have := coeff_comp_degree_mul_degree (p := p) (q := C l * X + C b) (by rw [h1]; norm_num)
  rw [h1, mul_one] at this
  rw [this, leadingCoeff_linear hl]

lemma ev_small (j : ℕ) (θ B : ℝ) (hθ : 1 < θ) (hB : 0 < B) : ∀ᶠ L : ℕ in atTop, (L:ℝ) ^ j / θ ^ L ≤ B :=
  (tendsto_pow_const_div_const_pow_of_one_lt j hθ).eventually_le_const hB

open Polynomial in
/-- The pure phase as a polynomial. -/
lemma phase_pol (p : Polynomial ℕ) (D : ℕ) (hp : p.natDegree = D + 1) (L : ℕ) (hL : 1 ≤ L) (I : Finset ℕ) (h : ℕ → ℤ) (r b : ℕ → ℕ) (A : ℝ) :
    IsPol (D + 1) (((p.leadingCoeff : ℕ) : ℝ) * (L:ℝ) ^ D * ∑ i ∈ I, (h i : ℝ) * ((2:ℝ) ^ r i / 2 ^ L))
      (fun m : ℕ => ∑ i ∈ I, (h i : ℝ) * ((2 ^ (L - 1) + (((p.eval (L * m + b i) : ℕ) : ℝ) - A - r i) / L) * ((2:ℝ) ^ r i / 2 ^ L))) := by
  set P : Polynomial ℝ := p.map (Nat.castRingHom ℝ) with hP
  have hLr : (L:ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  have hinj : Function.Injective (Nat.castRingHom ℝ) := Nat.cast_injective
  have hPd : P.natDegree = D + 1 := by rw [hP, natDegree_map_eq_of_injective hinj, hp]
  have hPl : P.leadingCoeff = ((p.leadingCoeff : ℕ) : ℝ) := by rw [hP, leadingCoeff_map_of_injective hinj]; rfl
  set w : ℕ → ℝ := fun i => (h i : ℝ) * ((2:ℝ) ^ r i / 2 ^ L) with hw
  set Q : Polynomial ℝ := ∑ i ∈ I, (C (w i / L) * P.comp (C (L:ℝ) * X + C (b i : ℝ)) + C (w i * (2 ^ (L - 1) + (-A - r i) / L))) with hQ
  have hdeg : Q.natDegree ≤ D + 1 := by
    rw [hQ]
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    refine natDegree_add_le_of_degree_le ?_ ?_
    · refine (natDegree_C_mul_le _ _).trans ?_
      refine natDegree_comp_le.trans ?_
      rw [natDegree_linear hLr, hPd, mul_one]
    · rw [natDegree_C]; omega
  have hcoef : Q.coeff (D + 1) = ((p.leadingCoeff : ℕ) : ℝ) * (L:ℝ) ^ D * ∑ i ∈ I, w i := by
    rw [hQ, finsetSum_coeff, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have h1 := coeff_lin P L (b i) hLr
    rw [hPd, hPl] at h1
    rw [coeff_add, coeff_C_mul, h1, coeff_C, if_neg (by omega)]
    field_simp
    try ring
  have := isPol_poly (D + 1) Q hdeg
  rw [hcoef] at this
  convert this using 2 with m
  rw [hQ, eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  have h2 : P.eval ((L:ℝ) * m + b i) = ((p.eval (L * m + b i) : ℕ) : ℝ) := by
    have := eval_natCast_map (Nat.castRingHom ℝ) p (L * m + b i)
    push_cast at this
    rw [hP, this]
  simp only [eval_add, eval_mul, eval_C, eval_comp, eval_X, h2, hw]
  field_simp
  try ring

lemma theta_pow (η : ℝ) (L n : ℕ) (h : η * L ≤ n) : ((2:ℝ) ^ η) ^ L ≤ 2 ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

lemma inner_gen (p : Polynomial ℕ) (D : ℕ) (hp : p.natDegree = D + 1) (k : ℕ) (Cp ε δ η : ℝ) (hC : 0 < Cp) (hε : 0 < ε) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ L0 : ℕ, 1 ≤ L0 ∧ ∀ L ≥ L0, ∀ (I : Finset ℕ) (c m0 M t : ℕ) (r : ℕ → ℕ), I.Nonempty → I ⊆ range k →
      (∀ i ∈ I, (r i : ℤ) = ((p.eval (c + i) : ℕ) - (AA L : ℤ)) % L) → (∀ i ∈ I, η * L ≤ r i) → (∀ i ∈ I, (r i : ℝ) ≤ L - η * L) →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → η * L ≤ |(r i : ℝ) - r j|) → δ * t ≤ L * M → (2:ℝ) ^ (L - 1) ≤ Cp * (t:ℝ) ^ (D + 1) →
      (∀ m < M, ∀ i ∈ I, AA L ≤ p.eval (L * (m0 + m) + c + i) ∧ p.eval (L * (m0 + m) + c + i) < AA (L + 1)) →
      |∑ m ∈ range M, ∏ i ∈ I, sg (champ (p.eval (L * (m0 + m) + c + i)))| ≤ ε * M := by
  obtain ⟨H, ε1, hε1, hprod⟩ := prod_sw k ε hε
  obtain ⟨K, hK, hU⟩ := U D ε1 hε1
  set a : ℝ := ((p.leadingCoeff : ℕ) : ℝ) with ha
  have ha0 : 0 < a := by
    rw [ha]
    have : p.leadingCoeff ≠ 0 := by rw [Ne, Polynomial.leadingCoeff_eq_zero]; rintro rfl; simp at hp
    exact_mod_cast Nat.pos_of_ne_zero this
  set θ : ℝ := (2:ℝ) ^ η with hθ
  have hθ1 : 1 < θ := Real.one_lt_rpow (by norm_num) hη
  have E1 := ev_small D θ (1 / (K * (a * (k * H + 1)))) hθ1 (by positivity)
  have E2 := ev_small 0 θ (1 / (2 * (k * H + 1))) hθ1 (by positivity)
  have E3 := ev_small 1 θ (a * δ ^ (D + 1) / (4 * Cp * K)) hθ1 (by positivity)
  have E4 := ev_small (D + 1) 2 (δ ^ (D + 1) / (2 * Cp * K ^ (D + 1))) (by norm_num) (by positivity)
  obtain ⟨L0, hL0⟩ := eventually_atTop.1 (E1.and (E2.and (E3.and E4)))
  refine ⟨L0 + 1, by omega, fun L hL I c m0 M t r hI hIk hr hlow hup hgap hM ht hblk => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := hL0 L (by omega)
  have hL1 : 1 ≤ L := by omega
  have hLr : (0:ℝ) < L := by exact_mod_cast hL1
  set Z := θ ^ L with hZ
  have hZ1 : 1 < Z := one_lt_pow₀ hθ1 (by omega)
  have hZ0 : 0 < Z := by linarith
  rw [div_le_div_iff₀ hZ0 (by positivity)] at e1 e2 e3
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at e4
  have hIc : I.card ≤ k := by have := card_le_card hIk; rwa [card_range] at this
  have hup' : ∀ i ∈ I, Z * 2 ^ r i ≤ 2 ^ L := by
    intro i hi
    have hu := hup i hi
    have hrL : r i ≤ L := by
      have : (r i : ℝ) ≤ L := by nlinarith
      exact_mod_cast this
    have := theta_pow η L (L - r i) (by rw [Nat.cast_sub hrL]; linarith)
    calc Z * 2 ^ r i ≤ 2 ^ (L - r i) * 2 ^ r i := mul_le_mul_of_nonneg_right this (by positivity)
      _ = 2 ^ L := by rw [← pow_add]; congr 1; omega
  have hlow' : ∀ i ∈ I, Z ≤ 2 ^ r i := fun i hi => theta_pow η L (r i) (hlow i hi)
  have hgap' : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Z * 2 ^ r i ≤ 2 ^ r j ∨ Z * 2 ^ r j ≤ 2 ^ r i := by
    have key : ∀ x y : ℕ, x ≤ y → η * L ≤ (y:ℝ) - x → Z * 2 ^ x ≤ 2 ^ y := by
      intro x y hxy hg
      have := theta_pow η L (y - x) (by rw [Nat.cast_sub hxy]; exact hg)
      calc Z * 2 ^ x ≤ 2 ^ (y - x) * 2 ^ x := mul_le_mul_of_nonneg_right this (by positivity)
        _ = 2 ^ y := by rw [← pow_add]; congr 1; omega
    intro i hi j hj hij
    have hg := hgap i hi j hj hij
    rcases le_total (r i) (r j) with hle | hle
    · left; refine key _ _ hle ?_
      have : (r i : ℝ) ≤ r j := by exact_mod_cast hle
      rw [abs_of_nonpos (by linarith)] at hg; linarith
    · right; refine key _ _ hle ?_
      have : (r j : ℝ) ≤ r i := by exact_mod_cast hle
      rw [abs_of_nonneg (by linarith)] at hg; linarith
  -- rewrite in terms of square waves
  set x : ℕ → ℕ → ℝ := fun i m => (2 ^ (L - 1) + (((p.eval (L * m + (L * m0 + c + i)) : ℕ) : ℝ) - AA L - r i) / L) * ((2:ℝ) ^ r i / 2 ^ L) with hx
  have hsw : ∑ m ∈ range M, ∏ i ∈ I, sg (champ (p.eval (L * (m0 + m) + c + i))) = ∑ m ∈ range M, ∏ i ∈ I, sw (x i m) := by
    refine sum_congr rfl fun m hm => prod_congr rfl fun i hi => ?_
    obtain ⟨b1, b2⟩ := hblk m (mem_range.1 hm) i hi
    have hres := residue p L (m0 + m) (c + i) (r i) (p.eval (L * (m0 + m) + c + i)) hL1 (by rw [add_assoc]) b1 (hr i hi)
    rw [block_val' L _ (r i) hL1 b1 b2 hres]
    have : L * (m0 + m) + c + i = L * m + (L * m0 + c + i) := by ring
    rw [this]
  rw [hsw]
  refine hprod I x M hI hIk fun h hne hh => ?_
  have hpol := phase_pol p D hp L hL1 I h r (fun i => L * m0 + c + i) (AA L)
  set σ := ∑ i ∈ I, (h i : ℝ) * ((2:ℝ) ^ r i / 2 ^ L) with hσ
  have hsm : (k * H / Z : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hZ0 (by norm_num)]
    rw [pow_zero] at e2; linarith
  have su := sig_upper I h H k L r Z hZ0 hIc hh hup'
  have sl := sig_lower I h H k L r Z hZ1 hIc hh hne hlow' hgap' hsm
  rw [← hσ] at su sl
  have habs : |a * (L:ℝ) ^ D * σ| = a * (L:ℝ) ^ D * |σ| := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
  have htM : δ * t / L ≤ M := by rw [div_le_iff₀ hLr]; linarith
  refine hU _ _ M hpol ?_ ?_ ?_
  · rw [habs]
    calc a * (L:ℝ) ^ D * |σ| ≤ a * (L:ℝ) ^ D * (k * H / Z) := mul_le_mul_of_nonneg_left su (by positivity)
      _ = a * (L:ℝ) ^ D * (k * H) / Z := by ring
      _ ≤ 1 / K := by
          rw [div_le_div_iff₀ hZ0 hK]
          have : 0 ≤ (L:ℝ) ^ D * (K * a) := by positivity
          nlinarith
  · rw [habs]
    have hpow : (δ * t / L) ^ (D + 1) ≤ (M:ℝ) ^ (D + 1) := pow_le_pow_left₀ (by positivity) htM _
    have h2L : (2:ℝ) ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
    have hLne : (L:ℝ) ≠ 0 := hLr.ne'
    calc K ≤ a * δ ^ (D + 1) * Z / (4 * Cp * L) := by
          rw [le_div_iff₀ (by positivity)]
          rw [pow_one] at e3; linarith
      _ = a * Z * δ ^ (D + 1) / (4 * L * 2 ^ (L - 1)) * (2 ^ (L - 1) / Cp) := by field_simp
      _ ≤ a * Z * δ ^ (D + 1) / (4 * L * 2 ^ (L - 1)) * (t:ℝ) ^ (D + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_iff₀ hC]; linarith
      _ = a * (L:ℝ) ^ D * (Z / (2 * 2 ^ L)) * (δ * t / L) ^ (D + 1) := by
          rw [h2L, div_pow, mul_pow, pow_succ (L:ℝ) D]; field_simp; ring
      _ ≤ a * (L:ℝ) ^ D * |σ| * (M:ℝ) ^ (D + 1) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left sl (by positivity)) hpow (by positivity) (by positivity)
  · refine le_trans ?_ htM
    rw [le_div_iff₀ hLr]
    have h2L : (2:ℝ) ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
    have h5 : (K * L) ^ (D + 1) ≤ (δ * t) ^ (D + 1) := by
      rw [mul_pow, mul_pow]
      rw [h2L] at e4
      have hdp : 0 < δ ^ (D + 1) := by positivity
      have : Cp * (K ^ (D + 1) * (L:ℝ) ^ (D + 1)) ≤ Cp * (δ ^ (D + 1) * (t:ℝ) ^ (D + 1)) := by
        calc Cp * (K ^ (D + 1) * (L:ℝ) ^ (D + 1)) ≤ δ ^ (D + 1) * 2 ^ (L - 1) := by linarith
          _ ≤ δ ^ (D + 1) * (Cp * (t:ℝ) ^ (D + 1)) := mul_le_mul_of_nonneg_left ht hdp.le
          _ = _ := by ring
      exact le_of_mul_le_mul_left this hC
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega)).1 h5

/-! ### the linear case -/

lemma antiper (g : ℕ → ℝ) (T : ℕ) (hg : ∀ m, |g m| ≤ 1) (h : ∀ m, g (m + T) = -g m) (hT : 0 < T) (M : ℕ) : |∑ m ∈ range M, g m| ≤ 2 * T := by
  have hstep : ∀ M, ∑ m ∈ range (T + M), g m = ∑ m ∈ range T, g m - ∑ m ∈ range M, g m := by
    intro M
    rw [sum_range_add]
    have : ∑ x ∈ range M, g (T + x) = -∑ m ∈ range M, g m := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun m _ => by rw [add_comm, h]
    rw [this]; ring
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    by_cases hM : M < 2 * T
    · refine (abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ m ∈ range M, (1:ℝ) := sum_le_sum fun m _ => hg m
        _ = M := by simp
        _ ≤ 2 * T := by exact_mod_cast hM.le
    · obtain ⟨j, rfl⟩ : ∃ j, M = T + (T + j) := ⟨M - 2 * T, by omega⟩
      rw [hstep, hstep]
      have := ih j (by omega)
      rwa [sub_sub_cancel]

lemma lin_eval (p : Polynomial ℕ) (hp : p.natDegree = 1) (x y : ℕ) : p.eval (x + y) = p.eval x + p.coeff 1 * y := by
  have h : ∀ z, p.eval z = p.coeff 0 + p.coeff 1 * z := by
    intro z
    rw [Polynomial.eval_eq_sum_range, hp, sum_range_succ, sum_range_one]; simp
  rw [h, h]; ring

lemma sg_even (y z : ℕ) (hz : Even z) : sg ((y + z) % 2) = sg (y % 2) := by
  obtain ⟨w, rfl⟩ := hz
  congr 1; omega
lemma sg_odd (y z : ℕ) (hz : Odd z) : sg ((y + z) % 2) = -sg (y % 2) := by
  obtain ⟨w, rfl⟩ := hz
  unfold sg
  rcases Nat.mod_two_eq_zero_or_one y with h | h
  · have : (y + (2 * w + 1)) % 2 = 1 := by omega
    rw [h, this]; norm_num
  · have : (y + (2 * w + 1)) % 2 = 0 := by omega
    rw [h, this]; norm_num
lemma sg_mod_abs (y : ℕ) : |sg (y % 2)| ≤ 1 := by
  unfold sg
  rcases Nat.mod_two_eq_zero_or_one y with h | h <;> rw [h] <;> norm_num

lemma flip_prod (I : Finset ℕ) (e : ℕ → ℕ) (i0 : ℕ) (hi0 : i0 ∈ I) (he : ∀ i ∈ I, i ≠ i0 → e i < e i0) (X u : ℕ) (hu : Odd u) :
    ∏ i ∈ I, sg ((X + u * 2 ^ e i0) / 2 ^ e i % 2) = -∏ i ∈ I, sg (X / 2 ^ e i % 2) := by
  classical
  rw [← mul_prod_erase _ _ hi0, ← mul_prod_erase (a := i0) I _ hi0]
  have hdiv : ∀ i, e i ≤ e i0 → (X + u * 2 ^ e i0) / 2 ^ e i = X / 2 ^ e i + u * 2 ^ (e i0 - e i) := by
    intro i hi
    have : u * 2 ^ e i0 = u * 2 ^ (e i0 - e i) * 2 ^ e i := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hi]
    rw [this, Nat.add_mul_div_right _ _ (by positivity)]
  have h1 : sg ((X + u * 2 ^ e i0) / 2 ^ e i0 % 2) = -sg (X / 2 ^ e i0 % 2) := by
    rw [hdiv i0 le_rfl, Nat.sub_self, pow_zero, mul_one]; exact sg_odd _ _ hu
  have h2 : ∏ i ∈ I.erase i0, sg ((X + u * 2 ^ e i0) / 2 ^ e i % 2) = ∏ i ∈ I.erase i0, sg (X / 2 ^ e i % 2) := by
    refine prod_congr rfl fun i hi => ?_
    rw [mem_erase] at hi
    have hlt := he i hi.2 hi.1
    rw [hdiv i hlt.le]
    refine sg_even _ _ ?_
    obtain ⟨w, hw⟩ : ∃ w, e i0 - e i = w + 1 := ⟨e i0 - e i - 1, by omega⟩
    rw [hw, pow_succ]; exact ⟨u * 2 ^ w, by ring⟩
  rw [h1, h2]; ring

lemma inner_lin (p : Polynomial ℕ) (hp : p.natDegree = 1) (k : ℕ) (Cp ε δ η : ℝ) (hC : 0 < Cp) (hε : 0 < ε) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ L0 : ℕ, 1 ≤ L0 ∧ ∀ L ≥ L0, ∀ (I : Finset ℕ) (c m0 M t : ℕ) (r0 : ℕ), I.Nonempty → I ⊆ range k →
      ((r0 : ℤ) = ((p.eval c : ℕ) - (AA L : ℤ)) % L) → (η * L ≤ r0) → ((r0 : ℝ) ≤ L - η * L) →
      δ * t ≤ L * M → (2:ℝ) ^ (L - 1) ≤ Cp * (t:ℝ) →
      (∀ m < M, ∀ i < k, AA L ≤ p.eval (L * (m0 + m) + c + i) ∧ p.eval (L * (m0 + m) + c + i) < AA (L + 1)) →
      |∑ m ∈ range M, ∏ i ∈ I, sg (champ (p.eval (L * (m0 + m) + c + i)))| ≤ ε * M := by
  set a := p.coeff 1 with ha
  have ha1 : 1 ≤ a := by
    have : p.leadingCoeff ≠ 0 := by rw [Ne, Polynomial.leadingCoeff_eq_zero]; rintro rfl; simp at hp
    rw [Polynomial.leadingCoeff, hp] at this; omega
  obtain ⟨v, u, hu, hav⟩ := Nat.exists_eq_two_pow_mul_odd (n := a) (by omega)
  set θ : ℝ := (2:ℝ) ^ η with hθ
  have hθ1 : 1 < θ := Real.one_lt_rpow (by norm_num) hη
  have E1 := ev_small 1 θ (ε * δ / (4 * Cp)) hθ1 (by positivity)
  obtain ⟨L1, hL1⟩ := eventually_atTop.1 E1
  obtain ⟨L2, hL2⟩ : ∃ L2 : ℕ, ((a * k + v + 2 : ℕ) : ℝ) / η ≤ L2 := exists_nat_ge _
  refine ⟨L1 + L2 + 1, by omega, fun L hL I c m0 M t r0 hI hIk hr hlow hup hM ht hblk => ?_⟩
  have e1 := hL1 L (by omega)
  have hLn : 1 ≤ L := by omega
  have hLr : (0:ℝ) < L := by exact_mod_cast hLn
  have hηL : ((a * k + v + 2 : ℕ) : ℝ) ≤ η * L := by
    have h2 : ((a * k + v + 2 : ℕ) : ℝ) / η ≤ L := hL2.trans (by exact_mod_cast (by omega : L2 ≤ L))
    rw [div_le_iff₀ hη] at h2; linarith
  have hrlow : a * k + v + 2 ≤ r0 := by exact_mod_cast hηL.trans hlow
  have hrup : r0 + (a * k + v + 2) ≤ L := by
    have : (r0 : ℝ) + ((a * k + v + 2 : ℕ) : ℝ) ≤ L := by linarith
    exact_mod_cast this
  rcases Nat.eq_zero_or_pos M with h0 | hMpos
  · subst h0; simp
  obtain ⟨i0, hi0, hmin⟩ := exists_min_image I id hI
  have hik : ∀ i ∈ I, i < k := fun i hi => mem_range.1 (hIk hi)
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) (hik i0 hi0)
  have hai : ∀ i ∈ I, a * i ≤ a * k := fun i hi => Nat.mul_le_mul_left _ (hik i hi).le
  set e : ℕ → ℕ := fun i => L - 1 - (r0 + a * i) with he
  have helt : ∀ i ∈ I, i ≠ i0 → e i < e i0 := by
    intro i hi hne
    have h1 : i0 < i := lt_of_le_of_ne (hmin i hi) (Ne.symm hne)
    have h2 : a * i0 < a * i := Nat.mul_lt_mul_of_pos_left h1 ha1
    have h3 := hai i hi
    simp only [he]; omega
  set v0 : ℕ → ℕ := fun m => p.eval (L * (m0 + m) + c) with hv0
  have hb0 : ∀ m < M, AA L ≤ v0 m ∧ v0 m < AA (L + 1) := fun m hm => hblk m hm 0 hk
  set q0 := (v0 0 - AA L) / L with hq0
  have hv0m : ∀ m, v0 m = v0 0 + a * (L * m) := by
    intro m
    simp only [hv0]
    rw [show L * (m0 + m) + c = (L * (m0 + 0) + c) + L * m by ring, lin_eval p hp]
  have hres0 := residue p L (m0 + 0) c r0 (v0 0) hLn rfl (hb0 0 hMpos).1 hr
  have hdm := Nat.div_add_mod (v0 0 - AA L) L
  rw [hres0, ← hq0] at hdm
  have hA0 := (hb0 0 hMpos).1
  have hval : ∀ m < M, ∀ i ∈ I, sg (champ (p.eval (L * (m0 + m) + c + i))) = sg ((2 ^ (L - 1) + q0 + a * m) / 2 ^ e i % 2) := by
    intro m hm i hi
    congr 1
    have h3 := hai i hi
    have hpv : p.eval (L * (m0 + m) + c + i) = AA L + L * (q0 + a * m) + (r0 + a * i) := by
      rw [lin_eval p hp, ← ha]
      have h4 := hv0m m
      simp only [hv0] at h4 hdm hA0
      rw [h4]
      have : L * (q0 + a * m) = L * q0 + a * (L * m) := by ring
      rw [this]; omega
    have hq : q0 + a * m < 2 ^ (L - 1) := by
      have h5 := (hblk m hm i (hik i hi)).2
      rw [hpv, AA_succ] at h5
      have : L * (q0 + a * m) < L * 2 ^ (L - 1) := by omega
      exact lt_of_mul_lt_mul_left this (Nat.zero_le _)
    rw [hpv, champ_eq L _ _ hLn hq (by omega), ← add_assoc]
  rw [sum_congr rfl fun m hm => prod_congr rfl fun i hi => hval m (mem_range.1 hm) i hi]
  have hvE : v ≤ e i0 := by
    have := hai i0 hi0
    simp only [he]; omega
  set T := 2 ^ (e i0 - v) with hT
  have haT : a * T = u * 2 ^ e i0 := by
    rw [hav, hT]
    calc 2 ^ v * u * 2 ^ (e i0 - v) = u * (2 ^ v * 2 ^ (e i0 - v)) := by ring
      _ = _ := by rw [← pow_add, Nat.add_sub_cancel' hvE]
  have hanti := antiper (fun m => ∏ i ∈ I, sg ((2 ^ (L - 1) + q0 + a * m) / 2 ^ e i % 2)) T
    (fun m => by
      rw [abs_prod]
      exact prod_le_one (fun _ _ => abs_nonneg _) fun i _ => sg_mod_abs _)
    (fun m => by
      have : 2 ^ (L - 1) + q0 + a * (m + T) = (2 ^ (L - 1) + q0 + a * m) + u * 2 ^ e i0 := by rw [← haT]; ring
      rw [this]
      exact flip_prod I e i0 hi0 helt _ u hu) (by rw [hT]; positivity) M
  refine hanti.trans ?_
  set Z := θ ^ L with hZ
  have hZ0 : 0 < Z := by rw [hZ]; positivity
  have hTb : (T:ℝ) * Z ≤ 2 ^ L := by
    have h1 := theta_pow η L (L - r0) (by rw [Nat.cast_sub (by omega)]; linarith)
    have h2 : (T:ℝ) ≤ 2 ^ r0 → True := fun _ => trivial
    have h3 : (T:ℝ) ≤ 2 ^ (L - r0) := by
      rw [hT]; push_cast
      exact pow_le_pow_right₀ (by norm_num) (by simp only [he]; omega)
    have h4 := theta_pow η L r0 hlow
    calc (T:ℝ) * Z ≤ 2 ^ (L - r0) * 2 ^ r0 := mul_le_mul h3 h4 hZ0.le (by positivity)
      _ = 2 ^ L := by rw [← pow_add]; congr 1; omega
  rw [pow_one, div_le_div_iff₀ hZ0 (by positivity)] at e1
  have h2L : (2:ℝ) ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
  have hchain : (2 * T * (Z * L) : ℝ) ≤ ε * M * (Z * L) := by
    calc (2 * T * (Z * L) : ℝ) = 2 * L * (T * Z) := by ring
      _ ≤ 2 * L * 2 ^ L := mul_le_mul_of_nonneg_left hTb (by positivity)
      _ = 4 * L * 2 ^ (L - 1) := by rw [h2L]; ring
      _ ≤ 4 * L * (Cp * t) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = L * (4 * Cp) * t := by ring
      _ ≤ ε * δ * Z * t := mul_le_mul_of_nonneg_right e1 (by positivity)
      _ = ε * Z * (δ * t) := by ring
      _ ≤ ε * Z * (L * M) := mul_le_mul_of_nonneg_left hM (by positivity)
      _ = _ := by ring
  exact le_of_mul_le_mul_right hchain (by positivity)

/-! ### bad residue classes are few -/

def Sparse (P : ℕ → ℤ) : Prop := ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ L0 : ℕ, ∀ L ≥ L0, ∀ v : ℤ, ((Arc P v η L).card : ℝ) ≤ δ * L

lemma fam {ι : Type} (S : Finset ι) (P : ι → ℕ → ℤ) (hP : ∀ s ∈ S, Sparse (P s)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∃ L0 : ℕ, ∀ L ≥ L0, ∀ v : ℤ, ∃ B : Finset ℕ, (B.card : ℝ) ≤ δ * L ∧ ∀ c < L, c ∉ B → ∀ s ∈ S, η * L ≤ (((P s c + v) % (L:ℤ) : ℤ) : ℝ) := by
  classical
  induction S using Finset.induction_on generalizing δ with
  | empty => exact ⟨1, one_pos, 0, fun L _ v => ⟨∅, by simp; positivity, by simp⟩⟩
  | insert s S hs ih =>
    obtain ⟨η1, h1, L1, hL1⟩ := ih (fun t ht => hP t (mem_insert_of_mem ht)) (δ / 2) (by positivity)
    obtain ⟨η2, h2, L2, hL2⟩ := hP s (mem_insert_self _ _) (δ / 2) (by positivity)
    refine ⟨min η1 η2, lt_min h1 h2, max L1 L2, fun L hL v => ?_⟩
    obtain ⟨B, hB, hBc⟩ := hL1 L (le_trans (le_max_left _ _) hL) v
    have hA := hL2 L (le_trans (le_max_right _ _) hL) v
    refine ⟨B ∪ Arc (P s) v η2 L, ?_, fun c hc hcB t ht => ?_⟩
    · have : ((B ∪ Arc (P s) v η2 L).card : ℝ) ≤ B.card + (Arc (P s) v η2 L).card := by exact_mod_cast card_union_le _ _
      linarith
    · rw [mem_union, not_or] at hcB
      rw [mem_insert] at ht
      rcases ht with rfl | ht
      · have := hcB.2
        rw [Arc, mem_filter, not_and, not_lt] at this
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)).trans (this (mem_range.2 hc))
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)).trans (hBc c hc hcB.1 t ht)

lemma goodres (x G : ℤ) (L : ℕ) (hL : 0 < L) (B : ℝ) (hG0 : 0 ≤ G) (hGL : G ≤ L) (hGB : (G:ℝ) ≤ B) (h : B ≤ (((x + G) % (L:ℤ) : ℤ) : ℝ)) :
    B - G ≤ ((x % (L:ℤ) : ℤ) : ℝ) ∧ ((x % (L:ℤ) : ℤ) : ℝ) ≤ L - G := by
  have hLz : (0:ℤ) < L := by exact_mod_cast hL
  have r0 := Int.emod_nonneg x hLz.ne'
  have r1 := Int.emod_lt_of_pos x hLz
  have e : (x + G) % (L:ℤ) = (x % (L:ℤ) + G) % (L:ℤ) := by rw [Int.emod_add_emod]
  rw [e] at h
  set r := x % (L:ℤ)
  have hlt : r < L - G := by
    by_contra hc
    push Not at hc
    have h1 : (r + G) % (L:ℤ) = r + G - L := by
      rw [← Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [h1] at h
    have h2 : r + G - (L:ℤ) < G := by omega
    have h3 : ((r + G - L : ℤ) : ℝ) < G := by exact_mod_cast h2
    linarith
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at h
  push_cast at h
  have h4 : (r:ℝ) < L - G := by exact_mod_cast hlt
  exact ⟨by linarith, h4.le⟩

lemma isPol_shift (d : ℕ) : ∀ (α : ℤ) (f : ℕ → ℤ) (i : ℕ), IsPol d α f → IsPol d α (fun m => f (m + i)) := by
  induction d with
  | zero => intro α f i h m; exact h _
  | succ d ih =>
    intro α f i h j
    have := ih _ _ i (h j)
    convert this using 3 with m
    change f (m + j + i) = f (m + i + j)
    congr 1; omega

lemma pol_int (p : Polynomial ℕ) (D : ℕ) (hp : p.natDegree = D + 1) : IsPol (D + 1) (p.leadingCoeff : ℤ) (fun m => ((p.eval m : ℕ) : ℤ)) := by
  have hinj : Function.Injective (Nat.castRingHom ℤ) := Nat.cast_injective
  have hd : (p.map (Nat.castRingHom ℤ)).natDegree = D + 1 := by rw [Polynomial.natDegree_map_eq_of_injective hinj, hp]
  have := isPol_poly (D + 1) (p.map (Nat.castRingHom ℤ)) hd.le
  have hc : (p.map (Nat.castRingHom ℤ)).coeff (D + 1) = (p.leadingCoeff : ℤ) := by
    rw [Polynomial.coeff_map, Polynomial.leadingCoeff, hp]; rfl
  have hf : (fun m : ℕ => (p.map (Nat.castRingHom ℤ)).eval (m : ℤ)) = fun m => ((p.eval m : ℕ) : ℤ) := by
    funext m
    rw [Polynomial.eval_natCast_map]; simp
  rw [hc, hf] at this
  exact this

lemma lc_ne (p : Polynomial ℕ) (D : ℕ) (hp : p.natDegree = D + 1) : (p.leadingCoeff : ℤ) ≠ 0 := by
  have : p.leadingCoeff ≠ 0 := by rw [Ne, Polynomial.leadingCoeff_eq_zero]; rintro rfl; simp at hp
  exact_mod_cast this

lemma bad_gen {ι : Type} (S : Finset ι) (P : ι → ℕ → ℤ) (hP : ∀ s ∈ S, Sparse (P s)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∃ L0 : ℕ, ∀ L ≥ L0, ∀ v : ℤ, ∃ B : Finset ℕ, (B.card : ℝ) ≤ δ * L ∧ ∀ c < L, c ∉ B → ∀ s ∈ S,
      η * L ≤ (((P s c + v) % (L:ℤ) : ℤ) : ℝ) ∧ (((P s c + v) % (L:ℤ) : ℤ) : ℝ) ≤ L - η * L := by
  obtain ⟨η0, hη0, L0, hL0⟩ := fam S P hP δ hδ
  set η := min η0 1 with hη
  have hηp : 0 < η := lt_min hη0 one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  obtain ⟨L1, hL1⟩ : ∃ L1 : ℕ, 4 / η ≤ L1 := exists_nat_ge _
  refine ⟨η / 4, by positivity, L0 + L1 + 1, fun L hL v => ?_⟩
  have hLr : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hηL : 4 ≤ η * L := by
    have : 4 / η ≤ L := hL1.trans (by exact_mod_cast (by omega : L1 ≤ L))
    rw [div_le_iff₀ hηp] at this; linarith
  set G : ℤ := ⌊η * L / 2⌋ with hG
  have hG1 : (G:ℝ) ≤ η * L / 2 := Int.floor_le _
  have hG2 : η * L / 2 < G + 1 := Int.lt_floor_add_one _
  have hG0 : 0 ≤ G := Int.floor_nonneg.2 (by positivity)
  have hGL : G ≤ L := by
    have : (G:ℝ) ≤ L := by nlinarith
    exact_mod_cast this
  obtain ⟨B, hB, hBc⟩ := hL0 L (by omega) (v + G)
  refine ⟨B, hB, fun c hc hcB s hs => ?_⟩
  have h1 := hBc c hc hcB s hs
  rw [← add_assoc] at h1
  have h2 : η * L ≤ (((P s c + v + G) % (L:ℤ) : ℤ) : ℝ) := (mul_le_mul_of_nonneg_right (min_le_left _ _) hLr.le).trans h1
  have := goodres (P s c + v) G L (by omega) (η * L) hG0 hGL (by linarith) h2
  constructor <;> linarith [this.1, this.2]

lemma bad_edge (p : Polynomial ℕ) (D : ℕ) (hp : p.natDegree = D + 1) (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∃ L0 : ℕ, ∀ L ≥ L0, ∃ B : Finset ℕ, (B.card : ℝ) ≤ δ * L ∧ ∀ c < L, c ∉ B → ∀ i < k,
      η * L ≤ ((((p.eval (c + i) : ℕ) - (AA L : ℤ)) % (L:ℤ) : ℤ) : ℝ) ∧ ((((p.eval (c + i) : ℕ) - (AA L : ℤ)) % (L:ℤ) : ℤ) : ℝ) ≤ L - η * L := by
  obtain ⟨η, h1, L0, h2⟩ := bad_gen (range k) (fun i c => ((p.eval (c + i) : ℕ) : ℤ)) (fun i _ => arc D _ _ (lc_ne p D hp) (isPol_shift _ _ _ i (pol_int p D hp))) δ hδ
  refine ⟨η, h1, L0, fun L hL => ?_⟩
  obtain ⟨B, hB, hBc⟩ := h2 L hL (-(AA L : ℤ))
  exact ⟨B, hB, fun c hc hcB i hi => by have := hBc c hc hcB i (mem_range.2 hi); simpa only [← sub_eq_add_neg] using this⟩

lemma bad_gap (p : Polynomial ℕ) (D : ℕ) (hp : p.natDegree = D + 1 + 1) (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∃ L0 : ℕ, ∀ L ≥ L0, ∃ B : Finset ℕ, (B.card : ℝ) ≤ δ * L ∧ ∀ c < L, c ∉ B → ∀ i j, i < j → j < k → ∀ r s : ℕ,
      (r:ℤ) = ((p.eval (c + i) : ℕ) - (AA L : ℤ)) % (L:ℤ) → (s:ℤ) = ((p.eval (c + j) : ℕ) - (AA L : ℤ)) % (L:ℤ) → η * L ≤ |(r:ℝ) - s| := by
  classical
  obtain ⟨η, h1, L0, h2⟩ := bad_gen ((range k ×ˢ range k).filter (fun x => x.1 < x.2))
    (fun x c => ((p.eval (c + x.1 + (x.2 - x.1)) : ℕ) : ℤ) - ((p.eval (c + x.1) : ℕ) : ℤ)) (fun x hx => by
      rw [mem_filter] at hx
      have h3 := pol_int p (D + 1) hp (x.2 - x.1)
      refine arc D _ _ ?_ (isPol_shift _ _ _ x.1 h3)
      refine mul_ne_zero (mul_ne_zero (by positivity) (lc_ne p _ hp)) ?_
      exact_mod_cast (by omega : x.2 - x.1 ≠ 0)) δ hδ
  refine ⟨η, h1, L0 + 1, fun L hL => ?_⟩
  obtain ⟨B, hB, hBc⟩ := h2 L (by omega) 0
  refine ⟨B, hB, fun c hc hcB i j hij hj r s hr hs => ?_⟩
  have := hBc c hc hcB (i, j) (by rw [mem_filter, mem_product, mem_range, mem_range]; exact ⟨⟨by omega, hj⟩, hij⟩)
  simp only [add_zero] at this
  rw [show c + i + (j - i) = c + j by omega] at this
  have hLz : (0:ℤ) < L := by exact_mod_cast (by omega : 0 < L)
  have e1 := Int.emod_add_mul_ediv ((p.eval (c + i) : ℕ) - (AA L : ℤ)) L
  have e2 := Int.emod_add_mul_ediv ((p.eval (c + j) : ℕ) - (AA L : ℤ)) L
  have e3 := Int.emod_add_mul_ediv ((p.eval (c + j) : ℕ) - ((p.eval (c + i) : ℕ) : ℤ)) L
  have r1 := Int.emod_lt_of_pos ((p.eval (c + i) : ℕ) - (AA L : ℤ)) hLz
  have s1 := Int.emod_lt_of_pos ((p.eval (c + j) : ℕ) - (AA L : ℤ)) hLz
  rw [← hr] at e1 r1
  rw [← hs] at e2 s1
  set ρ := ((p.eval (c + j) : ℕ) - ((p.eval (c + i) : ℕ) : ℤ)) % (L:ℤ) with hρ
  have hρ0 := Int.emod_nonneg ((p.eval (c + j) : ℕ) - ((p.eval (c + i) : ℕ) : ℤ)) hLz.ne'
  have hρ1 := Int.emod_lt_of_pos ((p.eval (c + j) : ℕ) - ((p.eval (c + i) : ℕ) : ℤ)) hLz
  rw [← hρ] at hρ0 hρ1
  obtain ⟨w, hw⟩ : ∃ w : ℤ, (s:ℤ) - r = ρ + L * w := ⟨((p.eval (c + j) : ℕ) - ((p.eval (c + i) : ℕ) : ℤ)) / (L:ℤ) + ((p.eval (c + i) : ℕ) - (AA L : ℤ)) / L - ((p.eval (c + j) : ℕ) - (AA L : ℤ)) / L, by linear_combination e2 - e1 - e3⟩
  have hr0 : (0:ℤ) ≤ r := by positivity
  have hs0 : (0:ℤ) ≤ s := by positivity
  have hw1 : w < 1 := by
    by_contra hc; push Not at hc
    have := mul_le_mul_of_nonneg_left hc hLz.le
    linarith
  have hw2 : -2 < w := by
    by_contra hc; push Not at hc
    have := mul_le_mul_of_nonneg_left hc hLz.le
    linarith
  have hwr : (s:ℝ) - r = ρ + L * w := by exact_mod_cast hw
  rw [abs_sub_comm, hwr]
  have hL0 : (0:ℝ) < L := by exact_mod_cast hLz
  interval_cases w
  · push_cast
    rw [abs_of_nonpos (by nlinarith [this.1, this.2])]; linarith [this.2]
  · push_cast
    rw [mul_zero, add_zero]
    exact this.1.trans (le_abs_self _)

/-- Uniform statement on good classes. -/
theorem inner (p : Polynomial ℕ) (D : ℕ) (hp : p.natDegree = D + 1) (k : ℕ) (Cp ε δ : ℝ) (hC : 0 < Cp) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ L0 : ℕ, 1 ≤ L0 ∧ ∀ L ≥ L0, ∃ B : Finset ℕ, (B.card : ℝ) ≤ δ * L ∧ ∀ c < L, c ∉ B → ∀ (I : Finset ℕ) (m0 M t : ℕ), I.Nonempty → I ⊆ range k →
      δ * t ≤ L * M → (2:ℝ) ^ (L - 1) ≤ Cp * (t:ℝ) ^ (D + 1) →
      (∀ m < M, ∀ i < k, AA L ≤ p.eval (L * (m0 + m) + c + i) ∧ p.eval (L * (m0 + m) + c + i) < AA (L + 1)) →
      |∑ m ∈ range M, ∏ i ∈ I, sg (champ (p.eval (L * (m0 + m) + c + i)))| ≤ ε * M := by
  classical
  have hres : ∀ (L c i : ℕ), 1 ≤ L → ((((p.eval (c + i) : ℕ) - (AA L : ℤ)) % (L:ℤ)).toNat : ℤ) = ((p.eval (c + i) : ℕ) - (AA L : ℤ)) % (L:ℤ) := by
    intro L c i hL
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (by omega : L ≠ 0)))
  have hresR : ∀ (L c i : ℕ), 1 ≤ L → ((((p.eval (c + i) : ℕ) - (AA L : ℤ)) % (L:ℤ)).toNat : ℝ) = ((((p.eval (c + i) : ℕ) - (AA L : ℤ)) % (L:ℤ) : ℤ) : ℝ) := by
    intro L c i hL
    exact_mod_cast hres L c i hL
  rcases D with _ | D
  · obtain ⟨η, hη, L1, h1⟩ := bad_edge p 0 hp (k + 1) δ hδ
    obtain ⟨L2, hL2, h2⟩ := inner_lin p hp k Cp ε δ η hC hε hδ hη
    refine ⟨L1 + L2, by omega, fun L hL => ?_⟩
    obtain ⟨B, hB, hBc⟩ := h1 L (by omega)
    refine ⟨B, hB, fun c hc hcB I m0 M t hI hIk hM ht hblk => ?_⟩
    have hg := hBc c hc hcB 0 (by omega)
    rw [← hresR L c 0 (by omega)] at hg
    have hr := hres L c 0 (by omega)
    exact h2 L (by omega) I c m0 M t _ hI hIk hr hg.1 hg.2 hM (by simpa using ht) hblk
  · obtain ⟨η1, hη1, L1, h1⟩ := bad_edge p (D + 1) hp k (δ / 2) (by positivity)
    obtain ⟨η2, hη2, L2, h2⟩ := bad_gap p D hp k (δ / 2) (by positivity)
    obtain ⟨L3, hL3, h3⟩ := inner_gen p (D + 1) hp k Cp ε δ (min η1 η2) hC hε hδ (lt_min hη1 hη2)
    refine ⟨L1 + L2 + L3, by omega, fun L hL => ?_⟩
    obtain ⟨B1, hB1, hc1⟩ := h1 L (by omega)
    obtain ⟨B2, hB2, hc2⟩ := h2 L (by omega)
    have m1 : min η1 η2 * L ≤ η1 * L := mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
    have m2 : min η1 η2 * L ≤ η2 * L := mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
    refine ⟨B1 ∪ B2, ?_, fun c hc hcB I m0 M t hI hIk hM ht hblk => ?_⟩
    · have : ((B1 ∪ B2).card : ℝ) ≤ B1.card + B2.card := by exact_mod_cast card_union_le _ _
      linarith
    rw [mem_union, not_or] at hcB
    have hik : ∀ i ∈ I, i < k := fun i hi => mem_range.1 (hIk hi)
    refine h3 L (by omega) I c m0 M t (fun i => (((p.eval (c + i) : ℕ) - (AA L : ℤ)) % (L:ℤ)).toNat) hI hIk (fun i _ => hres L c i (by omega)) (fun i hi => ?_) (fun i hi => ?_) (fun i hi j hj hij => ?_) hM ht (fun m hm i hi => hblk m hm i (hik i hi))
    · have := (hc1 c hc hcB.1 i (hik i hi)).1
      rw [hresR L c i (by omega)]; linarith
    · have := (hc1 c hc hcB.1 i (hik i hi)).2
      rw [hresR L c i (by omega)]; linarith
    · rcases lt_or_gt_of_ne hij with h | h
      · have := hc2 c hc hcB.2 i j h (hik j hj) _ _ (hres L c i (by omega)) (hres L c j (by omega))
        linarith
      · have := hc2 c hc hcB.2 j i h (hik i hi) _ _ (hres L c j (by omega)) (hres L c i (by omega))
        rw [abs_sub_comm] at this
        linarith

/-! ### gluing -/

lemma sum_classes (f : ℕ → ℝ) (L M : ℕ) : ∑ n ∈ range (L * M), f n = ∑ c ∈ range L, ∑ m ∈ range M, f (L * m + c) := by
  rw [sum_comm]
  induction M with
  | zero => simp
  | succ M ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

lemma abs_sum_Ico (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) (a b : ℕ) : |∑ n ∈ Ico a b, f n| ≤ ((b - a : ℕ) : ℝ) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ n ∈ Ico a b, (1:ℝ) := sum_le_sum fun n _ => hf n
    _ = _ := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]

noncomputable def gg (p : Polynomial ℕ) (I : Finset ℕ) (n : ℕ) : ℝ := ∏ i ∈ I, sg (champ (p.eval (n + i)))
lemma gg_abs (p : Polynomial ℕ) (I : Finset ℕ) (n : ℕ) : |gg p I n| ≤ 1 := by
  unfold gg; rw [abs_prod]; exact prod_le_one (fun _ _ => abs_nonneg _) fun i _ => sg_champ_abs _

lemma t_large (D : ℕ) (Cp B : ℝ) (hC : 0 < Cp) (hB : 0 < B) : ∃ L0 : ℕ, 1 ≤ L0 ∧ ∀ L ≥ L0, ∀ t : ℕ, (2:ℝ) ^ (L - 1) ≤ Cp * (t:ℝ) ^ (D + 1) → B * L ≤ t := by
  obtain ⟨L0, hL0⟩ := eventually_atTop.1 (ev_small (D + 1) 2 (1 / (2 * Cp * B ^ (D + 1))) (by norm_num) (by positivity))
  refine ⟨L0 + 1, by omega, fun L hL t ht => ?_⟩
  have e := hL0 L (by omega)
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at e
  have h2L : (2:ℝ) ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
  have h5 : (B * L) ^ (D + 1) ≤ (t:ℝ) ^ (D + 1) := by
    rw [mul_pow]
    have : Cp * (B ^ (D + 1) * (L:ℝ) ^ (D + 1)) ≤ Cp * (t:ℝ) ^ (D + 1) := by
      rw [h2L] at e; linarith
    exact le_of_mul_le_mul_left this hC
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega)).1 h5

lemma blk (p : Polynomial ℕ) (D : ℕ) (hp : p.natDegree = D + 1) (k : ℕ) (Cp ε : ℝ) (hC : 0 < Cp) (hε : 0 < ε) :
    ∃ L0 : ℕ, ∀ L ≥ L0, ∀ (I : Finset ℕ) (s t : ℕ), I.Nonempty → I ⊆ range k → s ≤ t → (2:ℝ) ^ (L - 1) ≤ Cp * (t:ℝ) ^ (D + 1) →
      (∀ n, s ≤ n → n < t → ∀ i < k, AA L ≤ p.eval (n + i) ∧ p.eval (n + i) < AA (L + 1)) → |∑ n ∈ Ico s t, gg p I n| ≤ ε * t := by
  classical
  obtain ⟨L1, hL1, h1⟩ := inner p D hp k Cp (ε / 4) (ε / 4) hC (by positivity) (by positivity)
  obtain ⟨L2, hL2, h2⟩ := t_large D Cp (8 / ε) hC (by positivity)
  refine ⟨L1 + L2, fun L hL I s t hI hIk hst ht hblk => ?_⟩
  obtain ⟨B, hB, hBc⟩ := h1 L (by omega)
  have hLt := h2 L (by omega) t ht
  have hLt' : 2 * (L:ℝ) ≤ ε / 4 * t := by
    have : 8 / ε * L = 8 * L / ε := by ring
    rw [this, div_le_iff₀ hε] at hLt; linarith
  have hLn : 1 ≤ L := by omega
  have hsd := Nat.div_add_mod s L
  have hsm := Nat.mod_lt s hLn
  have htd := Nat.div_add_mod t L
  have htm := Nat.mod_lt t hLn
  set m0 := s / L + 1 with hm0
  have hm0L : L * m0 = L * (s / L) + L := by rw [hm0]; ring
  by_cases hc : t ≤ L * m0
  · refine (abs_sum_Ico _ (gg_abs p I) s t).trans ?_
    have : ((t - s : ℕ) : ℝ) ≤ L := by exact_mod_cast (by omega : t - s ≤ L)
    have hLr : (0:ℝ) ≤ L := by positivity
    have hεt : 0 ≤ ε * t := by positivity
    linarith
  push Not at hc
  set M := t / L - m0 with hM
  have hle : m0 ≤ t / L := by rw [Nat.le_div_iff_mul_le hLn, mul_comm]; exact hc.le
  have hLM : L * m0 + L * M = L * (t / L) := by rw [← mul_add, hM, Nat.add_sub_cancel' hle]
  have hsplit : ∑ n ∈ Ico s t, gg p I n = ∑ n ∈ Ico s (L * m0), gg p I n + ∑ n ∈ Ico (L * m0) (L * m0 + L * M), gg p I n + ∑ n ∈ Ico (L * m0 + L * M) t, gg p I n := by
    rw [sum_Ico_consecutive _ (by omega) (by omega), sum_Ico_consecutive _ (by omega) (by omega)]
  have b1 := abs_sum_Ico _ (gg_abs p I) s (L * m0)
  have b3 := abs_sum_Ico _ (gg_abs p I) (L * m0 + L * M) t
  have b1' : ((L * m0 - s : ℕ) : ℝ) ≤ L := by exact_mod_cast (by omega : L * m0 - s ≤ L)
  have b3' : ((t - (L * m0 + L * M) : ℕ) : ℝ) ≤ L := by exact_mod_cast (by omega : t - (L * m0 + L * M) ≤ L)
  have hLMt : (L:ℝ) * M ≤ t := by exact_mod_cast (by omega : L * M ≤ t)
  have hmid : ∑ n ∈ Ico (L * m0) (L * m0 + L * M), gg p I n = ∑ c ∈ range L, ∑ m ∈ range M, ∏ i ∈ I, sg (champ (p.eval (L * (m0 + m) + c + i))) := by
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, sum_classes]
    refine sum_congr rfl fun c _ => sum_congr rfl fun m _ => ?_
    unfold gg
    rw [show L * m0 + (L * m + c) = L * (m0 + m) + c by ring]
  have hcls : ∀ c, |∑ m ∈ range M, ∏ i ∈ I, sg (champ (p.eval (L * (m0 + m) + c + i)))| ≤ M := by
    intro c
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ m ∈ range M, (1:ℝ) := sum_le_sum fun m _ => gg_abs p I (L * (m0 + m) + c)
      _ = M := by simp
  have hmidb : |∑ n ∈ Ico (L * m0) (L * m0 + L * M), gg p I n| ≤ ε / 2 * t := by
    rw [hmid]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    by_cases hδ : ε / 4 * t ≤ L * M
    · calc _ ≤ ∑ c ∈ range L, ((if c ∈ B then (M:ℝ) else 0) + ε / 4 * M) := by
            refine sum_le_sum fun c hcL => ?_
            rw [mem_range] at hcL
            have hM0 : 0 ≤ ε / 4 * (M:ℝ) := by positivity
            by_cases hcB : c ∈ B
            · rw [if_pos hcB]; have := hcls c; linarith
            · rw [if_neg hcB, zero_add]
              refine hBc c hcL hcB I m0 M t hI hIk hδ ht fun m hm i hi => ?_
              have h3 : L * m + L ≤ L * M := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hm
              have h4 : L * (m0 + m) = L * m0 + L * m := by ring
              exact hblk _ (by omega) (by omega) i hi
        _ = ((range L).filter (fun c => c ∈ B)).card * (M:ℝ) + L * (ε / 4 * M) := by
            rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]
        _ ≤ ε / 4 * L * M + L * (ε / 4 * M) := by
            have h5 : (((range L).filter (fun c => c ∈ B)).card : ℝ) ≤ ε / 4 * L := by
              refine le_trans ?_ hB
              exact_mod_cast card_le_card (fun x hx => (mem_filter.1 hx).2)
            have := mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg (α := ℝ) M)
            linarith
        _ = ε / 2 * (L * M) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hLMt (by positivity)
    · push Not at hδ
      calc _ ≤ ∑ c ∈ range L, (M:ℝ) := sum_le_sum fun c _ => hcls c
        _ = L * M := by rw [sum_const, card_range, nsmul_eq_mul]
        _ ≤ ε / 2 * t := by have : 0 ≤ ε * t := (by positivity); linarith
  rw [hsplit]
  have a1 := abs_add_le (∑ n ∈ Ico s (L * m0), gg p I n + ∑ n ∈ Ico (L * m0) (L * m0 + L * M), gg p I n) (∑ n ∈ Ico (L * m0 + L * M) t, gg p I n)
  have a2 := abs_add_le (∑ n ∈ Ico s (L * m0), gg p I n) (∑ n ∈ Ico (L * m0) (L * m0 + L * M), gg p I n)
  have : 0 ≤ ε * t := by positivity
  linarith

/-- Abstract gluing over a geometrically growing sequence of breakpoints. -/
lemma glue (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) (b : ℕ → ℕ) (hb : Monotone b) (hbt : Tendsto b atTop atTop) (E L1 : ℕ)
    (hgrow : ∀ L ≥ L1, 2 * b L ≤ b (L + E))
    (h : ∀ ε : ℝ, 0 < ε → ∃ L0, ∀ L ≥ L0, ∀ N, b L ≤ N → N ≤ b (L + 1) → |∑ n ∈ Ico (b L) N, f n| ≤ ε * N) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, f n) / N) atTop (𝓝 0) := by
  have hS : ∀ L0 ≥ L1, ∀ j, ∑ i ∈ range j, (b (L0 + i + 1) : ℝ) ≤ 2 * (E + 1) * b (L0 + j) := by
    intro L0 hL0 j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      by_cases hj : j ≤ E + 1
      · calc _ ≤ ∑ i ∈ range j, (b (L0 + j) : ℝ) := sum_le_sum fun i hi => by
              rw [mem_range] at hi
              exact_mod_cast hb (by omega)
          _ = j * b (L0 + j) := by rw [sum_const, card_range, nsmul_eq_mul]
          _ ≤ 2 * (E + 1) * b (L0 + j) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have : (j:ℝ) ≤ E + 1 := by exact_mod_cast hj
              have hE : (0:ℝ) ≤ E := by positivity
              linarith
      · push Not at hj
        obtain ⟨w, rfl⟩ : ∃ w, j = w + (E + 1) := ⟨j - (E + 1), by omega⟩
        rw [sum_range_add]
        have h1 := ih w (by omega)
        have h2 : ∑ x ∈ range (E + 1), (b (L0 + (w + x) + 1) : ℝ) ≤ (E + 1) * b (L0 + (w + (E + 1))) := by
          calc _ ≤ ∑ i ∈ range (E + 1), (b (L0 + (w + (E + 1))) : ℝ) := sum_le_sum fun i hi => by
                rw [mem_range] at hi
                exact_mod_cast hb (by omega)
            _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
        have h3 : 2 * (b (L0 + w) : ℝ) ≤ b (L0 + (w + (E + 1))) := by
          have h4 := hgrow (L0 + w) (by omega)
          have h5 : b (L0 + w + E) ≤ b (L0 + (w + (E + 1))) := hb (by omega)
          exact_mod_cast h4.trans h5
        have hE : (0:ℝ) ≤ (E:ℝ) + 1 := by positivity
        nlinarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε' : ℝ := ε / (4 * (2 * (E + 1) + 1)) with hε'
  have hε'0 : 0 < ε' := by rw [hε']; positivity
  obtain ⟨L2, hL2⟩ := h ε' hε'0
  set L0 := max L1 L2 with hL0
  obtain ⟨N1, hN1⟩ : ∃ N1 : ℕ, 4 * (b L0 + 1 : ℝ) / ε ≤ N1 := exists_nat_ge _
  refine ⟨max N1 (b L0) + 1, fun N hN => ?_⟩
  have hbN : b L0 ≤ N := by have := le_max_right N1 (b L0); omega
  have hNN1 : N1 ≤ N := by have := le_max_left N1 (b L0); omega
  have hNr : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  -- locate N
  have hex : ∃ j, N < b (L0 + j + 1) := by
    obtain ⟨L, hL⟩ := (hbt.eventually_gt_atTop N).exists_forall_of_atTop
    exact ⟨L, hL _ (by omega)⟩
  classical
  set j := Nat.find hex with hj
  have hj1 := Nat.find_spec hex
  rw [← hj] at hj1
  have hj2 : b (L0 + j) ≤ N := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0]; exact hbN
    · have := Nat.find_min hex (m := j - 1) (by omega)
      rw [not_lt, show L0 + (j - 1) + 1 = L0 + j by omega] at this; exact this
  have hpieces : ∀ i, |∑ n ∈ range (b (L0 + i)), f n| ≤ b L0 + ε' * ∑ x ∈ range i, (b (L0 + x + 1) : ℝ) := by
    intro i
    induction i with
    | zero =>
      have := abs_sum_Ico f hf 0 (b L0)
      rw [← range_eq_Ico] at this
      simpa using this
    | succ i ih =>
      have e : ∑ n ∈ range (b (L0 + (i + 1))), f n = ∑ n ∈ range (b (L0 + i)), f n + ∑ n ∈ Ico (b (L0 + i)) (b (L0 + i + 1)), f n := by
        rw [sum_range_add_sum_Ico _ (hb (by omega))]; rfl
      rw [e, sum_range_succ]
      have := hL2 (L0 + i) (by have := le_max_right L1 L2; omega) (b (L0 + i + 1)) (hb (by omega)) le_rfl
      refine (abs_add_le _ _).trans ?_
      linarith
  have hlast := hL2 (L0 + j) (by have := le_max_right L1 L2; omega) N hj2 hj1.le
  have hgeo := hS L0 (le_max_left _ _) j
  have hp := hpieces j
  have hbj : (b (L0 + j) : ℝ) ≤ N := by exact_mod_cast hj2
  have htot : |∑ n ∈ range N, f n| ≤ b L0 + ε' * (2 * (E + 1) * N) + ε' * N := by
    rw [← sum_range_add_sum_Ico _ hj2]
    refine (abs_add_le _ _).trans ?_
    have hE : (0:ℝ) ≤ 2 * ((E:ℝ) + 1) := by positivity
    have h6 : ε' * ∑ x ∈ range j, (b (L0 + x + 1) : ℝ) ≤ ε' * (2 * (E + 1) * N) := by
      refine mul_le_mul_of_nonneg_left ?_ hε'0.le
      exact hgeo.trans (mul_le_mul_of_nonneg_left hbj hE)
    linarith
  have h7 : ε' * (2 * (E + 1) * N) + ε' * N = ε / 4 * N := by rw [hε']; field_simp
  have h8 : 4 * (b L0 + 1 : ℝ) ≤ ε * N := by
    have : 4 * (b L0 + 1 : ℝ) / ε ≤ N := hN1.trans (by exact_mod_cast hNN1)
    rw [div_le_iff₀ hε] at this; linarith
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hNr, div_lt_iff₀ hNr]
  have : 0 < ε * N := by positivity
  linarith

lemma eval_upper (p : Polynomial ℕ) (t x : ℕ) (hx : 1 ≤ x) : p.eval (x * t) ≤ x ^ p.natDegree * p.eval t := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mem_range] at hi
  rw [mul_pow]
  calc p.coeff i * (x ^ i * t ^ i) ≤ p.coeff i * (x ^ p.natDegree * t ^ i) := by
        refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hx (by omega)))
    _ = _ := by ring

lemma eval_mono (p : Polynomial ℕ) : Monotone (fun n => p.eval n) := by
  intro x y h
  simp only [Polynomial.eval_eq_sum_range]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

lemma eval_ge (p : Polynomial ℕ) (hp : 0 < p.natDegree) (n : ℕ) : n ≤ p.eval n := by
  rw [Polynomial.eval_eq_sum_range]
  have h1 : p.coeff p.natDegree * n ^ p.natDegree ≤ ∑ i ∈ range (p.natDegree + 1), p.coeff i * n ^ i :=
    single_le_sum (f := fun i => p.coeff i * n ^ i) (fun _ _ => Nat.zero_le _) (self_mem_range_succ _)
  refine le_trans ?_ h1
  have hc : 1 ≤ p.coeff p.natDegree := by
    have : p.leadingCoeff ≠ 0 := by rw [Ne, Polynomial.leadingCoeff_eq_zero]; rintro rfl; simp at hp
    exact Nat.one_le_iff_ne_zero.2 this
  calc n ≤ n ^ p.natDegree := Nat.le_self_pow (by omega) n
    _ ≤ _ := Nat.le_mul_of_pos_left _ hc

theorem walsh (p : Polynomial ℕ) (hp : 0 < p.natDegree) (k : ℕ) (I : Finset ℕ) (hI : I.Nonempty) (hIk : I ⊆ range k) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, gg p I n) / N) atTop (𝓝 0) := by
  classical
  obtain ⟨D, hD⟩ : ∃ D, p.natDegree = D + 1 := ⟨p.natDegree - 1, by omega⟩
  have hex : ∀ L, ∃ n, AA L ≤ p.eval n := fun L => ⟨AA L, eval_ge p hp _⟩
  set b : ℕ → ℕ := fun L => Nat.find (hex L) with hb
  have hb1 : ∀ L, AA L ≤ p.eval (b L) := fun L => Nat.find_spec (hex L)
  have hb2 : ∀ L n, n < b L → p.eval n < AA L := fun L n hn => not_le.1 (Nat.find_min (hex L) hn)
  have hb3 : ∀ L n, AA L ≤ p.eval n → b L ≤ n := fun L n hn => Nat.find_min' (hex L) hn
  have hbm : Monotone b := fun x y h => hb3 x _ ((AA_mono h).trans (hb1 y))
  have hAt : Tendsto AA atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_id (α := ℕ) (x := atTop))
    filter_upwards [eventually_ge_atTop 3] with L hL
    have h1 := AA_lower L hL
    have h2 : L - 1 < 2 ^ (L - 1) := Nat.lt_two_pow_self
    simp only [id]; omega
  have hbt : Tendsto b atTop atTop := by
    rw [tendsto_atTop]
    intro n
    filter_upwards [hAt.eventually_gt_atTop (p.eval n)] with L hL
    by_contra hc
    push Not at hc
    have := eval_mono p hc.le
    have h3 := hb1 L
    simp only at this; omega
  have hC0 : 0 < p.eval 1 := lt_of_lt_of_le one_pos (eval_ge p hp 1)
  have hCr : (0:ℝ) < ((p.eval 1 : ℕ) : ℝ) := by exact_mod_cast hC0
  obtain ⟨Lb, hLb⟩ := (hbt.eventually_ge_atTop 2).exists_forall_of_atTop
  refine glue (gg p I) (gg_abs p I) b hbm hbt (2 * (D + 1)) (Lb + 2) (fun L hL => ?_) fun ε hε => ?_
  · have hbL : 2 ≤ b L := hLb L (by omega)
    by_contra hc
    push Not at hc
    have h1 : p.eval (2 * b L - 1) < AA (L + 2 * (D + 1)) → False := fun _ => by
      have h2 := hb1 (L + 2 * (D + 1))
      have h3 : p.eval (b (L + 2 * (D + 1))) ≤ p.eval (3 * (b L - 1)) := eval_mono p (by omega)
      have h4 := eval_upper p (b L - 1) 3 (by norm_num)
      have h5 := hb2 L (b L - 1) (by omega)
      have h6 := AA_pow L (2 * (D + 1)) (by omega)
      rw [hD] at h4
      have h7 : 3 ^ (D + 1) * p.eval (b L - 1) < 3 ^ (D + 1) * AA L := Nat.mul_lt_mul_of_pos_left h5 (by positivity)
      have h8 : 3 ^ (D + 1) * AA L ≤ 2 ^ (2 * (D + 1)) * AA L := by
        refine Nat.mul_le_mul_right _ ?_
        rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
      omega
    refine h1 ?_
    have h3 : p.eval (2 * b L - 1) ≤ p.eval (3 * (b L - 1)) := eval_mono p (by omega)
    have h4 := eval_upper p (b L - 1) 3 (by norm_num)
    have h5 := hb2 L (b L - 1) (by omega)
    have h6 := AA_pow L (2 * (D + 1)) (by omega)
    rw [hD] at h4
    have h7 : 3 ^ (D + 1) * p.eval (b L - 1) < 3 ^ (D + 1) * AA L := Nat.mul_lt_mul_of_pos_left h5 (by positivity)
    have h8 : 3 ^ (D + 1) * AA L ≤ 2 ^ (2 * (D + 1)) * AA L := by
      refine Nat.mul_le_mul_right _ ?_
      rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
    omega
  · obtain ⟨L0, hL0⟩ := blk p D hD k ((p.eval 1 : ℕ) : ℝ) (ε / 2) hCr (by positivity)
    obtain ⟨K, hK⟩ : ∃ K : ℕ, 2 * (k:ℝ) / ε ≤ K := exists_nat_ge _
    obtain ⟨Lk, hLk⟩ := (hbt.eventually_ge_atTop (K + 1)).exists_forall_of_atTop
    refine ⟨L0 + Lk + 3, fun L hL N h1 h2 => ?_⟩
    have hbK := hLk L (by omega)
    have hkN : (k:ℝ) ≤ ε / 2 * N := by
      have : 2 * (k:ℝ) / ε ≤ N := hK.trans (by exact_mod_cast (by omega : K ≤ N))
      rw [div_le_iff₀ hε] at this; linarith
    have hεN : 0 ≤ ε / 2 * N := by positivity
    by_cases hc : N ≤ b L + k
    · refine (abs_sum_Ico _ (gg_abs p I) _ _).trans ?_
      have : ((N - b L : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : N - b L ≤ k)
      linarith
    push Not at hc
    set t := N - k with ht
    have hbt' : b L ≤ t := by omega
    have hpt : (2:ℝ) ^ (L - 1) ≤ ((p.eval 1 : ℕ) : ℝ) * (t:ℝ) ^ (D + 1) := by
      have g1 := AA_lower L (by omega)
      have g2 := (hb1 L).trans (eval_mono p hbt')
      have g3 := eval_upper p 1 t (by omega)
      rw [mul_one, hD] at g3
      have : 2 ^ (L - 1) ≤ p.eval 1 * t ^ (D + 1) := by
        simp only at g2
        rw [mul_comm (p.eval 1)]; omega
      exact_mod_cast this
    have hmain := hL0 L (by omega) I (b L) t hI hIk hbt' hpt (fun n hn1 hn2 i hi => ⟨(hb1 L).trans (eval_mono p (by omega)), hb2 (L + 1) _ (by omega)⟩)
    rw [← sum_Ico_consecutive _ hbt' (by omega : t ≤ N)]
    have hend := abs_sum_Ico _ (gg_abs p I) t N
    have hend' : ((N - t : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : N - t ≤ k)
    have htN : ε / 2 * (t:ℝ) ≤ ε / 2 * N := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact_mod_cast (by omega : t ≤ N)
    refine (abs_add_le _ _).trans ?_
    linarith

lemma indic (c w : ℕ) (hc : c ≤ 1) (hw : w ≤ 1) : (if c = w then (1:ℝ) else 0) = (1 + sg w * sg c) / 2 := by
  unfold sg
  interval_cases c <;> interval_cases w <;> norm_num

theorem normal (p : Polynomial ℕ) (hp : 0 < p.natDegree) (k : ℕ) (w : Fin k → Fin 2) :
    Tendsto (fun N : ℕ => (((range N).filter (fun n => ∀ i : Fin k, comp p (n + i) = (w i : ℕ))).card : ℝ) / N) atTop (𝓝 ((1 : ℝ) / 2 ^ k)) := by
  classical
  set W : ℕ → ℕ := fun i => if h : i < k then (w ⟨i, h⟩ : ℕ) else 0 with hW
  have hW1 : ∀ i, W i ≤ 1 := by
    intro i; simp only [hW]; split_ifs
    · have := (w ⟨i, by assumption⟩).2; omega
    · omega
  have hind : ∀ n, (if ∀ i : Fin k, comp p (n + i) = (w i : ℕ) then (1:ℝ) else 0) = 1 / 2 ^ k * ∑ I ∈ (range k).powerset, (∏ i ∈ I, sg (W i)) * gg p I n := by
    intro n
    have e1 : (if ∀ i : Fin k, comp p (n + i) = (w i : ℕ) then (1:ℝ) else 0) = ∏ i ∈ range k, (if comp p (n + i) = W i then (1:ℝ) else 0) := by
      rw [prod_ite_zero]
      have : (∀ i : Fin k, comp p (n + i) = (w i : ℕ)) ↔ ∀ i ∈ range k, comp p (n + i) = W i := by
        constructor
        · intro h i hi
          rw [mem_range] at hi
          simp only [hW, dif_pos hi]; exact h ⟨i, hi⟩
        · intro h i
          have := h i (mem_range.2 i.2)
          simpa only [hW, dif_pos i.2] using this
      simp only [this, prod_const_one]
    have e2 : ∀ i ∈ range k, (if comp p (n + i) = W i then (1:ℝ) else 0) = (1 + sg (W i) * sg (champ (p.eval (n + i)))) / 2 := fun i _ => indic _ _ (champ_le _) (hW1 i)
    rw [e1, prod_congr rfl e2, prod_div_distrib, prod_const, card_range, prod_one_add]
    rw [div_eq_mul_inv, mul_comm, one_div]
    congr 1
    refine sum_congr rfl fun I _ => ?_
    rw [prod_mul_distrib]; rfl
  have hsum : ∀ N : ℕ, (((range N).filter (fun n => ∀ i : Fin k, comp p (n + i) = (w i : ℕ))).card : ℝ) / N
      = 1 / 2 ^ k * ∑ I ∈ (range k).powerset, (∏ i ∈ I, sg (W i)) * ((∑ n ∈ range N, gg p I n) / N) := by
    intro N
    rw [card_filter]
    push_cast
    rw [sum_congr rfl fun n _ => hind n, ← mul_sum, sum_comm, mul_div_assoc, sum_div]
    congr 1
    refine sum_congr rfl fun I _ => ?_
    rw [← mul_sum, mul_div_assoc]
  simp_rw [hsum]
  have hlim : ∀ I ∈ (range k).powerset, Tendsto (fun N : ℕ => (∏ i ∈ I, sg (W i)) * ((∑ n ∈ range N, gg p I n) / N)) atTop (𝓝 (if I = ∅ then 1 else 0)) := by
    intro I hI
    rw [mem_powerset] at hI
    split_ifs with h
    · subst h
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      have : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      simp [gg, this]
    · have := (walsh p hp k I (nonempty_iff_ne_empty.2 h) hI).const_mul (∏ i ∈ I, sg (W i))
      rwa [mul_zero] at this
  have := (tendsto_finsetSum _ hlim).const_mul ((1:ℝ) / 2 ^ k)
  rw [sum_ite_eq' , if_pos (empty_mem_powerset _), mul_one] at this
  exact this
end ChNorm

theorem OMA.solution : type_of% @OMA.S_mo_501598.main := by
  intro p hp k w
  exact ChNorm.normal p hp k w
