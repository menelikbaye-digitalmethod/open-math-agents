import OMAStatements.S_mo_513670
import Mathlib

namespace OMA.P513670
open OMA.S_mo_513670

lemma chooseQ_zero_right (q : ℝ) : ∀ n, chooseQ q n 0 = 1 := by
  intro n
  cases n <;> simp [chooseQ]

lemma chooseQ_eq_zero (q : ℝ) : ∀ n k, n < k → chooseQ q n k = 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    cases k with
    | zero => omega
    | succ k => simp [chooseQ]
  | succ n ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k => rw [chooseQ, ih k (by omega), ih (k+1) (by omega)]; simp

lemma chooseQ_succ (q : ℝ) (n k : ℕ) :
    chooseQ q (n+1) (k+1) = chooseQ q n k + q^(k+1) * chooseQ q n (k+1) := by
  rw [chooseQ]

lemma A_of_C (q : ℝ) (n : ℕ)
    (hC : ∀ j, (q^j - q^n) * chooseQ q n j = q^j * (1 - q^(j+1)) * chooseQ q n (j+1)) :
    ∀ j, (q^j - q^(n+1)) * chooseQ q (n+1) j = q^j * (1 - q^(n+1)) * chooseQ q n j := by
  intro j
  cases j with
  | zero => rw [chooseQ_zero_right, chooseQ_zero_right]; ring
  | succ i =>
    rw [chooseQ_succ]
    linear_combination q * hC i

lemma absorb (q : ℝ) : ∀ n : ℕ,
    (∀ j, (1 - q^(j+1)) * chooseQ q (n+1) (j+1) = (1 - q^(n+1)) * chooseQ q n j) ∧
    (∀ j, (q^j - q^n) * chooseQ q n j = q^j * (1 - q^(j+1)) * chooseQ q n (j+1)) ∧
    (∀ j, (q^j - q^(n+1)) * chooseQ q (n+1) j = q^j * (1 - q^(n+1)) * chooseQ q n j) := by
  intro n
  induction n with
  | zero =>
    have hC : ∀ j, (q^j - q^0) * chooseQ q 0 j = q^j * (1 - q^(j+1)) * chooseQ q 0 (j+1) := by
      intro j
      cases j with
      | zero => simp [chooseQ]
      | succ i => simp [chooseQ]
    refine ⟨?_, hC, A_of_C q 0 hC⟩
    intro j
    rw [chooseQ_succ]
    cases j with
    | zero => simp [chooseQ]
    | succ i => simp [chooseQ]
  | succ n ih =>
    obtain ⟨hB, hC, hA⟩ := ih
    have hC' : ∀ j, (q^j - q^(n+1)) * chooseQ q (n+1) j
        = q^j * (1 - q^(j+1)) * chooseQ q (n+1) (j+1) := by
      intro j
      linear_combination hA j - q^j * hB j
    refine ⟨?_, hC', A_of_C q (n+1) hC'⟩
    intro j
    rw [chooseQ_succ q (n+1) j]
    linear_combination q^(j+1) * hB j - q * hA j

lemma weight_succ (q : ℝ) (j : ℕ) :
    weight q (j+1) = weight q j * ((-(q ^ j)) * (1 - q ^ (j + 1)) ^ 2) := by
  unfold weight
  rw [Finset.prod_range_succ]

lemma weight_zero (q : ℝ) : weight q 0 = 1 := by
  unfold weight; simp

lemma tailT_zero (q : ℝ) (w r s : ℕ) : tailT q w r s 0 = 1 := by
  unfold tailT
  rw [weight_zero, chooseQ_zero_right, chooseQ_zero_right, chooseQ_zero_right]; ring

def V (q : ℝ) (w r s : ℕ) : ℕ → ℝ
  | 0 => 0
  | i+1 => weight q (i+1) * chooseQ q w i * chooseQ q (r+1) (i+1) * chooseQ q s (i+1)

lemma term_tel (q : ℝ) (w r s j : ℕ) :
    tailT q (w+1) (r+1) s j - q^(r+1) * tailT q w (r+1) s j
      - (1 - q^(r+1)) * q^s * tailT q w r s j = V q w r s j - V q w r s (j+1) := by
  have hA := (absorb q r).2.2 j
  have hB := (absorb q r).1 j
  have hC := (absorb q s).2.1 j
  cases j with
  | zero =>
    simp only [tailT, V, weight_succ, weight_zero, chooseQ_zero_right, pow_zero] at hA hB hC ⊢
    linear_combination (1 - q^(r+1)) * hC
      - (1 - q^(0+1)) * chooseQ q s (0+1) * hB
  | succ i =>
    simp only [tailT, V]
    rw [chooseQ_succ q w i, weight_succ q (i+1)]
    linear_combination weight q (i+1) * chooseQ q w (i+1) * chooseQ q s (i+1) * hA
      + weight q (i+1) * chooseQ q w (i+1) * (1 - q^(r+1)) * chooseQ q r (i+1) * hC
      - weight q (i+1) * chooseQ q w (i+1) * q^(i+1) * (1 - q^(i+1+1)) * chooseQ q s (i+1+1) * hB

lemma sum_rec (q : ℝ) (w r s N : ℕ) (hN : w + 2 ≤ N) :
    ∑ j ∈ Finset.range N, tailT q (w+1) (r+1) s j
      = q^(r+1) * ∑ j ∈ Finset.range N, tailT q w (r+1) s j
        + (1 - q^(r+1)) * q^s * ∑ j ∈ Finset.range N, tailT q w r s j := by
  have h := Finset.sum_range_sub' (V q w r s) N
  have hV : V q w r s N = 0 := by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    simp only [V]
    rw [chooseQ_eq_zero q w M (by omega)]; ring
  have h2 : ∑ j ∈ Finset.range N, (tailT q (w+1) (r+1) s j - q^(r+1) * tailT q w (r+1) s j
      - (1 - q^(r+1)) * q^s * tailT q w r s j) = 0 := by
    rw [Finset.sum_congr rfl (fun j _ => term_tel q w r s j), h, hV]; simp [V]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
  linear_combination h2

lemma sum_one (q : ℝ) (w r s N : ℕ) (hN : 1 ≤ N) (h0 : ∀ j, 1 ≤ j → tailT q w r s j = 0) :
    ∑ j ∈ Finset.range N, tailT q w r s j = 1 := by
  rw [Finset.sum_eq_single 0, tailT_zero]
  · intro j _ hj; exact h0 j (by omega)
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

lemma main_aux (q : ℝ) : ∀ w r s N, w + 2 ≤ N →
    huntingGF q w r s = ∑ j ∈ Finset.range N, tailT q w r s j := by
  intro w
  induction w with
  | zero =>
    intro r s N hN
    rw [sum_one q 0 r s N (by omega)]
    · simp [huntingGF]
    · intro j hj; unfold tailT; rw [chooseQ_eq_zero q 0 j (by omega)]; ring
  | succ w ih =>
    intro r s N hN
    cases r with
    | zero =>
      rw [sum_one q (w+1) 0 s N (by omega)]
      · simp [huntingGF]
      · intro j hj; unfold tailT; rw [chooseQ_eq_zero q 0 j (by omega)]; ring
    | succ r =>
      rw [huntingGF, ih (r+1) s N (by omega), ih r s N (by omega), sum_rec q w r s N (by omega)]

lemma part1 (q : ℝ) (w r s : ℕ) :
    huntingGF q w r s = ∑ j ∈ Finset.range (min w (min r s) + 1), tailT q w r s j := by
  rw [main_aux q w r s (w+2) le_rfl]
  symm
  apply Finset.sum_subset
  · intro j hj
    rw [Finset.mem_range] at hj ⊢
    have := min_le_left w (min r s)
    omega
  · intro j _ hj
    rw [Finset.mem_range, not_lt] at hj
    unfold tailT
    by_cases h1 : w < j
    · rw [chooseQ_eq_zero q w j h1]; ring
    by_cases h2 : r < j
    · rw [chooseQ_eq_zero q r j h2]; ring
    have h3 : s < j := by
      rcases le_total r s with h | h
      · rw [min_eq_left h] at hj
        rcases le_total w r with h' | h'
        · rw [min_eq_left h'] at hj; omega
        · rw [min_eq_right h'] at hj; omega
      · rw [min_eq_right h] at hj
        rcases le_total w s with h' | h'
        · rw [min_eq_left h'] at hj; omega
        · rw [min_eq_right h'] at hj; omega
    rw [chooseQ_eq_zero q s j h3]; ring

end OMA.P513670

namespace OMA.Q513670
open OMA.S_mo_513670

lemma q_half : ((1:ℝ)/16)^((1:ℝ)/2) = 1/4 := by
  rw [show ((1:ℝ)/16) = (1/4)^(2:ℕ) by norm_num, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num)]
  norm_num

lemma q_quarter : ((1:ℝ)/16)^((1:ℝ)/4) = 1/2 := by
  rw [show ((1:ℝ)/16) = (1/2)^(4:ℕ) by norm_num, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num)]
  norm_num

lemma f_zero (h : ℕ) (hh : 2 ≤ h) : realProductTerm (1 / 16) 1 (1 / 2) (1 / 2) h = 0 := by
  unfold realProductTerm
  rw [Finset.prod_eq_zero (i := 1) (Finset.mem_range.2 (by omega)) (by simp)]
  simp

lemma f_supp : ∀ h ∉ Finset.range 2, realProductTerm (1 / 16) 1 (1 / 2) (1 / 2) h = 0 := by
  intro h hh
  rw [Finset.mem_range, not_lt] at hh
  exact f_zero h hh

lemma f_summable : Summable (realProductTerm (1 / 16) 1 (1 / 2) (1 / 2)) :=
  summable_of_ne_finset_zero f_supp

lemma f_tsum : realGenerating (1 / 16) 1 (1 / 2) (1 / 2) = 7 / 16 := by
  unfold realGenerating
  rw [tsum_eq_sum f_supp]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  unfold realProductTerm
  simp only [Finset.prod_range_zero, Finset.prod_range_one, Nat.cast_zero, Nat.cast_one]
  norm_num

lemma g_succ (h : ℕ) : realProductTerm (1 / 16) (1 / 2) (1 / 2) 1 (h+1) =
    realProductTerm (1 / 16) (1 / 2) (1 / 2) 1 h *
      ((((1:ℝ)/16)^((h:ℝ) + 1/2) - 1/16)^2 / (1 - ((1:ℝ)/16)^(h+1))) := by
  unfold realProductTerm
  rw [Finset.prod_range_succ]
  have hA : ((1:ℝ)/16)^(((1:ℝ)/2 - ((h+1 : ℕ) : ℝ)) * ((1:ℝ)/2 - ((h+1 : ℕ) : ℝ)) + 1 * ((h+1 : ℕ) : ℝ))
      = ((1:ℝ)/16)^(((1:ℝ)/2 - (h : ℝ)) * ((1:ℝ)/2 - (h : ℝ)) + 1 * (h : ℝ))
        * (((1:ℝ)/16)^((h:ℝ) + 1/2) * ((1:ℝ)/16)^((h:ℝ) + 1/2)) := by
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    first | (push_cast; done) | (push_cast; ring)
  have ht : ((1:ℝ)/16)^((h:ℝ) + 1/2) * ((1:ℝ)/16)^((1:ℝ)/2 - (h:ℝ)) = 1/16 := by
    rw [← Real.rpow_add (by norm_num), show ((h:ℝ) + 1/2 + (1/2 - (h:ℝ))) = 1 by ring,
      Real.rpow_one]
  have key : ((1:ℝ)/16)^((h:ℝ) + 1/2) - 1/16
      = ((1:ℝ)/16)^((h:ℝ) + 1/2) * (1 - ((1:ℝ)/16)^((1:ℝ)/2 - (h:ℝ))) := by
    linear_combination ht
  rw [hA, key]
  ring

lemma g_nonneg (h : ℕ) : 0 ≤ realProductTerm (1 / 16) (1 / 2) (1 / 2) 1 h := by
  unfold realProductTerm
  apply mul_nonneg (Real.rpow_nonneg (by norm_num) _)
  apply Finset.prod_nonneg
  intro i _
  apply div_nonneg (mul_self_nonneg _)
  have : ((1:ℝ)/16)^(i+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

lemma g_ratio (h : ℕ) : realProductTerm (1 / 16) (1 / 2) (1 / 2) 1 (h+1) ≤
    15/16 * realProductTerm (1 / 16) (1 / 2) (1 / 2) 1 h := by
  rw [g_succ, mul_comm (15/16 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (g_nonneg h)
  have hv : ((1:ℝ)/16)^(h+1) ≤ 1/16 := by
    calc ((1:ℝ)/16)^(h+1) ≤ ((1:ℝ)/16)^1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1/16 := by norm_num
  have hu0 : 0 < ((1:ℝ)/16)^((h:ℝ) + 1/2) := Real.rpow_pos_of_pos (by norm_num) _
  have hu1 : ((1:ℝ)/16)^((h:ℝ) + 1/2) ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg hu0.le (sub_nonneg.2 hu1)]

lemma g_summable : Summable (realProductTerm (1 / 16) (1 / 2) (1 / 2) 1) := by
  apply summable_of_ratio_norm_eventually_le (r := 15/16) (by norm_num)
  apply Filter.Eventually.of_forall
  intro h
  rw [Real.norm_of_nonneg (g_nonneg _), Real.norm_of_nonneg (g_nonneg _)]
  exact g_ratio h

lemma g_tsum : 1/2 ≤ realGenerating (1 / 16) (1 / 2) (1 / 2) 1 := by
  unfold realGenerating
  have h0 : realProductTerm (1 / 16) (1 / 2) (1 / 2) 1 0 = 1/2 := by
    unfold realProductTerm
    simp only [Finset.prod_range_zero, Nat.cast_zero]
    norm_num
  have h1 := g_summable.le_tsum 0 (fun j _ => g_nonneg j)
  rw [h0] at h1
  exact h1

end OMA.Q513670

theorem OMA.solution : type_of% @OMA.S_mo_513670.main := by
  refine ⟨?_, OMA.Q513670.f_summable, OMA.Q513670.g_summable, ?_⟩
  · intro q _ _ w r s
    exact OMA.P513670.part1 q w r s
  · have h1 := OMA.Q513670.f_tsum
    have h2 := OMA.Q513670.g_tsum
    rw [h1]
    linarith
