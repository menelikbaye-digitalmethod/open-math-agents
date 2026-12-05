import OMAReductions.R_oeis_a286341_R1
import Mathlib

/-!
# Asymptotic density of 1s in the {1101 -> 1}-transform of Thue-Morse (OEIS A286341, H2)

We prove `OMA.R_oeis_a286341_R1.H2`: `Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (9 / 4))`.

1. Using the binary-digit recurrence `tm (2 * n) = tm n` and `tm (2 * n + 1) = 1 - tm n`, the
   pattern `P k := tm k = 1 ∧ tm (k + 1) = 1 ∧ tm (k + 2) = 0 ∧ tm (k + 3) = 1` occurs precisely
   at positions `k = 4 * r + 1` with `tm r = 0 ∧ tm (r + 1) = 1`, so consecutive occurrences are
   at distance at least `4` (in fact at least `6`), and never overlap.
2. Hence the greedy scan `pos` collapses every occurrence of `P` into a single `1`: for every `k`,
   with `M = pos k` and `c = |{j < M | P j}|`, we have `k = M - 3 * c` and
   `|{i < k | w i = 1}| = |{j < M | tm j = 1}| - 2 * c`.
3. The count `F M = |{r < M | tm r = 0 ∧ tm (r + 1) = 1}|` satisfies the exact recursion
   `F (4 * L) = L + F L`, which yields `|3 * F M - M| ≤ 9 * (Nat.log 2 M + 1)`.
4. Evaluating at `k = Nat.nth (fun i => w i = 1) (n - 1)` gives `a n / n → 9 / 4`.
-/

open OMA.S_oeis_a286341 Filter Topology

namespace A286341H2Proof

private lemma tm_lt_two (n : ℕ) : tm n = 0 ∨ tm n = 1 := by
  unfold tm
  omega

private lemma tm_two_mul (n : ℕ) : tm (2 * n) = tm n := by
  unfold tm
  by_cases hn : n = 0
  · subst hn; simp
  · rw [Nat.digits_def' (by omega) (by omega : 0 < 2 * n)]
    have hmod : (2 * n) % 2 = 0 := by omega
    have hdiv : (2 * n) / 2 = n := by omega
    rw [hmod, hdiv, List.count_cons]
    simp

private lemma tm_two_mul_add_one (n : ℕ) : tm (2 * n + 1) = 1 - tm n := by
  unfold tm
  rw [Nat.digits_def' (by omega) (by omega : 0 < 2 * n + 1)]
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [hmod, hdiv, List.count_cons]
  simp only [beq_self_eq_true, ↓reduceIte]
  omega

private def P (k : ℕ) : Prop :=
  tm k = 1 ∧ tm (k + 1) = 1 ∧ tm (k + 2) = 0 ∧ tm (k + 3) = 1

private instance (k : ℕ) : Decidable (P k) := by
  unfold P; infer_instance

private lemma P_iff_4r1 (k : ℕ) :
    P k ↔ ∃ r : ℕ, k = 4 * r + 1 ∧ tm r = 0 ∧ tm (r + 1) = 1 := by
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    have hodd : k % 2 = 1 := by
      by_contra heven
      have hm : k = 2 * (k / 2) := by omega
      rw [hm, tm_two_mul] at h0
      rw [hm, tm_two_mul_add_one] at h1
      have := tm_lt_two (k / 2)
      omega
    set m := k / 2
    have hk : k = 2 * m + 1 := by omega
    rw [hk] at h0 h1 h2 h3
    rw [tm_two_mul_add_one] at h0
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, tm_two_mul] at h1
    rw [show 2 * m + 1 + 3 = 2 * (m + 2) by omega, tm_two_mul] at h3
    have hm_even : m % 2 = 0 := by
      by_contra hmodd
      have h1' : m + 1 = 2 * ((m + 1) / 2) := by omega
      have h2' : m + 2 = 2 * ((m + 1) / 2) + 1 := by omega
      rw [h1', tm_two_mul] at h1
      rw [h2', tm_two_mul_add_one] at h3
      have := tm_lt_two ((m + 1) / 2)
      omega
    refine ⟨m / 2, by omega, ?_, ?_⟩
    · have hmeq : m = 2 * (m / 2) := by omega
      rw [hmeq, tm_two_mul] at h0
      have := tm_lt_two (m / 2)
      omega
    · have hm1 : m + 1 = 2 * (m / 2) + 1 := by omega
      have hm2 : m + 2 = 2 * (m / 2 + 1) := by omega
      rw [hm2, tm_two_mul] at h3
      exact h3
  · rintro ⟨r, rfl, hr0, hr1⟩
    unfold P
    have h0 : tm (4 * r + 1) = 1 := by
      rw [show 4 * r + 1 = 2 * (2 * r) + 1 by omega, tm_two_mul_add_one, tm_two_mul, hr0]
    have h1 : tm (4 * r + 1 + 1) = 1 := by
      rw [show 4 * r + 1 + 1 = 2 * (2 * r + 1) by omega, tm_two_mul, tm_two_mul_add_one, hr0]
    have h2 : tm (4 * r + 1 + 2) = 0 := by
      rw [show 4 * r + 1 + 2 = 2 * (2 * r + 1) + 1 by omega, tm_two_mul_add_one, tm_two_mul_add_one, hr0]
    have h3 : tm (4 * r + 1 + 3) = 1 := by
      rw [show 4 * r + 1 + 3 = 2 * (2 * (r + 1)) by omega, tm_two_mul, tm_two_mul, hr1]
    exact ⟨h0, h1, h2, h3⟩

private lemma not_P_of_P_near {k j : ℕ} (hk : P k) (h1 : k < j) (h2 : j < k + 4) : ¬ P j := by
  intro hj
  rcases (P_iff_4r1 k).1 hk with ⟨r1, rfl, _, _⟩
  rcases (P_iff_4r1 j).1 hj with ⟨r2, rfl, _, _⟩
  omega

private def countP (M : ℕ) : ℕ := ((Finset.range M).filter P).card
private def countTM1 (M : ℕ) : ℕ := ((Finset.range M).filter fun j => tm j = 1).card
private def countW1 (k : ℕ) : ℕ := ((Finset.range k).filter fun i => w i = 1).card
private def F (M : ℕ) : ℕ := ((Finset.range M).filter fun r => tm r = 0 ∧ tm (r + 1) = 1).card

private lemma pos_relations (k : ℕ) :
    pos k = k + 3 * countP (pos k) ∧
    countW1 k + 2 * countP (pos k) = countTM1 (pos k) := by
  induction k with
  | zero =>
    simp [pos, countP, countW1, countTM1]
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    set M := pos k
    have hpos_step : pos (k + 1) = if P M then M + 4 else M + 1 := rfl
    have hw_step : w k = if P M then 1 else tm M := rfl
    by_cases hP : P M
    · have hpos1 : pos (k + 1) = M + 4 := by rw [hpos_step, if_pos hP]
      have hwk : w k = 1 := by rw [hw_step, if_pos hP]
      have hcountP : countP (M + 4) = countP M + 1 := by
        unfold countP
        rw [Finset.range_add_one, Finset.range_add_one, Finset.range_add_one, Finset.range_add_one]
        simp only [Finset.filter_insert,
          if_neg (not_P_of_P_near hP (by omega) (by omega) : ¬ P (M + 3)),
          if_neg (not_P_of_P_near hP (by omega) (by omega) : ¬ P (M + 2)),
          if_neg (not_P_of_P_near hP (by omega) (by omega) : ¬ P (M + 1)),
          if_pos hP]
        rw [Finset.card_insert_of_notMem (by simp)]
      have hcountTM : countTM1 (M + 4) = countTM1 M + 3 := by
        unfold countTM1
        rcases hP with ⟨ht0, ht1, ht2, ht3⟩
        rw [Finset.range_add_one, Finset.range_add_one, Finset.range_add_one, Finset.range_add_one]
        simp only [Finset.filter_insert, if_pos ht3, if_neg (by omega : tm (M + 2) ≠ 1),
          if_pos ht1, if_pos ht0]
        rw [Finset.card_insert_of_notMem (by simp),
          Finset.card_insert_of_notMem (by simp),
          Finset.card_insert_of_notMem (by simp)]
      have hcountW : countW1 (k + 1) = countW1 k + 1 := by
        unfold countW1
        rw [Finset.range_add_one, Finset.filter_insert, if_pos hwk,
          Finset.card_insert_of_notMem (by simp)]
      rw [hpos1, hcountP, hcountTM, hcountW]
      omega
    · have hpos1 : pos (k + 1) = M + 1 := by rw [hpos_step, if_neg hP]
      have hwk : w k = tm M := by rw [hw_step, if_neg hP]
      have hcountP : countP (M + 1) = countP M := by
        unfold countP
        rw [Finset.range_add_one, Finset.filter_insert, if_neg hP]
      have hcountTM : countTM1 (M + 1) = countTM1 M + (if tm M = 1 then 1 else 0) := by
        unfold countTM1
        rw [Finset.range_add_one, Finset.filter_insert]
        split_ifs
        · rw [Finset.card_insert_of_notMem (by simp)]
        · omega
      have hcountW : countW1 (k + 1) = countW1 k + (if tm M = 1 then 1 else 0) := by
        unfold countW1
        rw [Finset.range_add_one, Finset.filter_insert, hwk]
        split_ifs
        · rw [Finset.card_insert_of_notMem (by simp)]
        · omega
      rw [hpos1, hcountP, hcountTM, hcountW]
      omega

private lemma countTM1_two_mul (q : ℕ) : countTM1 (2 * q) = q := by
  induction q with
  | zero => simp [countTM1]
  | succ q ih =>
    unfold countTM1 at ih ⊢
    rw [show 2 * (q + 1) = 2 * q + 1 + 1 by omega, Finset.range_add_one, Finset.range_add_one,
      Finset.filter_insert, Finset.filter_insert]
    have h0 := tm_two_mul q
    have h1 := tm_two_mul_add_one q
    rcases tm_lt_two q with hq | hq
    · rw [hq] at h0 h1
      rw [if_pos h1, if_neg (by omega : tm (2 * q) ≠ 1),
        Finset.card_insert_of_notMem (by simp), ih]
    · rw [hq] at h0 h1
      rw [if_neg (by omega : tm (2 * q + 1) ≠ 1), if_pos h0,
        Finset.card_insert_of_notMem (by simp), ih]

private lemma countTM0_two_mul (q : ℕ) :
    ((Finset.range (2 * q)).filter fun j => tm j = 0).card = q := by
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * q))
    (p := fun j => tm j = 1)
  have hneg : (Finset.range (2 * q)).filter (fun j => ¬ tm j = 1) =
      (Finset.range (2 * q)).filter (fun j => tm j = 0) := by
    ext j
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    have := tm_lt_two j
    omega
  rw [hneg, Finset.card_range] at hpart
  have h1 := countTM1_two_mul q
  unfold countTM1 at h1
  omega

private lemma F_four_mul (L : ℕ) : F (4 * L) = L + F L := by
  unfold F
  have hdisj : Disjoint
      ((Finset.range (2 * L)).filter (fun s => tm s = 0) |>.image (fun s => 2 * s))
      ((Finset.range L).filter (fun u => tm u = 0 ∧ tm (u + 1) = 1) |>.image (fun u => 4 * u + 3)) := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    rcases Finset.mem_image.1 h1 with ⟨s, _, rfl⟩
    rcases Finset.mem_image.1 h2 with ⟨u, _, heq⟩
    omega
  have hEq : (Finset.range (4 * L)).filter (fun r => tm r = 0 ∧ tm (r + 1) = 1) =
      ((Finset.range (2 * L)).filter (fun s => tm s = 0)).image (fun s => 2 * s) ∪
      ((Finset.range L).filter (fun u => tm u = 0 ∧ tm (u + 1) = 1)).image (fun u => 4 * u + 3) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hr, hr0, hr1⟩
      by_cases heven : r % 2 = 0
      · left
        refine ⟨r / 2, ⟨by omega, ?_⟩, by omega⟩
        rw [show r = 2 * (r / 2) by omega, tm_two_mul] at hr0
        exact hr0
      · right
        set s := r / 2
        have hr_eq : r = 2 * s + 1 := by omega
        rw [hr_eq, tm_two_mul_add_one] at hr0
        rw [show r + 1 = 2 * (s + 1) by omega, tm_two_mul] at hr1
        have hs1 : tm s = 1 := by have := tm_lt_two s; omega
        have hs_odd : s % 2 = 1 := by
          by_contra hse
          have hs_eq : s = 2 * (s / 2) := by omega
          rw [hs_eq, tm_two_mul] at hs1
          rw [show s + 1 = 2 * (s / 2) + 1 by omega, tm_two_mul_add_one] at hr1
          have := tm_lt_two (s / 2)
          omega
        set u := s / 2
        have hsu : s = 2 * u + 1 := by omega
        rw [hsu, tm_two_mul_add_one] at hs1
        rw [show s + 1 = 2 * (u + 1) by omega, tm_two_mul] at hr1
        refine ⟨u, ⟨by omega, by have := tm_lt_two u; omega, hr1⟩, by omega⟩
    · rintro (⟨s, ⟨hs, hs0⟩, rfl⟩ | ⟨u, ⟨hu, hu0, hu1⟩, rfl⟩)
      · exact ⟨by omega, by rw [tm_two_mul, hs0], by rw [tm_two_mul_add_one, hs0]⟩
      · refine ⟨by omega, ?_, ?_⟩
        · rw [show 4 * u + 3 = 2 * (2 * u + 1) + 1 by omega, tm_two_mul_add_one,
            tm_two_mul_add_one, hu0]
        · rw [show 4 * u + 3 + 1 = 2 * (2 * (u + 1)) by omega, tm_two_mul, tm_two_mul, hu1]
  rw [hEq, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h => by omega),
    Finset.card_image_of_injective _ (fun _ _ h => by omega),
    countTM0_two_mul L]

private lemma F_mono {a b : ℕ} (h : a ≤ b) : F a ≤ F b :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

private lemma F_add_le (a b : ℕ) : F (a + b) ≤ F a + b := by
  induction b with
  | zero => simp
  | succ b ih =>
    unfold F at ih ⊢
    rw [show a + (b + 1) = (a + b) + 1 by omega, Finset.range_add_one, Finset.filter_insert]
    split_ifs
    · have := Finset.card_insert_le (a + b)
        ((Finset.range (a + b)).filter fun r => tm r = 0 ∧ tm (r + 1) = 1)
      omega
    · omega

private lemma F_bound (k : ℕ) :
    ∀ M < 4 ^ k, 3 * F M ≤ M + 9 * k ∧ M ≤ 3 * F M + 9 * k := by
  induction k with
  | zero =>
    intro M hM
    have : M = 0 := by omega
    subst this
    simp [F]
  | succ k ih =>
    intro M hM
    set L := M / 4
    set rem := M % 4
    have hLlt : L < 4 ^ k := by
      have : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
      omega
    obtain ⟨ih1, ih2⟩ := ih L hLlt
    have hF1 : F (4 * L) ≤ F M := F_mono (by omega)
    have hF2 : F M ≤ F (4 * L) + rem := by
      rw [show M = 4 * L + rem by omega]
      exact F_add_le (4 * L) rem
    rw [F_four_mul] at hF1 hF2
    omega

private lemma countP_eq_F (M : ℕ) :
    countP M = F ((M + 2) / 4) := by
  unfold countP F
  have hEq : (Finset.range M).filter P =
      ((Finset.range ((M + 2) / 4)).filter (fun r => tm r = 0 ∧ tm (r + 1) = 1)).image
        (fun r => 4 * r + 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hk, hPk⟩
      rcases (P_iff_4r1 k).1 hPk with ⟨r, rfl, hr0, hr1⟩
      exact ⟨r, ⟨by omega, hr0, hr1⟩, rfl⟩
    · rintro ⟨r, ⟨hr, hr0, hr1⟩, rfl⟩
      exact ⟨by omega, (P_iff_4r1 (4 * r + 1)).2 ⟨r, rfl, hr0, hr1⟩⟩
  rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => by omega)]

private lemma countTM1_approx (M : ℕ) :
    M ≤ 2 * countTM1 M + 1 ∧ 2 * countTM1 M ≤ M + 1 := by
  set q := M / 2
  by_cases hpar : M % 2 = 0
  · rw [show M = 2 * q by omega, countTM1_two_mul]; omega
  · have h1 : countTM1 (2 * q) ≤ countTM1 M :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))
    have h2 : countTM1 M ≤ countTM1 (2 * (q + 1)) :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))
    rw [countTM1_two_mul] at h1 h2
    omega

private lemma infinite_w1 : Set.Infinite {k : ℕ | w k = 1} := by
  rw [Set.infinite_iff_exists_gt]
  intro n
  have hgrow : ∀ m : ℕ, ∃ k, n < k ∧ m ≤ countW1 k := by
    intro m
    let k := 12 * (n + m + 20)
    refine ⟨k, by omega, ?_⟩
    obtain ⟨hpos_eq, hW_eq⟩ := pos_relations k
    set M := pos k
    have hMge : k ≤ M := by omega
    have hTM := countTM1_approx M
    have hP : countP M = F ((M + 2) / 4) := countP_eq_F M
    set b := Nat.log 4 ((M + 2) / 4) + 1
    have hlt4 : (M + 2) / 4 < 4 ^ b := Nat.lt_pow_succ_log_self (by omega) _
    obtain ⟨hFb1, _⟩ := F_bound b ((M + 2) / 4) hlt4
    have hlog_le : 9 * b ≤ M / 12 + 100 := by
      have h4b : 4 ^ (b - 1) ≤ (M + 2) / 4 + 1 := by
        by_cases hq : (M + 2) / 4 = 0
        · simp [b, hq]
        · have hle := Nat.pow_log_le_self 4 hq
          have hb : b - 1 = Nat.log 4 ((M + 2) / 4) := by omega
          rw [hb]
          omega
      have hlin : ∀ t : ℕ, 108 * (t + 1) ≤ 4 ^ t + 1000 := by
        intro t
        induction t with
        | zero => omega
        | succ t ih =>
          have hpow : 4 ^ (t + 1) = 4 * 4 ^ t := by ring
          by_cases ht : t < 4
          · interval_cases t <;> omega
          · have hge : 256 ≤ 4 ^ t := by
              calc 256 = 4 ^ 4 := by norm_num
                _ ≤ 4 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
            omega
      have h1 := hlin (b - 1)
      have hb1 : b - 1 + 1 = b := by omega
      rw [hb1] at h1
      omega
    omega
  obtain ⟨k, _, hk⟩ := hgrow (n + 2)
  have hgt : ((Finset.range (n + 1)).filter fun i => w i = 1).card <
      ((Finset.range k).filter fun i => w i = 1).card := by
    have hle : ((Finset.range (n + 1)).filter fun i => w i = 1).card ≤ n + 1 := by
      calc _ ≤ (Finset.range (n + 1)).card := Finset.card_filter_le _ _
        _ = n + 1 := Finset.card_range _
    unfold countW1 at hk
    omega
  have hnot : ¬ ((Finset.range k).filter fun i => w i = 1) ⊆
      (Finset.range (n + 1)).filter fun i => w i = 1 := fun hsub => by
    have := Finset.card_le_card hsub; omega
  rw [Finset.not_subset] at hnot
  rcases hnot with ⟨j, hj1, hj2⟩
  simp only [Finset.mem_filter, Finset.mem_range] at hj1 hj2
  exact ⟨j, hj1.2, by omega⟩

end A286341H2Proof

theorem OMA.solution : OMA.R_oeis_a286341_R1.H2 := by
  have hinf := A286341H2Proof.infinite_w1
  have hbound : ∀ n : ℕ, 1000 ≤ n →
      |(a n : ℝ) / (n : ℝ) - 9 / 4| ≤ (100 * (Nat.log 4 (5 * n) + 1) + 100 : ℝ) / (n : ℝ) := by
    intro n hn
    set k := Nat.nth (fun i => w i = 1) (n - 1)
    have ha_eq : a n = k + 1 := rfl
    have hcountW : A286341H2Proof.countW1 k = n - 1 := by
      unfold A286341H2Proof.countW1
      have hc := Nat.count_nth_of_infinite hinf (n - 1)
      rw [Nat.count_eq_card_filter_range] at hc
      exact hc
    obtain ⟨hpos_eq, hW_eq⟩ := A286341H2Proof.pos_relations k
    set M := pos k
    have hTM := A286341H2Proof.countTM1_approx M
    have hP : A286341H2Proof.countP M = A286341H2Proof.F ((M + 2) / 4) :=
      A286341H2Proof.countP_eq_F M
    set b := Nat.log 4 ((M + 2) / 4) + 1
    have hlt4 : (M + 2) / 4 < 4 ^ b := Nat.lt_pow_succ_log_self (by omega) _
    obtain ⟨hFb1, hFb2⟩ := A286341H2Proof.F_bound b ((M + 2) / 4) hlt4
    have hM_le : M ≤ 16 * n + 2000 := by
      have h4b : 4 ^ (b - 1) ≤ (M + 2) / 4 + 1 := by
        by_cases hq : (M + 2) / 4 = 0
        · simp [b, hq]
        · have hle := Nat.pow_log_le_self 4 hq
          have hb : b - 1 = Nat.log 4 ((M + 2) / 4) := by omega
          rw [hb]
          omega
      have hlin : ∀ t : ℕ, 108 * (t + 1) ≤ 4 ^ t + 1000 := by
        intro t
        induction t with
        | zero => omega
        | succ t ih =>
          have hpow : 4 ^ (t + 1) = 4 * 4 ^ t := by ring
          by_cases ht : t < 4
          · interval_cases t <;> omega
          · have hge : 256 ≤ 4 ^ t := by
              calc 256 = 4 ^ 4 := by norm_num
                _ ≤ 4 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
            omega
      have h1 := hlin (b - 1)
      have hb1 : b - 1 + 1 = b := by omega
      rw [hb1] at h1
      omega
    have hb_le : b ≤ Nat.log 4 (5 * n) + 1 := by
      have h1 : (M + 2) / 4 ≤ 5 * n := by omega
      have h2 := Nat.log_mono_right (b := 4) h1
      omega
    have hdiff_nat :
        4 * a n ≤ 9 * n + 100 * b + 100 ∧ 9 * n ≤ 4 * a n + 100 * b + 100 := by
      omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
    rw [abs_le]
    have h1R : (4 : ℝ) * (a n : ℝ) ≤ 9 * (n : ℝ) + 100 * (b : ℝ) + 100 := by
      exact_mod_cast hdiff_nat.1
    have h2R : (9 : ℝ) * (n : ℝ) ≤ 4 * (a n : ℝ) + 100 * (b : ℝ) + 100 := by
      exact_mod_cast hdiff_nat.2
    have hbR : (b : ℝ) ≤ (Nat.log 4 (5 * n) + 1 : ℝ) := by exact_mod_cast hb_le
    set C : ℝ := 100 * ((Nat.log 4 (5 * n) : ℝ) + 1) + 100
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hn_pos]
      have hmul : (-(C / (n : ℝ)) + 9 / 4) * (n : ℝ) = -C + 9 / 4 * (n : ℝ) := by
        field_simp [ne_of_gt hn_pos]
      nlinarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hn_pos]
      have hmul : (C / (n : ℝ) + 9 / 4) * (n : ℝ) = C + 9 / 4 * (n : ℝ) := by
        field_simp [ne_of_gt hn_pos]
      nlinarith
  have hlog_tendsto :
      Tendsto (fun n : ℕ => (100 * (Nat.log 4 (5 * n) + 1) + 100 : ℝ) / (n : ℝ))
        atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (1000 / ε)
    have hK_pos : (0 : ℝ) < (K : ℝ) := by
      have h1 : (0 : ℝ) < 1000 / ε := by positivity
      linarith
    have hK_ge1 : 1 ≤ K := by
      by_contra h
      have h0 : K = 0 := by omega
      subst h0
      simp at hK_pos
    refine ⟨K * K + 10, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
    set L := Nat.log 4 (5 * n)
    have hnonneg : 0 ≤ (100 * ((L : ℝ) + 1) + 100) / (n : ℝ) := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg, div_lt_iff₀ hn_pos]
    have hpow_ge : ∀ t : ℕ, t * t ≤ 4 ^ t + 1 := by
      intro t
      induction t with
      | zero => omega
      | succ t ih =>
        have hpow : 4 ^ (t + 1) = 4 * 4 ^ t := by ring
        by_cases ht : t < 3
        · interval_cases t <;> omega
        · have hge : 64 ≤ 4 ^ t := by
            calc 64 = 4 ^ 3 := by norm_num
              _ ≤ 4 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
          nlinarith
    have h4L : 4 ^ L ≤ 5 * n := Nat.pow_log_le_self 4 (by omega)
    have hL2 : L * L ≤ 5 * n + 1 := by
      have := hpow_ge L
      omega
    have hL_le_sqrt : (L : ℝ) ≤ 4 * ((n : ℝ) / (K : ℝ)) + (K : ℝ) := by
      have hKL : (L : ℝ) * (K : ℝ) ≤ 4 * (n : ℝ) + (K : ℝ) * (K : ℝ) := by
        have h1 : (L : ℝ) ^ 2 ≤ 5 * (n : ℝ) + 1 := by
          have : ((L * L : ℕ) : ℝ) ≤ ((5 * n + 1 : ℕ) : ℝ) := by exact_mod_cast hL2
          push_cast at this
          linarith
        have h2 : (K : ℝ) ^ 2 + 10 ≤ (n : ℝ) := by
          have : ((K * K + 10 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          push_cast at this
          linarith
        nlinarith [sq_nonneg ((L : ℝ) - (K : ℝ))]
      have hmul : (4 * ((n : ℝ) / (K : ℝ)) + (K : ℝ)) * (K : ℝ) =
          4 * (n : ℝ) + (K : ℝ) * (K : ℝ) := by
        field_simp [ne_of_gt hK_pos]
      nlinarith
    have h1000 : 1000 < ε * (K : ℝ) := by
      have h1 := (div_lt_iff₀ hε).1 hK
      linarith
    have hK_le_n : (K : ℝ) * (K : ℝ) ≤ (n : ℝ) := by
      have : ((K * K : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show K * K ≤ n by omega)
      push_cast at this
      linarith
    have h1_le_K : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge1
    have hK_le_n_div_K : (K : ℝ) ≤ (n : ℝ) / (K : ℝ) := by
      rw [le_div_iff₀ hK_pos]
      exact hK_le_n
    have h1_le_n_div_K : (1 : ℝ) ≤ (n : ℝ) / (K : ℝ) := le_trans h1_le_K hK_le_n_div_K
    have hnum : 100 * ((L : ℝ) + 1) + 100 ≤ 700 * ((n : ℝ) / (K : ℝ)) := by
      linarith
    have h700 : 700 * ((n : ℝ) / (K : ℝ)) < ε * (n : ℝ) := by
      have h7 : (700 : ℝ) < ε * (K : ℝ) := by linarith
      have hdiv_pos : (0 : ℝ) < (n : ℝ) / (K : ℝ) := div_pos hn_pos hK_pos
      have hmul : ε * (K : ℝ) * ((n : ℝ) / (K : ℝ)) = ε * (n : ℝ) := by
        field_simp [ne_of_gt hK_pos]
      nlinarith
    linarith
  unfold OMA.R_oeis_a286341_R1.H2
  rw [Metric.tendsto_atTop] at hlog_tendsto ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hlog_tendsto ε hε
  refine ⟨max N 1000, fun n hn => ?_⟩
  have hn1 : 1000 ≤ n := le_trans (le_max_right N 1000) hn
  have hnN : N ≤ n := le_trans (le_max_left N 1000) hn
  have hb := hbound n hn1
  have hl := hN n hnN
  have hnn : 0 ≤ (100 * ((Nat.log 4 (5 * n) : ℝ) + 1) + 100) / (n : ℝ) := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have : (0 : ℝ) ≤ (Nat.log 4 (5 * n) : ℝ) := Nat.cast_nonneg _
    positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hl
  rw [Real.dist_eq]
  linarith
