import OMAStatements.S_oeis_a237591

namespace OeisA237591Proof

open Finset Filter OMA.S_oeis_a237591
open scoped Topology

lemma range'_inj {k : ℕ} (hk : 0 < k) : Function.Injective (fun a : ℕ => List.range' a k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  intro a b h
  injection h

lemma two_mul_sum_range'_add (a k : ℕ) :
    2 * (List.range' a k).sum + k = k * (2 * a + k) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    have h1 : List.range' a (k + 1) = a :: List.range' (a + 1) k := rfl
    rw [h1, List.sum_cons]
    have h2 := ih (a + 1)
    linarith

lemma even_mul_pred (k : ℕ) : Even (k * (k - 1)) := by
  cases k with
  | zero => simp
  | succ m => simpa [Nat.mul_comm] using Nat.even_mul_succ_self m

lemma two_mul_tri_pred (k : ℕ) : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
  obtain ⟨m, hm⟩ := even_mul_pred k
  omega

lemma two_mul_tri (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
  obtain ⟨m, hm⟩ := Nat.even_mul_succ_self k
  omega

lemma tri_succ_eq (k : ℕ) : k * (k - 1) / 2 + k = k * (k + 1) / 2 := by
  have h1 := two_mul_tri_pred k
  have h2 := two_mul_tri k
  have h3 : k * (k - 1) + 2 * k = k * (k + 1) := by
    cases k with
    | zero => simp
    | succ m =>
      change (m + 1) * m + 2 * (m + 1) = (m + 1) * (m + 2)
      ring
  omega

lemma mul_two_add_sub_one (k a : ℕ) (hk : 0 < k) :
    k * (2 * a + k - 1) = 2 * (k * a) + k * (k - 1) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_eq_add_one]
  have h1 : 2 * a + (k' + 1) - 1 = 2 * a + k' := by omega
  have h2 : (k' + 1) * (k' + 1 - 1) = (k' + 1) * k' := rfl
  rw [h1, h2]
  ring

lemma sum_range'_eq (a k : ℕ) : (List.range' a k).sum = k * a + k * (k - 1) / 2 := by
  have h1 := two_mul_sum_range'_add a k
  have h2 := two_mul_tri_pred k
  have h3 : k * (k - 1) + k = k * k := by
    cases k with
    | zero => simp
    | succ m =>
      change (m + 1) * m + (m + 1) = (m + 1) * (m + 1)
      ring
  have h4 : k * (2 * a + k) = 2 * (k * a) + k * k := by ring
  omega

lemma card_parts (n k : ℕ) (hk : 0 < k) :
    (parts n k).card = (n - k * (k - 1) / 2) / k := by
  unfold parts
  rw [Finset.card_image_of_injective _ (range'_inj hk)]
  set T := k * (k - 1) / 2
  set M := (n - T) / k
  have hset : ((Icc 1 n).filter fun a => (List.range' a k).sum ≤ n) = Icc 1 M := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, sum_range'_eq]
    constructor
    · rintro ⟨⟨ha1, _⟩, hle⟩
      refine ⟨ha1, (Nat.le_div_iff_mul_le hk).2 ?_⟩
      have : a * k = k * a := Nat.mul_comm a k
      omega
    · rintro ⟨ha1, haM⟩
      have hmul : a * k ≤ n - T := (Nat.le_div_iff_mul_le hk).1 haM
      have hpos : 1 ≤ a * k := Nat.mul_pos ha1 hk
      have hka : k * a = a * k := Nat.mul_comm k a
      have halen : a ≤ k * a := by
        calc a = 1 * a := (Nat.one_mul a).symm
        _ ≤ k * a := Nat.mul_le_mul_right a hk
      omega
  rw [hset, Nat.card_Icc]
  exact Nat.add_sub_cancel_right M 1

lemma card_parts_anti (n k : ℕ) (hk : 0 < k) :
    (parts n (k + 1)).card ≤ (parts n k).card := by
  unfold parts
  rw [Finset.card_image_of_injective _ (range'_inj (by omega : 0 < k + 1)),
      Finset.card_image_of_injective _ (range'_inj hk)]
  apply Finset.card_le_card
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_Icc, sum_range'_eq] at ha ⊢
  have h1 : (k + 1) * (k + 1 - 1) / 2 = k * (k + 1) / 2 := by
    have : (k + 1) * (k + 1 - 1) = k * (k + 1) := by simp [Nat.mul_comm]
    rw [this]
  have h2 := tri_succ_eq k
  have h3 : (k + 1) * a = k * a + a := Nat.succ_mul k a
  omega

lemma le_r_iff (n k : ℕ) : k ≤ r n ↔ k * (k + 1) / 2 ≤ n := by
  unfold r
  have hsq1 : 1 ≤ (8 * n + 1).sqrt := Nat.le_sqrt.2 (by omega)
  have h1 : k ≤ ((8 * n + 1).sqrt - 1) / 2 ↔ 2 * k + 1 ≤ (8 * n + 1).sqrt := by omega
  rw [h1, Nat.le_sqrt]
  have h2 := two_mul_tri k
  have h3 : (2 * k + 1) * (2 * k + 1) = 4 * (k * (k + 1)) + 1 := by ring
  omega

lemma r_le_self (n : ℕ) : r n ≤ n := by
  by_contra h
  have h1 : n + 1 ≤ r n := by omega
  have h2 : (n + 1) * (n + 2) / 2 ≤ n := (le_r_iff n (n + 1)).1 h1
  have h3 : 2 * ((n + 1) * (n + 2) / 2) = (n + 1) * (n + 2) := two_mul_tri (n + 1)
  have h4 : (n + 1) * (n + 2) = n * n + 3 * n + 2 := by ring
  omega

lemma card_parts_eq_zero_of_gt_r (n k : ℕ) (hk : r n < k) : (parts n k).card = 0 := by
  have hkpos : 0 < k := by omega
  rw [card_parts n k hkpos]
  have hnot : ¬ (k * (k + 1) / 2 ≤ n) := fun h => by
    have := (le_r_iff n k).2 h
    omega
  have htri := tri_succ_eq k
  have hlt : n - k * (k - 1) / 2 < k := by omega
  exact Nat.div_eq_of_lt hlt

lemma part_two (n k : ℕ) (hk : 0 < k) (hkr : k ≤ r n) (hn : n ≤ k * (k + 1)) :
    f n k = 1 ∨ f n k = 2 := by
  have hlo : k * (k + 1) / 2 ≤ n := (le_r_iff n k).1 hkr
  set m := n - k * (k + 1) / 2
  have hm_add : m + k * (k + 1) / 2 = n := Nat.sub_add_cancel hlo
  have h2tri := two_mul_tri k
  have hk_pos_mul : 0 < k * (k + 1) := Nat.mul_pos hk (by omega)
  have hm_lt : m < k * (k + 1) := by omega
  have hsub1 : n - k * (k - 1) / 2 = m + k := by
    have := tri_succ_eq k
    omega
  have hc1 : (parts n k).card = m / k + 1 := by
    rw [card_parts n k hk, hsub1, Nat.add_div_right m hk]
  have hc2 : (parts n (k + 1)).card = m / (k + 1) := by
    rw [card_parts n (k + 1) (by omega)]
    have : (k + 1) * (k + 1 - 1) / 2 = k * (k + 1) / 2 := by
      simp [Nat.mul_comm]
    rw [this]
  unfold f
  rw [hc1, hc2]
  set q1 := m / k
  set q2 := m / (k + 1)
  have hq2_mul : (k + 1) * q2 ≤ m := Nat.mul_div_le m (k + 1)
  have hq2_le_q1 : q2 ≤ q1 := (Nat.le_div_iff_mul_le hk).2 (by nlinarith)
  have hq2_lt_k : q2 < k := by nlinarith
  have hm_upper : m < (k + 1) * (q2 + 1) := Nat.lt_mul_div_succ m (by omega)
  have hq1_mul : k * q1 ≤ m := Nat.mul_div_le m k
  have hq1_lt : q1 < q2 + 2 := by nlinarith
  omega

lemma tendsto_card_parts_div (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => ((parts n k).card : ℝ) / (n : ℝ)) atTop (𝓝 (1 / (k : ℝ))) := by
  set T := k * (k - 1) / 2
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hinv : Tendsto (fun n : ℕ => (((T + k : ℕ) : ℝ) / (k : ℝ)) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlow_lim :
      Tendsto (fun n : ℕ => 1 / (k : ℝ) - (((T + k : ℕ) : ℝ) / (k : ℝ)) / (n : ℝ))
        atTop (𝓝 (1 / (k : ℝ))) := by
    simpa using tendsto_const_nhds.sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (T + 1)] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
    rw [card_parts n k hk]
    set q := (n - T) / k
    have hlt : n - T < k * q + k := by
      simpa [Nat.mul_add, Nat.mul_one] using Nat.lt_mul_div_succ (n - T) hk
    have hnat : n ≤ (T + k) + k * q := by omega
    have hreal : (n : ℝ) ≤ ((T + k : ℕ) : ℝ) + (k : ℝ) * (q : ℝ) := by exact_mod_cast hnat
    have hlhs : 1 / (k : ℝ) - (((T + k : ℕ) : ℝ) / (k : ℝ)) / (n : ℝ) =
        ((n : ℝ) - ((T + k : ℕ) : ℝ)) / ((k : ℝ) * (n : ℝ)) := by
      field_simp
    rw [hlhs, div_le_div_iff₀ (mul_pos hkR hnR) hnR]
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
    rw [card_parts n k hk]
    set q := (n - T) / k
    have hmul : k * q ≤ n := le_trans (Nat.mul_div_le (n - T) k) (Nat.sub_le n T)
    have hreal : (k : ℝ) * (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmul
    rw [div_le_div_iff₀ hnR hkR]
    linarith

lemma tendsto_f_div_n (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => (f n k : ℝ) / (n : ℝ))
      atTop (𝓝 (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))) := by
  have h1 := tendsto_card_parts_div k hk
  have h2 := tendsto_card_parts_div (k + 1) (by omega)
  have hsub := h1.sub h2
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  have hle := card_parts_anti n k hk
  unfold f
  rw [Nat.cast_sub hle, sub_div]

lemma part_three (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => (f n (k + 1) : ℝ) / (f n k : ℝ))
      atTop (𝓝 ((k : ℝ) / ((k : ℝ) + 2))) := by
  have hnum := tendsto_f_div_n (k + 1) (by omega)
  have hden := tendsto_f_div_n k hk
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hden_ne : (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) ≠ 0 := by
    push_cast
    intro h
    have hpos2 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hmul : (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) * ((k : ℝ) * ((k : ℝ) + 1)) = 1 := by
      field_simp
      ring
    rw [h, zero_mul] at hmul
    norm_num at hmul
  have hdiv := hnum.div hden hden_ne
  have hlim_eq :
      (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 1 + 1 : ℕ) : ℝ)) /
        (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) =
      (k : ℝ) / ((k : ℝ) + 2) := by
    push_cast
    field_simp
    ring
  rw [hlim_eq] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  exact div_div_div_cancel_right₀ hn0 (f n (k + 1) : ℝ) (f n k : ℝ)

def phi (p : Point) (up : Bool) (c : ℤ) : ℤ :=
  if up then p.2 * c else p.1 * c

lemma crossSum_append_origin (p : Point) (pts : List Point) :
    crossSum p (pts ++ [(0, 0)]) = crossSum p pts := by
  induction pts generalizing p with
  | nil => simp [crossSum]
  | cons q qs ih => simp [crossSum, ih]

lemma crossSum_walk_lengths (n : ℕ) :
    ∀ (m k : ℕ) (p : Point) (up : Bool),
      0 < k →
      (parts n (k + m)).card = 0 →
      p.1 - p.2 = ((parts n k).card : ℤ) →
      crossSum p (walk p up (lengths n k m)) =
        phi p up ((parts n k).card : ℤ) +
          ∑ j ∈ Finset.range m,
            (if up then (1 : ℤ) else -1) * (-1 : ℤ) ^ j *
              (((parts n (k + j)).card : ℤ) ^ 2) := by
  intro m
  induction m with
  | zero =>
    intro k p up _ hend _
    simp only [Nat.add_zero] at hend
    cases up <;> simp [lengths, walk, crossSum, phi, hend]
  | succ m ih =>
    intro k p up hk hend hp
    have hle := card_parts_anti n k hk
    have hf : ((f n k : ℕ) : ℤ) = ((parts n k).card : ℤ) - ((parts n (k + 1)).card : ℤ) := by
      unfold f
      exact Nat.cast_sub hle
    set ck : ℤ := ((parts n k).card : ℤ)
    set ck1 : ℤ := ((parts n (k + 1)).card : ℤ)
    have hend' : (parts n ((k + 1) + m)).card = 0 := by
      simpa [Nat.add_assoc, Nat.add_comm 1 m] using hend
    rw [Finset.sum_range_succ']
    cases up with
    | true =>
      have hq_diff : (step p true (f n k)).1 - (step p true (f n k)).2 = ck1 := by
        simp only [step, ↓reduceIte, hf]
        linarith
      have hih := ih (k + 1) (step p true (f n k)) false (by omega) hend' hq_diff
      simp only [lengths, walk, crossSum, Bool.not_true]
      rw [hih]
      have hsum_eq :
          ∑ x ∈ Finset.range m,
              (if false = true then (1 : ℤ) else -1) * (-1 : ℤ) ^ x *
                (((parts n (k + 1 + x)).card : ℤ) ^ 2) =
          ∑ k_1 ∈ Finset.range m,
              (if true = true then (1 : ℤ) else -1) * (-1 : ℤ) ^ (k_1 + 1) *
                (((parts n (k + (k_1 + 1))).card : ℤ) ^ 2) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have hidx : k + 1 + x = k + (x + 1) := by omega
        rw [hidx]
        simp [pow_succ]
      rw [hsum_eq]
      simp only [step, phi, ↓reduceIte, Bool.false_eq_true, pow_zero, mul_one, one_mul, hf, Nat.add_zero]
      have hp1 : p.1 = p.2 + ck := by linarith
      rw [hp1]
      ring
    | false =>
      have hq_diff : (step p false (f n k)).1 - (step p false (f n k)).2 = ck1 := by
        simp only [step, Bool.false_eq_true, ↓reduceIte, hf]
        linarith
      have hih := ih (k + 1) (step p false (f n k)) true (by omega) hend' hq_diff
      simp only [lengths, walk, crossSum, Bool.not_false]
      rw [hih]
      have hsum_eq :
          ∑ x ∈ Finset.range m,
              (if true = true then (1 : ℤ) else -1) * (-1 : ℤ) ^ x *
                (((parts n (k + 1 + x)).card : ℤ) ^ 2) =
          ∑ k_1 ∈ Finset.range m,
              (if false = true then (1 : ℤ) else -1) * (-1 : ℤ) ^ (k_1 + 1) *
                (((parts n (k + (k_1 + 1))).card : ℤ) ^ 2) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have hidx : k + 1 + x = k + (x + 1) := by omega
        rw [hidx]
        simp [pow_succ]
      rw [hsum_eq]
      simp only [step, phi, Bool.false_eq_true, ↓reduceIte, pow_zero, mul_one, hf, Nat.add_zero]
      have hp2 : p.2 = p.1 - ck := by linarith
      rw [hp2]
      ring

def altSqSum (n N : ℕ) : ℤ :=
  ∑ j ∈ Finset.range N, (-1 : ℤ) ^ j * (((parts n (j + 1)).card : ℤ) ^ 2)

lemma altSqSum_eq_of_ge (n M N : ℕ) (hM : r n ≤ M) (hMN : M ≤ N) :
    altSqSum n N = altSqSum n M := by
  unfold altSqSum
  symm
  apply Finset.sum_subset (Finset.range_mono hMN)
  intro j hjN hjM
  simp only [Finset.mem_range] at hjN hjM
  have hgt : r n < j + 1 := by omega
  rw [card_parts_eq_zero_of_gt_r n (j + 1) hgt]
  simp

lemma crossSum_polygon_eq (n : ℕ) :
    crossSum (0, 0) (polygon n) = altSqSum n n := by
  unfold polygon
  dsimp only [List.cons_append, crossSum]
  rw [mul_zero, zero_mul, sub_self, zero_add, crossSum_append_origin]
  have hend : (parts n (1 + r n)).card = 0 :=
    card_parts_eq_zero_of_gt_r n (1 + r n) (by omega)
  have hc1 : (parts n 1).card = n := by
    rw [card_parts n 1 (by omega)]
    simp
  have hp : ((n : ℤ), (0 : ℤ)).1 - ((n : ℤ), (0 : ℤ)).2 = ((parts n 1).card : ℤ) := by
    simp [hc1]
  rw [crossSum_walk_lengths n (r n) 1 (n, 0) true (by omega) hend hp]
  simp only [phi, ↓reduceIte, zero_mul, zero_add, one_mul]
  have hcong :
      ∑ j ∈ Finset.range (r n), (-1 : ℤ) ^ j * (((parts n (1 + j)).card : ℤ) ^ 2) =
      altSqSum n (r n) := by
    unfold altSqSum
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.add_comm 1 j]
  rw [hcong]
  exact (altSqSum_eq_of_ge n (r n) n (le_refl _) (r_le_self n)).symm

def goodK (m : ℕ) : Finset ℕ :=
  (Icc 1 m).filter fun k => k * (k + 1) / 2 ≤ m ∧ k ∣ (m - k * (k - 1) / 2)

lemma card_sq_diff_step (m k : ℕ) (_hm : 0 < m) (hk : 0 < k) :
    (((parts m k).card : ℤ) ^ 2) - (((parts (m - 1) k).card : ℤ) ^ 2) =
      if k * (k + 1) / 2 ≤ m ∧ k ∣ (m - k * (k - 1) / 2) then
        (((2 * m / k : ℕ) : ℤ) - (k : ℤ))
      else 0 := by
  rw [card_parts m k hk, card_parts (m - 1) k hk]
  set T := k * (k - 1) / 2
  have htri := tri_succ_eq k
  by_cases hcond : k * (k + 1) / 2 ≤ m ∧ k ∣ (m - T)
  · rw [if_pos hcond]
    obtain ⟨hle, a, ha⟩ := hcond
    have hapos : 0 < a := by
      have : k ≤ m - T := by omega
      nlinarith
    have hq1 : (m - T) / k = a := by
      rw [ha, Nat.mul_div_right a hk]
    have hsub2 : m - 1 - T = k * (a - 1) + (k - 1) := by
      have : k * a = k * (a - 1) + k := by
        cases a with
        | zero => omega
        | succ a' => simp [Nat.mul_succ]
      omega
    have hq2 : (m - 1 - T) / k = a - 1 := by
      rw [hsub2, Nat.mul_add_div hk, Nat.div_eq_of_lt (by omega : k - 1 < k), Nat.add_zero]
    have h2m : 2 * m = k * (2 * a + k - 1) := by
      have h2T := two_mul_tri_pred k
      have hm_eq : m = T + k * a := by omega
      have h2m' : 2 * m = k * (k - 1) + 2 * (k * a) := by omega
      have hprod := mul_two_add_sub_one k a hk
      omega
    have hdiv2m : 2 * m / k = 2 * a + k - 1 := by
      rw [h2m, Nat.mul_div_right _ hk]
    rw [hq1, hq2, hdiv2m]
    have ha1 : 1 ≤ a := hapos
    have hcast1 : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := Nat.cast_sub ha1
    have hcast2 : ((2 * a + k - 1 : ℕ) : ℤ) = 2 * (a : ℤ) + (k : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * a + k)]
      push_cast
      ring
    rw [hcast1, hcast2]
    ring
  · rw [if_neg hcond]
    by_cases hle : k * (k + 1) / 2 ≤ m
    · have hndvd : ¬ (k ∣ (m - T)) := fun hd => hcond ⟨hle, hd⟩
      have hmod_pos : 0 < (m - T) % k := Nat.pos_of_ne_zero fun hz => hndvd (Nat.dvd_of_mod_eq_zero hz)
      have hdiv_mod := (Nat.div_add_mod (m - T) k).symm
      set q := (m - T) / k
      set rem := (m - T) % k
      have hrem_lt : rem < k := Nat.mod_lt (m - T) hk
      have hsub2 : m - 1 - T = k * q + (rem - 1) := by omega
      have hq2 : (m - 1 - T) / k = q := by
        rw [hsub2, Nat.mul_add_div hk, Nat.div_eq_of_lt (by omega : rem - 1 < k), Nat.add_zero]
      rw [hq2, sub_self]
    · have hlt1 : m - T < k := by omega
      have hlt2 : m - 1 - T < k := by omega
      rw [Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2, sub_self]

lemma altSqSum_step_eq_goodK (m : ℕ) (hm : 0 < m) :
    altSqSum m m - altSqSum (m - 1) (m - 1) =
      ∑ k ∈ goodK m, (-1 : ℤ) ^ (k - 1) * (((2 * m / k : ℕ) : ℤ) - (k : ℤ)) := by
  have hext : altSqSum (m - 1) (m - 1) = altSqSum (m - 1) m :=
    (altSqSum_eq_of_ge (m - 1) (m - 1) m (r_le_self (m - 1)) (by omega)).symm
  rw [hext]
  unfold altSqSum
  rw [← Finset.sum_sub_distrib]
  have h1 :
      ∑ x ∈ Finset.range m,
          ((-1 : ℤ) ^ x * (((parts m (x + 1)).card : ℤ) ^ 2) -
           (-1 : ℤ) ^ x * (((parts (m - 1) (x + 1)).card : ℤ) ^ 2)) =
      ∑ k ∈ Icc 1 m,
          (-1 : ℤ) ^ (k - 1) *
            ((((parts m k).card : ℤ) ^ 2) - (((parts (m - 1) k).card : ℤ) ^ 2)) := by
    refine Finset.sum_nbij' (fun x => x + 1) (fun k => k - 1) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_range] at hx
      simp only [Finset.mem_Icc]; omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      simp only [Finset.mem_range]; omega
    · intro x _; omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk; omega
    · intro x _
      simp only [Nat.add_sub_cancel]
      ring
  rw [h1]
  unfold goodK
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_Icc] at hk
  rw [card_sq_diff_step m k hm (by omega)]
  split_ifs <;> ring

lemma sum_goodK_eq_oddDivisors (m : ℕ) (hm : 0 < m) :
    ∑ k ∈ goodK m, (-1 : ℤ) ^ (k - 1) * (((2 * m / k : ℕ) : ℤ) - (k : ℤ)) =
      ∑ u ∈ m.divisors.filter Odd, (2 * ((m / u : ℕ) : ℤ) - (u : ℤ)) := by
  symm
  refine Finset.sum_nbij'
    (fun u => min u (2 * (m / u)))
    (fun k => if k % 2 = 1 then k else 2 * m / k)
    ?_ ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Nat.mem_divisors] at hu
    obtain ⟨⟨hdvd, _⟩, hodd⟩ := hu
    have hupos : 0 < u := Nat.pos_of_dvd_of_pos hdvd hm
    have hule : u ≤ m := Nat.le_of_dvd hm hdvd
    set v := m / u
    have huv : u * v = m := Nat.mul_div_cancel' hdvd
    have hvpos : 0 < v := by nlinarith
    have hu_mod : u % 2 = 1 := Nat.odd_iff.1 hodd
    have hne : u ≠ 2 * v := by omega
    set k := min u (2 * v)
    set w := max u (2 * v)
    have hkw : k * w = 2 * m := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp only [k, w, min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
        linarith
      · simp only [k, w, min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]
        linarith
    have hkltw : k < w := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [k, w, min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt), hlt]
      · simp [k, w, min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt), hgt]
    have hk1 : 1 ≤ k := by simp [k]; omega
    have hkm : k ≤ m := le_trans (min_le_left u (2 * v)) hule
    have hk_tri : k * (k + 1) / 2 ≤ m := by
      have h2 := two_mul_tri k
      have : k * (k + 1) ≤ k * w := Nat.mul_le_mul_left k (by omega)
      omega
    have hkw_odd : (w + 1 - k) % 2 = 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp only [k, w, min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]; omega
      · simp only [k, w, min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]; omega
    set a := (w + 1 - k) / 2
    have h2a : 2 * a = w + 1 - k := by omega
    have hm_decomp : m = k * a + k * (k - 1) / 2 := by
      have h2t := two_mul_tri_pred k
      have hw_eq : w = 2 * a + k - 1 := by omega
      have hprod := mul_two_add_sub_one k a (by omega)
      have hkw' : k * w = 2 * (k * a) + k * (k - 1) := by rw [hw_eq, hprod]
      omega
    have hdvd_sub : k ∣ (m - k * (k - 1) / 2) := by
      have : m - k * (k - 1) / 2 = k * a := by omega
      rw [this]
      exact dvd_mul_right k a
    simp only [goodK, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hk1, hkm⟩, hk_tri, hdvd_sub⟩
  · intro k hk
    simp only [goodK, Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, _⟩, hk_tri, a, ha⟩ := hk
    have htri := tri_succ_eq k
    have hapos : 0 < a := by
      have : k ≤ m - k * (k - 1) / 2 := by omega
      nlinarith
    set w := 2 * a + k - 1
    have h2m : 2 * m = k * w := by
      have h2t := two_mul_tri_pred k
      have hm_eq : m = k * (k - 1) / 2 + k * a := by omega
      have hprod : k * w = 2 * (k * a) + k * (k - 1) := mul_two_add_sub_one k a (by omega)
      omega
    have hdiv2m : 2 * m / k = w := by
      rw [h2m, Nat.mul_div_right w (by omega : 0 < k)]
    by_cases hmod : k % 2 = 1
    · rw [if_pos hmod]
      simp only [Finset.mem_filter, Nat.mem_divisors]
      have hcop : Nat.Coprime k 2 := by
        rw [Nat.Coprime, Nat.gcd_comm]
        rcases Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two (Nat.gcd 2 k) (Nat.gcd_dvd_left 2 k) with h1 | h2
        · exact h1
        · exfalso
          have : 2 ∣ k := h2 ▸ Nat.gcd_dvd_right 2 k
          omega
      have hdvd_m : k ∣ m := hcop.dvd_of_dvd_mul_left ⟨w, h2m⟩
      exact ⟨⟨hdvd_m, by omega⟩, Nat.odd_iff.2 hmod⟩
    · rw [if_neg hmod, hdiv2m]
      simp only [Finset.mem_filter, Nat.mem_divisors]
      have hkeven : k % 2 = 0 := by omega
      have hw_mod : w % 2 = 1 := by omega
      set k' := k / 2
      have hk_eq : k = 2 * k' := by omega
      have hm_eq : m = w * k' := by nlinarith
      exact ⟨⟨⟨k', hm_eq⟩, by omega⟩, Nat.odd_iff.2 hw_mod⟩
  · intro u hu
    simp only [Finset.mem_filter, Nat.mem_divisors] at hu
    obtain ⟨⟨hdvd, _⟩, hodd⟩ := hu
    set v := m / u
    have huv : u * v = m := Nat.mul_div_cancel' hdvd
    have hu_mod : u % 2 = 1 := Nat.odd_iff.1 hodd
    have hne : u ≠ 2 * v := by omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [min_eq_left (le_of_lt hlt), if_pos hu_mod]
    · have hvpos : 0 < v := by
        have hupos : 0 < u := Nat.pos_of_dvd_of_pos hdvd hm
        nlinarith
      have hmod0 : ¬ ((2 * v) % 2 = 1) := by omega
      rw [min_eq_right (le_of_lt hgt), if_neg hmod0]
      have h2m : 2 * m = (2 * v) * u := by linarith
      rw [h2m, Nat.mul_div_right u (by omega : 0 < 2 * v)]
  · intro k hk
    simp only [goodK, Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, _⟩, hk_tri, a, ha⟩ := hk
    have htri := tri_succ_eq k
    have hapos : 0 < a := by
      have : k ≤ m - k * (k - 1) / 2 := by omega
      nlinarith
    set w := 2 * a + k - 1
    have hkw_lt : k < w := by omega
    have h2m : 2 * m = k * w := by
      have h2t := two_mul_tri_pred k
      have hm_eq : m = k * (k - 1) / 2 + k * a := by omega
      have hprod : k * w = 2 * (k * a) + k * (k - 1) := mul_two_add_sub_one k a (by omega)
      omega
    have hdiv2m : 2 * m / k = w := by
      rw [h2m, Nat.mul_div_right w (by omega : 0 < k)]
    by_cases hmod : k % 2 = 1
    · rw [if_pos hmod]
      have hcop : Nat.Coprime k 2 := by
        rw [Nat.Coprime, Nat.gcd_comm]
        rcases Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two (Nat.gcd 2 k) (Nat.gcd_dvd_left 2 k) with h1 | h2
        · exact h1
        · exfalso
          have : 2 ∣ k := h2 ▸ Nat.gcd_dvd_right 2 k
          omega
      have hdvd_m : k ∣ m := hcop.dvd_of_dvd_mul_left ⟨w, h2m⟩
      have h2div : 2 * (m / k) = w := by
        have := Nat.mul_div_cancel' hdvd_m
        nlinarith
      rw [h2div, min_eq_left (le_of_lt hkw_lt)]
    · rw [if_neg hmod, hdiv2m]
      have hkeven : k % 2 = 0 := by omega
      set k' := k / 2
      have hk_eq : k = 2 * k' := by omega
      have hm_eq : m = w * k' := by nlinarith
      have hdiv_w : m / w = k' := by
        rw [hm_eq, Nat.mul_div_right k' (by omega : 0 < w)]
      have h2div : 2 * (m / w) = k := by omega
      rw [h2div, min_eq_right (le_of_lt hkw_lt)]
  · intro u hu
    simp only [Finset.mem_filter, Nat.mem_divisors] at hu
    obtain ⟨⟨hdvd, _⟩, hodd⟩ := hu
    have hupos : 0 < u := Nat.pos_of_dvd_of_pos hdvd hm
    set v := m / u
    have huv : u * v = m := Nat.mul_div_cancel' hdvd
    have hvpos : 0 < v := by nlinarith
    have hu_mod : u % 2 = 1 := Nat.odd_iff.1 hodd
    have hne : u ≠ 2 * v := by omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [min_eq_left (le_of_lt hlt)]
      have h2m : 2 * m / u = 2 * v := by
        have : 2 * m = u * (2 * v) := by linarith
        rw [this, Nat.mul_div_right (2 * v) hupos]
      have hpow : (-1 : ℤ) ^ (u - 1) = 1 := by
        have hev : Even (u - 1) := by
          rw [Nat.even_iff]; omega
        exact hev.neg_one_pow
      rw [h2m, hpow]
      push_cast
      ring
    · rw [min_eq_right (le_of_lt hgt)]
      have h2m : 2 * m / (2 * v) = u := by
        have : 2 * m = (2 * v) * u := by linarith
        rw [this, Nat.mul_div_right u (by omega : 0 < 2 * v)]
      have hpow : (-1 : ℤ) ^ (2 * v - 1) = -1 := by
        have hod : Odd (2 * v - 1) := by
          rw [Nat.odd_iff]; omega
        exact hod.neg_one_pow
      rw [h2m, hpow]
      push_cast
      ring

lemma div_mem_divisors_of_mem {m u : ℕ} (hu : u ∈ m.divisors) : m / u ∈ m.divisors := by
  rw [Nat.mem_divisors] at hu ⊢
  exact ⟨⟨u, (Nat.div_mul_cancel hu.1).symm⟩, hu.2⟩

lemma oddDivisors_formula (m : ℕ) (hm : 0 < m) :
    ∑ u ∈ m.divisors.filter Odd, (2 * ((m / u : ℕ) : ℤ) - (u : ℤ)) =
      ∑ d ∈ m.divisors, (d : ℤ) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hmod : m % 2 = 1
    · have hodd_m : Odd m := Nat.odd_iff.2 hmod
      have hfilt : m.divisors.filter Odd = m.divisors := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, and_iff_left_iff_imp]
        rintro ⟨hdvd, _⟩
        rcases hdvd with ⟨q, rfl⟩
        exact (Nat.odd_mul.1 hodd_m).1
      rw [hfilt, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hbij : ∑ u ∈ m.divisors, ((m / u : ℕ) : ℤ) = ∑ d ∈ m.divisors, (d : ℤ) := by
        refine Finset.sum_nbij' (fun u => m / u) (fun d => m / d) ?_ ?_ ?_ ?_ ?_
        · intro u hu; exact div_mem_divisors_of_mem hu
        · intro d hd; exact div_mem_divisors_of_mem hd
        · intro u hu
          simp only [Nat.mem_divisors] at hu
          exact Nat.div_div_self hu.1 hu.2
        · intro d hd
          simp only [Nat.mem_divisors] at hd
          exact Nat.div_div_self hd.1 hd.2
        · intro _ _; rfl
      rw [hbij]
      ring
    · set m' := m / 2
      have hm_eq : m = 2 * m' := by omega
      have hm'_pos : 0 < m' := by omega
      have hm'_lt : m' < m := by omega
      have hih := ih m' hm'_lt hm'_pos
      have hfilt_eq : m.divisors.filter Odd = m'.divisors.filter Odd := by
        ext u
        simp only [Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨hdvd, _⟩, hodd⟩
          have hu_mod : u % 2 = 1 := Nat.odd_iff.1 hodd
          have hcop : Nat.Coprime u 2 := by
            rw [Nat.Coprime, Nat.gcd_comm]
            rcases Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two (Nat.gcd 2 u) (Nat.gcd_dvd_left 2 u) with h1 | h2
            · exact h1
            · exfalso
              have : 2 ∣ u := h2 ▸ Nat.gcd_dvd_right 2 u
              omega
          have hdvd' : u ∣ m' := hcop.dvd_of_dvd_mul_left (hm_eq ▸ hdvd)
          exact ⟨⟨hdvd', by omega⟩, hodd⟩
        · rintro ⟨⟨hdvd', _⟩, hodd⟩
          exact ⟨⟨hm_eq ▸ dvd_mul_of_dvd_right hdvd' 2, by omega⟩, hodd⟩
      have hlhs :
          ∑ u ∈ m.divisors.filter Odd, (2 * ((m / u : ℕ) : ℤ) - (u : ℤ)) =
            2 * (∑ u ∈ m'.divisors.filter Odd, (2 * ((m' / u : ℕ) : ℤ) - (u : ℤ))) +
              ∑ u ∈ m'.divisors.filter Odd, (u : ℤ) := by
        rw [hfilt_eq]
        have hcong :
            ∑ u ∈ m'.divisors.filter Odd, (2 * ((m / u : ℕ) : ℤ) - (u : ℤ)) =
            ∑ u ∈ m'.divisors.filter Odd,
              (2 * (2 * ((m' / u : ℕ) : ℤ) - (u : ℤ)) + (u : ℤ)) := by
          refine Finset.sum_congr rfl fun u hu => ?_
          simp only [Finset.mem_filter, Nat.mem_divisors] at hu
          have hdiv : m / u = 2 * (m' / u) := by
            rw [hm_eq, Nat.mul_div_assoc 2 hu.1.1]
          rw [hdiv]
          push_cast
          ring
        rw [hcong, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hlhs, hih]
      have hsplit := (Finset.sum_filter_add_sum_filter_not m.divisors Odd (fun d => (d : ℤ))).symm
      rw [hsplit, hfilt_eq]
      have heven :
          ∑ d ∈ m.divisors.filter (fun x => ¬ Odd x), (d : ℤ) =
            2 * ∑ d' ∈ m'.divisors, (d' : ℤ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij' (fun d => d / 2) (fun d' => 2 * d') ?_ ?_ ?_ ?_ ?_
        · intro d hd
          simp only [Finset.mem_filter, Nat.mem_divisors] at hd
          obtain ⟨⟨hdvd, _⟩, hnodd⟩ := hd
          have hd_even : d % 2 = 0 := by
            rw [Nat.odd_iff] at hnodd; omega
          have hd_eq : d = 2 * (d / 2) := by omega
          rcases hdvd with ⟨q, hq⟩
          rw [hd_eq, mul_assoc] at hq
          have : m' = (d / 2) * q := by linarith
          simp only [Nat.mem_divisors]
          exact ⟨⟨q, this⟩, by omega⟩
        · intro d' hd'
          simp only [Nat.mem_divisors] at hd'
          simp only [Finset.mem_filter, Nat.mem_divisors]
          refine ⟨⟨?_, by omega⟩, ?_⟩
          · rw [hm_eq]
            exact mul_dvd_mul_left 2 hd'.1
          · rw [Nat.odd_iff]; omega
        · intro d hd
          simp only [Finset.mem_filter] at hd
          have hnodd := hd.2
          rw [Nat.odd_iff] at hnodd
          omega
        · intro d' _; omega
        · intro d hd
          simp only [Finset.mem_filter] at hd
          have hnodd := hd.2
          rw [Nat.odd_iff] at hnodd
          have hd_eq : d = 2 * (d / 2) := by omega
          conv_lhs => rw [hd_eq]
          push_cast
          ring
      rw [heven]
      ring

lemma altSqSum_eq_sigma_sum (n : ℕ) :
    altSqSum n n = ∑ m ∈ Icc 1 n, ∑ d ∈ m.divisors, (d : ℤ) := by
  induction n with
  | zero => simp [altSqSum]
  | succ n ih =>
    have hstep := altSqSum_step_eq_goodK (n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hstep
    have h1 := sum_goodK_eq_oddDivisors (n + 1) (by omega)
    have h2 := oddDivisors_formula (n + 1) (by omega)
    have hdiff : altSqSum (n + 1) (n + 1) - altSqSum n n = ∑ d ∈ (n + 1).divisors, (d : ℤ) := by
      rw [hstep, h1, h2]
    have hicc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : n + 1 ∉ Icc 1 n := by simp
    rw [hicc, Finset.sum_insert hnotmem]
    linarith

lemma part_one (n : ℕ) :
    |crossSum (0, 0) (polygon n)| = ∑ m ∈ Icc 1 n, ∑ d ∈ m.divisors, (d : ℤ) := by
  rw [crossSum_polygon_eq, altSqSum_eq_sigma_sum]
  apply abs_of_nonneg
  apply Finset.sum_nonneg
  intro m _
  apply Finset.sum_nonneg
  intro d _
  positivity

end OeisA237591Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a237591.main :=
  ⟨OeisA237591Proof.part_one, OeisA237591Proof.part_two, OeisA237591Proof.part_three⟩
