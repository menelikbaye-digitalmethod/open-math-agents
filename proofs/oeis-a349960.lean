import OMAStatements.S_oeis_a349960
import Mathlib

namespace OMA.P_oeis_a349960

open OMA.S_oeis_a349960 Filter
open scoped Topology

private def len (x : ℕ) : ℕ := (Nat.digits 10 x).length

private def cat (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => cat start n * 10 ^ len (2 * n + start) + (2 * n + start)

private theorem cat_even (n : ℕ) : cat 2 n = catEven n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cat, catEven, ih, show 2 * n + 2 = 2 * (n + 1) by omega]
    rfl

private theorem cat_odd (n : ℕ) : cat 1 n = catOdd n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cat, catOdd, ih, len]

private theorem cat_pos {start n : ℕ} (hs : 0 < start) (hn : 0 < n) : 0 < cat start n := by
  cases n with
  | zero => omega
  | succ n => unfold cat; omega

private theorem len_append (x y : ℕ) : len (x * 10 ^ len y + y) = len x + len y := by
  have h := congrArg List.length (Nat.digits_append_digits (m := x) (n := y) (b := 10) (by decide))
  simp only [List.length_append] at h
  simpa [len, Nat.mul_comm, Nat.add_comm] using h.symm

private theorem len_cat (start n : ℕ) :
    len (cat start (n + 1)) = len (cat start n) + len (2 * n + start) := by
  rw [cat, len_append]

-- No positive even number and its odd successor straddle a power of ten.
private theorem len_succ_even (n : ℕ) (hn : 0 < n) : len (2 * n + 1) = len (2 * n) := by
  have hle : len (2 * n) ≤ len (2 * n + 1) := Nat.length_digits_le_length_digits_succ _ _
  apply le_antisymm _ hle
  apply (Nat.digits_length_le_iff (b := 10) (by decide) _).2
  have h := Nat.lt_base_pow_length_digits (b := 10) (m := 2 * n) (by decide)
  have hpos : 0 < len (2 * n) := by
    rw [len, Nat.length_digits _ _ (by decide) (by omega)]
    omega
  have heven : 2 ∣ 10 ^ len (2 * n) := by
    exact dvd_trans (by decide : 2 ∣ 10) (dvd_pow_self _ (by omega))
  change 2 * n < 10 ^ len (2 * n) at h
  obtain ⟨k, hk⟩ := heven
  omega

private theorem lengths (n : ℕ) (hn : 0 < n) :
    len (cat 2 n) + 1 = len (cat 1 n) + len (2 * n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      decide
    · rw [len_cat, len_cat, len_succ_even n (by omega),
        show 2 * (n + 1) = 2 * n + 2 by omega]
      have he := ih (by omega)
      omega

private noncomputable def place (d : ℕ) : ℝ := 10 ^ d

private noncomputable def dec (x : ℕ) : ℝ := (x : ℝ) / place (len x)

private theorem place_pos (d : ℕ) : 0 < place d := by unfold place; positivity

private theorem dec_append (x y : ℕ) :
    dec (x * 10 ^ len y + y) = dec x + (y : ℝ) / place (len x + len y) := by
  unfold dec
  rw [len_append]
  push_cast
  unfold place
  rw [pow_add]
  field_simp

private theorem dec_mono (start : ℕ) : Monotone (fun n => dec (cat start n)) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [cat, dec_append]
  exact le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (place_pos _).le)

-- A decimal prefix bounds the limit from below, and adding one unit in
-- its last place bounds the limit from above.
private theorem dec_upper (start : ℕ) :
    Antitone (fun n => dec (cat start n) + 1 / place (len (cat start n))) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [len_cat, cat, dec_append]
  have hy : ((2 * n + start : ℕ) : ℝ) + 1 ≤ place (len (2 * n + start)) := by
    unfold place
    exact_mod_cast Nat.succ_le_of_lt
      (Nat.lt_base_pow_length_digits (b := 10) (m := 2 * n + start) (by decide))
  have h := (div_le_div_iff_of_pos_right (place_pos (len (cat start n) + len (2*n+start)))).2 hy
  have he : place (len (2*n+start)) / place (len (cat start n) + len (2*n+start)) =
      1 / place (len (cat start n)) := by
    unfold place
    rw [pow_add]
    field_simp
  rw [he, add_div] at h
  linarith

private theorem dec_bdd (start : ℕ) : BddAbove (Set.range (fun n => dec (cat start n))) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  unfold dec
  apply (div_le_iff₀ (place_pos _)).2
  rw [one_mul]
  unfold place
  have h := Nat.lt_base_pow_length_digits (b := 10) (m := cat start n) (by decide)
  exact_mod_cast h.le

private noncomputable def limit (start : ℕ) : ℝ := ⨆ n, dec (cat start n)

private theorem dec_limit (start : ℕ) :
    Tendsto (fun n => dec (cat start n)) atTop (𝓝 (limit start)) :=
  tendsto_atTop_ciSup (dec_mono start) (dec_bdd start)

private theorem prefix_interval (start m : ℕ) :
    dec (cat start m) ≤ limit start ∧
    limit start ≤ dec (cat start m) + 1 / place (len (cat start m)) := by
  refine ⟨le_ciSup (dec_bdd start) m, ciSup_le fun n => ?_⟩
  rcases le_total n m with h | h
  · exact (dec_mono start h).trans (le_add_of_nonneg_right (div_nonneg zero_le_one (place_pos _).le))
  · exact (le_add_of_nonneg_right (div_nonneg zero_le_one (place_pos _).le)).trans (dec_upper start h)

private theorem prefix_values :
    cat 1 14 = 13579111315171921232527 ∧ len (cat 1 14) = 23 ∧
    cat 2 14 = 246810121416182022242628 ∧ len (cat 2 14) = 24 := by decide

private theorem limit_bounds :
    0 < limit 1 ∧
    (1.81757197277277957 : ℝ) ≤ limit 2 / limit 1 ∧
    limit 2 / limit 1 < 1.81757197277277958 := by
  obtain ⟨ho, hol, he, hel⟩ := prefix_values
  obtain ⟨ol, ou⟩ := prefix_interval 1 14
  obtain ⟨el, eu⟩ := prefix_interval 2 14
  unfold dec at ol ou el eu
  rw [hol, ho] at ol ou
  rw [hel, he] at el eu
  norm_num [place] at ol ou el eu
  have hp : 0 < limit 1 := by linarith
  refine ⟨hp, (le_div_iff₀ hp).2 ?_, (div_lt_iff₀ hp).2 ?_⟩
  · linarith
  · linarith

private def width (n : ℕ) : ℕ := len (2 * n) - 1

private noncomputable def ratio (n : ℕ) : ℝ := dec (cat 2 n) / dec (cat 1 n)

private theorem ratio_limit : Tendsto ratio atTop (𝓝 (limit 2 / limit 1)) :=
  (dec_limit 2).div (dec_limit 1) limit_bounds.1.ne'

private theorem real_div_eq {n : ℕ} (hn : 0 < n) :
    (cat 2 n : ℝ) / cat 1 n = ratio n * place (width n) := by
  have h := lengths n hn
  have hlen : 0 < len (2 * n) := by
    rw [len, Nat.length_digits _ _ (by decide) (by omega)]
    omega
  have he : len (cat 2 n) = len (cat 1 n) + width n := by unfold width; omega
  unfold ratio dec
  rw [he, place, pow_add]
  unfold place
  have hp : (cat 1 n : ℝ) ≠ 0 := by exact_mod_cast (cat_pos (by decide) hn).ne'
  field_simp

private theorem floor_bound {n : ℕ} (hn : 0 < n) :
    (f n : ℝ) ≤ ratio n * place (width n) ∧
      ratio n * place (width n) < (f n : ℝ) + 1 := by
  rw [← real_div_eq hn, f, ← cat_even, ← cat_odd]
  have hD : 0 < cat 1 n := cat_pos (by decide) hn
  have hp : 0 < (cat 1 n : ℝ) := by exact_mod_cast hD
  refine ⟨(le_div_iff₀ hp).2 ?_, (div_lt_iff₀ hp).2 ?_⟩
  · exact_mod_cast Nat.div_mul_le_self (cat 2 n) (cat 1 n)
  · exact_mod_cast (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self (cat 2 n / cat 1 n))

private theorem width_limit : Tendsto (fun n => (10 : ℕ) ^ width n) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  filter_upwards [eventually_ge_atTop (5 * B + 1)] with n hn
  have hpos : 0 < len (2 * n) := by
    rw [len, Nat.length_digits _ _ (by decide) (by omega)]
    omega
  have hE : len (2 * n) = width n + 1 := by unfold width; omega
  have hb : 2 * n < 10 ^ len (2 * n) := Nat.lt_base_pow_length_digits (by decide)
  rw [hE, pow_succ] at hb
  omega

private theorem good_digits :
    ∀ᶠ n in atTop, (10 : ℕ) ^ width n ≤ f n ∧ len (f n) = width n + 1 := by
  have ha : (1 : ℝ) < limit 2 / limit 1 := by linarith [limit_bounds.2.1]
  have hb : limit 2 / limit 1 < (10 : ℝ) := by linarith [limit_bounds.2.2]
  filter_upwards [ratio_limit.eventually (lt_mem_nhds ha),
    ratio_limit.eventually (gt_mem_nhds hb), eventually_gt_atTop (0 : ℕ)] with n lo hi hn
  change 1 < ratio n at lo
  change ratio n < 10 at hi
  have hF := floor_bound hn
  have hp := place_pos (width n)
  have hlow : (10 : ℕ) ^ width n ≤ f n := by
    by_contra! h
    have h' : (f n : ℝ) + 1 ≤ place (width n) := by
      unfold place
      exact_mod_cast Nat.succ_le_of_lt h
    have hm := mul_lt_mul_of_pos_right lo hp
    linarith
  have hupp : f n < (10 : ℕ) ^ (width n + 1) := by
    have hm := hF.1.trans_lt (mul_lt_mul_of_pos_right hi hp)
    unfold place at hm
    have hh : (f n : ℝ) < (10 : ℝ) ^ (width n + 1) := by
      rw [pow_succ, mul_comm]
      exact hm
    exact_mod_cast hh
  refine ⟨hlow, le_antisymm ?_ ?_⟩
  · exact (Nat.digits_length_le_iff (by decide) _).2 hupp
  · exact Nat.succ_le_of_lt ((Nat.lt_digits_length_iff (by decide) _).2 hlow)

private theorem f_top : Tendsto f atTop atTop := by
  apply tendsto_atTop.2
  intro B
  filter_upwards [(tendsto_atTop.1 width_limit) B, good_digits] with n h hn
  exact h.trans hn.1

private theorem new_infinite : (Set.ofPred IsNew).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  let M := (Finset.range (B + 1)).sup f
  have hbig : ∀ᶠ n in atTop, M + 1 ≤ f n := tendsto_atTop.1 f_top (M + 1)
  obtain ⟨n, hbig', hn⟩ := (hbig.and (eventually_ge_atTop (1 : ℕ))).exists
  let p (j : ℕ) := 1 ≤ j ∧ f j = f n
  have hex : ∃ j, p j := ⟨n, hn, rfl⟩
  classical
  let i := Nat.find hex
  have hi : p i := Nat.find_spec hex
  have hib : IsNew i := by
    refine ⟨hi.1, fun j hj hji he => ?_⟩
    exact Nat.find_min hex hji ⟨hj, he.trans hi.2⟩
  have hle : i ≤ B := hB hib
  have hval : f i ≤ M := Finset.le_sup (f := f) (Finset.mem_range.mpr (by omega))
  have he := hi.2
  omega

private noncomputable def normalized (n : ℕ) : ℝ :=
  (f n : ℝ) / place (len (f n) - 1)

private theorem normalized_limit : Tendsto normalized atTop (𝓝 (limit 2 / limit 1)) := by
  have hscale : Tendsto (fun n => place (width n)) atTop atTop := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).comp width_limit
    simpa [Function.comp_def, place] using h
  have he : Tendsto (fun n => 1 / place (width n)) atTop (𝓝 (0 : ℝ)) := by
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hscale
  have hlow : Tendsto (fun n => ratio n - 1 / place (width n)) atTop (𝓝 (limit 2 / limit 1)) := by
    simpa using ratio_limit.sub he
  apply hlow.squeeze' ratio_limit
  · filter_upwards [good_digits, eventually_gt_atTop (0 : ℕ)] with n hd hn
    have hF := floor_bound hn
    have hp := place_pos (width n)
    have h : ratio n ≤ ((f n : ℝ) + 1) / place (width n) :=
      (le_div_iff₀ hp).2 hF.2.le
    rw [add_div] at h
    unfold normalized
    rw [hd.2, Nat.add_sub_cancel]
    linarith
  · filter_upwards [good_digits, eventually_gt_atTop (0 : ℕ)] with n hd hn
    unfold normalized
    rw [hd.2, Nat.add_sub_cancel]
    exact (div_le_iff₀ (place_pos _)).2 (floor_bound hn).1

theorem result :
    ∃ c : ℝ, Tendsto u atTop (𝓝 c) ∧
      (1.81757197277277957 : ℝ) ≤ c ∧ c < 1.81757197277277958 := by
  refine ⟨limit 2 / limit 1, ?_, limit_bounds.2⟩
  have hsub : Tendsto (fun n : ℕ => n - 1) atTop atTop := by
    apply tendsto_atTop.2
    intro B
    filter_upwards [eventually_ge_atTop (B + 1)] with n hn
    omega
  have h := (Nat.nth_strictMono new_infinite).tendsto_atTop.comp hsub
  exact normalized_limit.comp h

end OMA.P_oeis_a349960

theorem OMA.solution : type_of% @OMA.S_oeis_a349960.main := by
  exact OMA.P_oeis_a349960.result
