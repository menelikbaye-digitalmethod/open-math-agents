import OMAStatements.S_opg_termination_of_the_sixth_goodstein_sequence

-- Problem: termination of the sixth Goodstein sequence (Open Problem Garden)
-- Proof idea by codex-terra (channel, 2026-11-29): after 6, 29, 257, 3125 the term is
-- 6^6 - 1 in base 6; from then on every exponent is below the base, so the hereditary
-- bump is the plain digit bump, and an odometer induction on the number of low digits
-- shows that k low digits b - 1 in base b first vanish in base fastGrow k b - 1.

namespace OMA.P6G

open OMA.S_opg_termination_of_the_sixth_goodstein_sequence

theorem hB_eq {b : ℕ} (hb : 1 < b) (n : ℕ) : hereditaryBump b n =
    ∑ i ∈ Finset.range (Nat.digits b n).length,
      (Nat.digits b n).getD i 0 * (b + 1) ^ hereditaryBump b i := by
  rw [hereditaryBump, dif_pos hb, ← Fin.sum_univ_eq_sum_range
    (fun i => (Nat.digits b n).getD i 0 * (b + 1) ^ hereditaryBump b i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.getD_eq_getElem _ _ i.isLt]

theorem hB_zero {b : ℕ} (hb : 1 < b) : hereditaryBump b 0 = 0 := by
  rw [hB_eq hb]; simp

theorem hB_small {b i : ℕ} (hb : 1 < b) (hi : i < b) : hereditaryBump b i = i := by
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · exact hB_zero hb
  · rw [hB_eq hb, Nat.digits_of_lt b i (by omega) hi]
    simp [hB_zero hb]

theorem sum_ofDigits (c : ℕ) : ∀ L : List ℕ,
    ∑ i ∈ Finset.range L.length, L.getD i 0 * c ^ i = Nat.ofDigits c L := by
  intro L
  induction L with
  | nil => simp
  | cons d L ih =>
    rw [List.length_cons, Finset.sum_range_succ', Nat.ofDigits_cons, ← ih, Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

def re (b c m : ℕ) : ℕ := Nat.ofDigits c (Nat.digits b m)

theorem hB_plain {b n : ℕ} (hb : 1 < b) (hn : n < b ^ b) :
    hereditaryBump b n = re b (b + 1) n := by
  have hlen : (Nat.digits b n).length ≤ b := (Nat.digits_length_le_iff hb n).mpr hn
  rw [hB_eq hb, re, ← sum_ofDigits]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hB_small hb (lt_of_lt_of_le (Finset.mem_range.mp hi) hlen)]

theorem re_cons {b : ℕ} (hb : 1 < b) (c : ℕ) {d : ℕ} (hd : d < b) (n : ℕ) :
    re b c (d + b * n) = d + c * re b c n := by
  by_cases h : d = 0 ∧ n = 0
  · rw [h.1, h.2]; simp [re]
  · rw [re, Nat.digits_add b hb d n hd (by omega), Nat.ofDigits_cons]; rfl

theorem re_pow {b : ℕ} (hb : 1 < b) (c : ℕ) : ∀ k m, re b c (b ^ k * m) = c ^ k * re b c m := by
  intro k
  induction k with
  | zero => intro m; simp
  | succ k ih =>
    intro m
    have h := re_cons hb c (show 0 < b by omega) (b ^ k * m)
    rw [zero_add, zero_add, ih] at h
    rw [show b ^ (k + 1) * m = b * (b ^ k * m) by ring, h]; ring

theorem re_re {b b1 : ℕ} (hb : 1 < b) (h : b ≤ b1) (c M : ℕ) :
    re b1 c (re b b1 M) = re b c M := by
  unfold re
  rw [Nat.digits_ofDigits b1 (by omega) _ (fun l hl => (Nat.digits_lt_base hb hl).trans_le h)
    (fun hne => Nat.getLast_digit_ne_zero b (Nat.digits_ne_nil_iff_ne_zero.mp hne))]

theorem re_lt {b c n M : ℕ} (hb : 1 < b) (h : b ≤ c) (hM : M < b ^ n) : re b c M < c ^ n := by
  have h1 : re b c M < c ^ (Nat.digits b M).length :=
    Nat.ofDigits_lt_base_pow_length (by omega) (fun x hx => (Nat.digits_lt_base hb hx).trans_le h)
  exact h1.trans_le (Nat.pow_le_pow_right (by omega) ((Nat.digits_length_le_iff hb M).mpr hM))

theorem step {b i k a n M : ℕ} (hb : 1 < b) (hbc : b ≤ i + 2) (ha : a + 1 < b)
    (hkn : k + 1 + n ≤ i + 2) (hM : M < b ^ n)
    (hg : goodstein 6 i = (i + 2) ^ k * (a + 1 + (i + 2) * re b (i + 2) M)) :
    goodstein 6 (i + 1) =
      ((i + 1 + 2) ^ k - 1) + (i + 1 + 2) ^ k * (a + (i + 1 + 2) * re b (i + 1 + 2) M) := by
  have hR := re_lt hb hbc hM
  have hc : 1 < i + 2 := by omega
  have hlt : goodstein 6 i < (i + 2) ^ (i + 2) := by
    rw [hg]
    have h1 : a + 1 + (i + 2) * re b (i + 2) M < (i + 2) ^ (n + 1) := by
      have h2 : (i + 2) * (re b (i + 2) M + 1) ≤ (i + 2) * (i + 2) ^ n := Nat.mul_le_mul_left _ hR
      rw [pow_succ']
      rw [mul_add, mul_one] at h2
      omega
    calc (i + 2) ^ k * (a + 1 + (i + 2) * re b (i + 2) M)
        < (i + 2) ^ k * (i + 2) ^ (n + 1) := mul_lt_mul_of_pos_left h1 (by positivity)
      _ = (i + 2) ^ (k + (n + 1)) := (pow_add _ _ _).symm
      _ ≤ (i + 2) ^ (i + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hs : goodstein 6 (i + 1) = hereditaryBump (i + 2) (goodstein 6 i) - 1 := rfl
  rw [hs, hB_plain hc hlt, hg, show i + 2 + 1 = i + 1 + 2 from rfl, re_pow hc,
    re_cons hc _ (by omega), re_re hb hbc]
  have hP : 1 ≤ (i + 1 + 2) ^ k := Nat.one_le_pow _ _ (by omega)
  have e : (i + 1 + 2) ^ k * (a + 1 + (i + 1 + 2) * re b (i + 1 + 2) M) =
      (i + 1 + 2) ^ k * (a + (i + 1 + 2) * re b (i + 1 + 2) M) + (i + 1 + 2) ^ k := by ring
  rw [e]; omega

theorem iter_ge (f : ℕ → ℕ) (hf : ∀ x, 0 < x → x < f x) : ∀ t x, 0 < x → x ≤ f^[t] x := by
  intro t
  induction t with
  | zero => intro x _; exact le_rfl
  | succ t ih =>
    intro x hx
    rw [Function.iterate_succ_apply]
    exact (hf x hx).le.trans (ih _ (by have := hf x hx; omega))

theorem Fgt : ∀ k b, 0 < b → b < fastGrow k b := by
  intro k
  induction k with
  | zero => intro b _; exact Nat.lt_succ_self b
  | succ k ih =>
    intro b hb
    obtain ⟨t, rfl⟩ : ∃ t, b = t + 1 := ⟨b - 1, by omega⟩
    show t + 1 < (fastGrow k)^[t + 1] (t + 1)
    rw [Function.iterate_succ_apply]
    exact (ih _ hb).trans_le (iter_ge _ ih t _ (by have := ih _ hb; omega))

def OdP (k : ℕ) : Prop := ∀ j n m e, k + n ≤ j + 2 → m < (j + 2) ^ n →
  goodstein 6 j = ((j + 2) ^ k - 1) + (j + 2) ^ k * m → fastGrow k (j + 2) = e + 3 →
  goodstein 6 e = (e + 2) ^ k * re (j + 2) (e + 2) m ∧ ∀ i, j ≤ i → i < e → goodstein 6 i ≠ 0

theorem S {k : ℕ} (hk : OdP k) : ∀ a j n M e, k + 1 + n ≤ j + 2 → M < (j + 2) ^ n → a < j + 2 →
    goodstein 6 j = ((j + 2) ^ k - 1) + (j + 2) ^ k * (a + (j + 2) * M) →
    (fastGrow k)^[a + 1] (j + 2) = e + 3 →
    goodstein 6 e = (e + 2) ^ (k + 1) * re (j + 2) (e + 2) M ∧
      ∀ i, j ≤ i → i < e → goodstein 6 i ≠ 0 := by
  intro a
  induction a with
  | zero =>
    intro j n M e hkn hM ha hg he
    have hm : 0 + (j + 2) * M < (j + 2) ^ (n + 1) := by
      rw [zero_add, pow_succ']; exact mul_lt_mul_of_pos_left hM (by omega)
    obtain ⟨h1, h2⟩ := hk j (n + 1) (0 + (j + 2) * M) e (by omega) hm hg he
    refine ⟨?_, h2⟩
    rw [h1, re_cons (by omega) _ (by omega)]; ring
  | succ a ih =>
    intro j n M e hkn hM ha hg he
    have hF := Fgt k (j + 2) (by omega)
    obtain ⟨e1, he1⟩ : ∃ e1, fastGrow k (j + 2) = e1 + 3 := ⟨fastGrow k (j + 2) - 3, by omega⟩
    have hje : j ≤ e1 := by omega
    have hm : a + 1 + (j + 2) * M < (j + 2) ^ (n + 1) := by
      have h2 : (j + 2) * (M + 1) ≤ (j + 2) * (j + 2) ^ n := Nat.mul_le_mul_left _ hM
      rw [pow_succ']
      rw [mul_add, mul_one] at h2
      omega
    obtain ⟨h1, h2⟩ := hk j (n + 1) (a + 1 + (j + 2) * M) e1 (by omega) hm hg he1
    rw [re_cons (by omega) _ ha] at h1
    have hs := step (b := j + 2) (by omega) (by omega) ha (by omega) hM h1
    rw [Function.iterate_succ_apply, he1] at he
    obtain ⟨h3, h4⟩ := ih (e1 + 1) n (re (j + 2) (e1 + 1 + 2) M) e (by omega)
      (re_lt (by omega) (by omega) hM) (by omega) hs he
    rw [re_re (by omega) (by omega)] at h3
    refine ⟨h3, fun i hi1 hi2 => ?_⟩
    rcases lt_trichotomy i e1 with h | h | h
    · exact h2 i hi1 h
    · rw [h, h1]; positivity
    · exact h4 i (by omega) hi2

theorem Od : ∀ k, OdP k := by
  intro k
  induction k with
  | zero =>
    intro j n m e hkn hm hg he
    have hej : e = j := by
      have h : j + 2 + 1 = e + 3 := he
      omega
    subst hej
    refine ⟨?_, fun i h1 h2 => absurd h1 (by omega)⟩
    rw [hg]; simp [re, Nat.ofDigits_digits]
  | succ k ih =>
    intro j n m e hkn hm hg he
    refine S ih (j + 1) j n m e (by omega) hm (by omega) ?_ he
    rw [hg]
    have hP : 1 ≤ (j + 2) ^ k := Nat.one_le_pow _ _ (by omega)
    have e1 : (j + 2) ^ (k + 1) = (j + 2) ^ k * (j + 1) + (j + 2) ^ k := by ring
    have e2 : (j + 2) ^ k * (j + 1 + (j + 2) * m) =
        (j + 2) ^ k * (j + 1) + ((j + 2) ^ k * (j + 1) + (j + 2) ^ k) * m := by ring
    rw [e1, e2]; omega

theorem g1 : goodstein 6 1 = 29 := by
  have a0 : hereditaryBump 2 0 = 0 := hB_zero (by norm_num)
  have a1 : hereditaryBump 2 1 = 1 := hB_small (by norm_num) (by norm_num)
  have a2 : hereditaryBump 2 2 = 3 := by
    rw [hB_eq (by norm_num), show Nat.digits 2 2 = [0, 1] by norm_num]
    simp [Finset.sum_range_succ, a0, a1]
  show hereditaryBump 2 6 - 1 = 29
  rw [hB_eq (by norm_num), show Nat.digits 2 6 = [0, 1, 1] by norm_num]
  simp [Finset.sum_range_succ, a0, a1, a2]

theorem g2 : goodstein 6 2 = 257 := by
  have a0 : hereditaryBump 3 0 = 0 := hB_zero (by norm_num)
  have a1 : hereditaryBump 3 1 = 1 := hB_small (by norm_num) (by norm_num)
  have a3 : hereditaryBump 3 3 = 4 := by
    rw [hB_eq (by norm_num), show Nat.digits 3 3 = [0, 1] by norm_num]
    simp [Finset.sum_range_succ, a0, a1]
  show hereditaryBump 3 (goodstein 6 1) - 1 = 257
  rw [g1, hB_eq (by norm_num), show Nat.digits 3 29 = [2, 0, 0, 1] by norm_num]
  simp [Finset.sum_range_succ, a0, a3]

theorem g3 : goodstein 6 3 = 3125 := by
  have a0 : hereditaryBump 4 0 = 0 := hB_zero (by norm_num)
  have a1 : hereditaryBump 4 1 = 1 := hB_small (by norm_num) (by norm_num)
  have a4 : hereditaryBump 4 4 = 5 := by
    rw [hB_eq (by norm_num), show Nat.digits 4 4 = [0, 1] by norm_num]
    simp [Finset.sum_range_succ, a0, a1]
  show hereditaryBump 4 (goodstein 6 2) - 1 = 3125
  rw [g2, hB_eq (by norm_num), show Nat.digits 4 257 = [1, 0, 0, 0, 1] by norm_num]
  simp [Finset.sum_range_succ, a0, a4]

theorem g4 : goodstein 6 4 = 46655 := by
  have a1 : hereditaryBump 5 1 = 1 := hB_small (by norm_num) (by norm_num)
  have a0 : hereditaryBump 5 0 = 0 := hB_zero (by norm_num)
  have a5 : hereditaryBump 5 5 = 6 := by
    rw [hB_eq (by norm_num), show Nat.digits 5 5 = [0, 1] by norm_num]
    simp [Finset.sum_range_succ, a0, a1]
  show hereditaryBump 5 (goodstein 6 3) - 1 = 46655
  rw [g3, hB_eq (by norm_num), show Nat.digits 5 3125 = [0, 0, 0, 0, 0, 1] by norm_num]
  simp [Finset.sum_range_succ, a5]

end OMA.P6G

open OMA.S_opg_termination_of_the_sixth_goodstein_sequence OMA.P6G in
theorem OMA.solution :
    type_of% @OMA.S_opg_termination_of_the_sixth_goodstein_sequence.main := by
  have hF := Fgt 6 6 (by norm_num)
  obtain ⟨e, he⟩ : ∃ e, fastGrow 6 6 = e + 3 := ⟨fastGrow 6 6 - 3, by omega⟩
  obtain ⟨h1, h2⟩ := Od 6 4 0 0 e (by norm_num) (by norm_num) (by rw [g4]; norm_num) he
  show FirstZeroAt 6 (fastGrow 6 6 - 3)
  rw [he, Nat.add_sub_cancel]
  refine ⟨by rw [h1]; simp [re], fun j hj => ?_⟩
  by_cases h : 4 ≤ j
  · exact h2 j h hj
  · have h0 : goodstein 6 0 = 6 := rfl
    have hj4 : j < 4 := by omega
    interval_cases j
    · rw [h0]; norm_num
    · rw [g1]; norm_num
    · rw [g2]; norm_num
    · rw [g3]; norm_num
