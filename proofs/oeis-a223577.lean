import OMAStatements.S_oeis_a223577
import Mathlib

namespace OMA.A223577Proof

open OMA.S_oeis_a223577 Real

open Classical in
theorem comb (w : ℕ → ℕ) (h1 : w 1 = 0) (h2 : w 2 = 1)
    (hs : ∀ j, 1 ≤ j → w j ≤ w (j + 1) ∧ w (j + 1) ≤ w j + 1)
    (h3 : ∀ j, 1 ≤ j → w j < w (j + 2))
    (hg : ∀ m, m + m / 10 ≤ w (2 + 2 * m))
    (P Q : ℕ → Prop)
    (hP : ∀ k, P k ↔ ∃ i, Q i ∧ w i = k)
    (hQ : ∀ k, Q k ↔ 2 ≤ k ∧ w (k - 1) < w k ∧ w k < w (k + 1)) :
    ∀ N, 2 * Nat.nth P N = Nat.nth Q N + N := by
  have mono : ∀ i j, 1 ≤ i → i ≤ j → w i ≤ w j := by
    intro i j hi hij
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact ih.trans (hs j (by omega)).1
  have smono : ∀ i j, Q i → i < j → w i < w j := by
    intro i j hi hij
    have := (hQ i).1 hi
    exact lt_of_lt_of_le this.2.2 (mono (i + 1) j (by omega) hij)
  have smono' : ∀ i j, Q i → 1 ≤ j → j < i → w j < w i := by
    intro i j hi hj hij
    have := (hQ i).1 hi
    have := mono j (i - 1) hj (by omega)
    omega
  -- the counting identity
  have L : ∀ j, 1 ≤ j →
      (2 * w j = j - 1 + Nat.count Q (j + 1) ∧ w j < w (j + 1)) ∨
      (2 * w j = j + Nat.count Q (j + 1) ∧ w (j + 1) = w j) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      left
      have hq0 : ¬ Q 0 := fun h => by have := (hQ 0).1 h; omega
      have hq1 : ¬ Q 1 := fun h => by have := (hQ 1).1 h; omega
      simp [Nat.count_succ, hq0, hq1, h1, h2]
    | succ j hj ih =>
      have hc : Nat.count Q (j + 1 + 1) = Nat.count Q (j + 1) + if Q (j + 1) then 1 else 0 :=
        Nat.count_succ _ _
      have hsj := hs j hj
      have hsj1 := hs (j + 1) (by omega)
      have h3j : w j < w (j + 1 + 1) := h3 j hj
      have hQj : Q (j + 1) ↔ w j < w (j + 1) ∧ w (j + 1) < w (j + 1 + 1) := by
        rw [hQ]; simp only [Nat.add_sub_cancel]; constructor
        · rintro ⟨_, a, b⟩; exact ⟨a, b⟩
        · rintro ⟨a, b⟩; exact ⟨by omega, a, b⟩
      rcases ih with ⟨e, lt⟩ | ⟨e, eq⟩
      · by_cases hq : w (j + 1) < w (j + 1 + 1)
        · left
          have : Q (j + 1) := hQj.2 ⟨lt, hq⟩
          rw [hc, if_pos this]; omega
        · right
          have : ¬ Q (j + 1) := fun h => hq (hQj.1 h).2
          rw [hc, if_neg this]; omega
      · left
        have : ¬ Q (j + 1) := fun h => by have := (hQj.1 h).1; omega
        rw [hc, if_neg this]; omega
  -- Q is infinite
  have hinf : (Set.ofPred Q).Infinite := by
    intro hfin
    obtain ⟨J, hJ⟩ := hfin.bddAbove
    have hb : ∀ j, Nat.count Q (j + 1) ≤ J + 1 := by
      intro j
      rw [Nat.count_eq_card_filter_range]
      calc ((Finset.range (j + 1)).filter Q).card ≤ (Finset.range (J + 1)).card := by
            apply Finset.card_le_card
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
            have : x ≤ J := hJ hx.2
            omega
        _ = J + 1 := Finset.card_range _
    have m := 10 * (J + 3)
    have key := L (2 + 2 * (10 * (J + 3))) (by omega)
    have hgm := hg (10 * (J + 3))
    have hbb := hb (2 + 2 * (10 * (J + 3)))
    have : 10 * (J + 3) / 10 = J + 3 := by omega
    omega
  intro N
  set b := Nat.nth Q N with hbdef
  have hQb : Q b := Nat.nth_mem_of_infinite hinf N
  have hcb : Nat.count Q b = N := Nat.count_nth_of_infinite hinf N
  have hb2 := ((hQ b).1 hQb)
  -- P (w b) and count P (w b) = N
  have hPb : P (w b) := (hP _).2 ⟨b, hQb, rfl⟩
  have hcount : Nat.count P (w b) = N := by
    rw [← hcb, Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    symm
    apply Finset.card_nbij w
    · intro i hi
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hi ⊢
      exact ⟨smono i b hi.2 hi.1, (hP _).2 ⟨i, hi.2, rfl⟩⟩
    · intro i hi j hj hij
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hi hj
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact absurd hij (ne_of_lt (smono i j hi.2 h))
      · exact absurd hij (ne_of_gt (smono j i hj.2 h))
    · intro k hk
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hk
      obtain ⟨i, hi, rfl⟩ := (hP _).1 hk.2
      refine ⟨i, ?_, rfl⟩
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
      refine ⟨?_, hi⟩
      by_contra hge
      push_neg at hge
      rcases hge.lt_or_eq with h | h
      · have := smono b i hQb h; omega
      · subst h; omega
  have hnth : Nat.nth P N = w b := by rw [← hcount]; exact Nat.nth_count hPb
  rw [hnth]
  rcases L b (by omega) with ⟨e, _⟩ | ⟨_, eq⟩
  · rw [Nat.count_succ, if_pos hQb, hcb] at e; omega
  · omega

/-- `cot (π / (2 j))`. -/
noncomputable def c (j : ℕ) : ℝ := Real.cot (π / (2 * (j : ℝ)))

lemma cot_sub (a b : ℝ) (ha : sin a ≠ 0) (hb : sin b ≠ 0) :
    Real.cot a - Real.cot b = sin (b - a) / (sin a * sin b) := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, sin_sub]
  field_simp

lemma c_nonneg (j : ℕ) (hj : 1 ≤ j) : 0 ≤ c j := by
  unfold c
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h0 : 0 < π / (2 * (j : ℝ)) := by positivity
  have h1 : π / (2 * (j : ℝ)) ≤ π / 2 := by
    apply div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by linarith)
  rw [Real.cot_eq_cos_div_sin]
  apply div_nonneg
  · exact cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h1
  · exact (sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])).le

lemma c_one : c 1 = 0 := by
  unfold c; norm_num [Real.cot_eq_cos_div_sin]

lemma c_two : c 2 = 1 := by
  unfold c
  rw [Real.cot_eq_cos_div_sin, show π / (2 * ((2 : ℕ) : ℝ)) = π / 4 by push_cast; ring,
    cos_pi_div_four, sin_pi_div_four]
  have : (√2 / 2 : ℝ) ≠ 0 := by positivity
  exact div_self this

lemma step1 (j : ℕ) (hj : 2 ≤ j) : c j ≤ c (j + 1) ∧ c (j + 1) ≤ c j + 1 := by
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  set a := π / (2 * ((j + 1 : ℕ) : ℝ)) with ha
  set b := π / (2 * (j : ℝ)) with hb
  have ha0 : 0 < a := by rw [ha]; positivity
  have hb0 : 0 < b := by rw [hb]; positivity
  have hab : a < b := by
    rw [ha, hb]; apply div_lt_div_of_pos_left pi_pos (by positivity); push_cast; linarith
  have hb4 : b ≤ π / 4 := by
    rw [hb]; apply div_le_div_of_nonneg_left pi_pos.le (by norm_num); linarith
  have hb79 : b < 0.79 := by linarith [pi_lt_d2]
  have hsa : 0 < sin a := sin_pos_of_pos_of_lt_pi ha0 (by linarith [pi_gt_d2])
  have hsb : 0 < sin b := sin_pos_of_pos_of_lt_pi hb0 (by linarith [pi_gt_d2])
  have hdiff : c (j + 1) - c j = sin (b - a) / (sin a * sin b) := by
    unfold c; rw [← ha, ← hb]; exact cot_sub a b hsa.ne' hsb.ne'
  have hsd : 0 ≤ sin (b - a) := (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_gt_d2])).le
  have hba : b - a = 2 * a * b / π := by
    rw [ha, hb]; field_simp; push_cast; ring
  have hla := sin_gt_sub_cube ha0
  have hlb := sin_gt_sub_cube hb0
  have hp : 2 * a * b / π ≤ 0.64 * (a * b) := by
    rw [div_le_iff₀ pi_pos]; nlinarith [pi_gt_d2, mul_pos ha0 hb0]
  have e1 : 0.89 ≤ 1 - a ^ 2 / 6 := by nlinarith
  have e2 : 0.89 ≤ 1 - b ^ 2 / 6 := by nlinarith
  have hprod : 0.79 * (a * b) ≤ (a - a ^ 3 / 6) * (b - b ^ 3 / 6) := by
    have : (a - a ^ 3 / 6) * (b - b ^ 3 / 6) = (a * b) * ((1 - a ^ 2 / 6) * (1 - b ^ 2 / 6)) := by ring
    rw [this]
    have : 0.79 ≤ (1 - a ^ 2 / 6) * (1 - b ^ 2 / 6) := by nlinarith
    nlinarith [mul_pos ha0 hb0]
  have hpa : 0 < a - a ^ 3 / 6 := by nlinarith
  have hpb : 0 < b - b ^ 3 / 6 := by nlinarith
  have hss : (a - a ^ 3 / 6) * (b - b ^ 3 / 6) ≤ sin a * sin b := by
    apply mul_le_mul hla.le hlb.le hpb.le hsa.le
  have hsle := sin_le (show 0 ≤ b - a by linarith)
  constructor
  · have : 0 ≤ c (j + 1) - c j := by rw [hdiff]; positivity
    linarith
  · have : c (j + 1) - c j ≤ 1 := by
      rw [hdiff, div_le_one (by positivity)]
      nlinarith [mul_pos ha0 hb0]
    linarith

lemma step2 (j : ℕ) (hj : 2 ≤ j) : c j + 11 / 10 ≤ c (j + 2) := by
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  set a := π / (2 * ((j + 2 : ℕ) : ℝ)) with ha
  set b := π / (2 * (j : ℝ)) with hb
  have ha0 : 0 < a := by rw [ha]; positivity
  have hb0 : 0 < b := by rw [hb]; positivity
  have hab : a < b := by
    rw [ha, hb]; apply div_lt_div_of_pos_left pi_pos (by positivity); push_cast; linarith
  have hb4 : b ≤ π / 4 := by
    rw [hb]; apply div_le_div_of_nonneg_left pi_pos.le (by norm_num); linarith
  have hb79 : b < 0.79 := by linarith [pi_lt_d2]
  have hsa : 0 < sin a := sin_pos_of_pos_of_lt_pi ha0 (by linarith [pi_gt_d2])
  have hsb : 0 < sin b := sin_pos_of_pos_of_lt_pi hb0 (by linarith [pi_gt_d2])
  have hdiff : c (j + 2) - c j = sin (b - a) / (sin a * sin b) := by
    unfold c; rw [← ha, ← hb]; exact cot_sub a b hsa.ne' hsb.ne'
  have hba : b - a = 4 * a * b / π := by
    rw [ha, hb]; field_simp; push_cast; ring
  have hd0 : 0 < b - a := by linarith
  have hld := sin_gt_sub_cube hd0
  have hp : 1.26 * (a * b) ≤ 4 * a * b / π := by
    rw [le_div_iff₀ pi_pos]; nlinarith [pi_lt_d2, mul_pos ha0 hb0]
  have hsa' := sin_le ha0.le
  have hsb' := sin_le hb0.le
  have hss : sin a * sin b ≤ a * b := mul_le_mul hsa' hsb' hsb.le ha0.le
  have e : 0.89 ≤ 1 - (b - a) ^ 2 / 6 := by nlinarith
  have hlow : 1.1 * (a * b) ≤ sin (b - a) := by
    have : (b - a) - (b - a) ^ 3 / 6 = (b - a) * (1 - (b - a) ^ 2 / 6) := by ring
    nlinarith [mul_pos ha0 hb0]
  have : 11 / 10 ≤ c (j + 2) - c j := by
    rw [hdiff, le_div_iff₀ (by positivity)]
    nlinarith [mul_pos ha0 hb0, mul_pos hsa hsb]
  linarith

/-- `w j = ⌈cot (π / (2 j))⌉₊`. -/
noncomputable def w (j : ℕ) : ℕ := ⌈c j⌉₊

lemma w_one : w 1 = 0 := by simp [w, c_one]
lemma w_two : w 2 = 1 := by simp [w, c_two]

lemma w_step (j : ℕ) (hj : 1 ≤ j) : w j ≤ w (j + 1) ∧ w (j + 1) ≤ w j + 1 := by
  rcases Nat.eq_or_lt_of_le hj with rfl | hj2
  · simp [w_one, w_two]
  have := step1 j hj2
  have h0 := c_nonneg j hj
  refine ⟨Nat.ceil_mono this.1, ?_⟩
  unfold w
  rw [← Nat.ceil_add_one h0]
  exact Nat.ceil_mono this.2

lemma w_step2 (j : ℕ) (hj : 1 ≤ j) : w j < w (j + 2) := by
  rcases Nat.eq_or_lt_of_le hj with rfl | hj2
  · have := (w_step 2 (by norm_num)).1
    rw [w_two] at this
    show w 1 < w 3
    rw [w_one]
    exact lt_of_lt_of_le one_pos this
  have := step2 j hj2
  have h0 := c_nonneg j hj
  have : w j + 1 ≤ w (j + 2) := by
    unfold w
    rw [← Nat.ceil_add_one h0]
    exact Nat.ceil_mono (by linarith)
  omega

lemma c_growth (m : ℕ) : 1 + 11 / 10 * (m : ℝ) ≤ c (2 + 2 * m) := by
  induction m with
  | zero => simp [c_two]
  | succ m ih =>
    have := step2 (2 + 2 * m) (by omega)
    rw [show 2 + 2 * (m + 1) = 2 + 2 * m + 2 by ring]
    push_cast at ih ⊢
    linarith

lemma w_growth (m : ℕ) : m + m / 10 ≤ w (2 + 2 * m) := by
  have h := c_growth m
  have hd : ((m / 10 : ℕ) : ℝ) ≤ (m : ℝ) / 10 := Nat.cast_div_le
  have : ((m + m / 10 : ℕ) : ℝ) ≤ c (2 + 2 * m) := by push_cast; linarith
  exact Nat.cast_le.mp (this.trans (Nat.le_ceil _))

lemma w_mono (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) : w i ≤ w j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => exact ih.trans (w_step j (by omega)).1

lemma hf (j : ℕ) (hj : 1 ≤ j) : f (-(j : ℤ)) = -(w j : ℤ) := by
  unfold f w
  have h0 := c_nonneg j hj
  have : Real.cot (π / (2 * (((-(j : ℤ)) : ℤ) : ℝ))) = - c j := by
    unfold c
    push_cast
    rw [mul_neg, div_neg, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, cos_neg, sin_neg,
      div_neg]
  rw [this, Int.floor_neg, Int.natCast_ceil_eq_ceil h0]

lemma hQ (k : ℕ) : InA223578 k ↔ 2 ≤ k ∧ w (k - 1) < w k ∧ w k < w (k + 1) := by
  by_cases hk : 2 ≤ k
  · have e1 : f (-(k : ℤ) - 1) = -(w (k + 1) : ℤ) := by
      rw [show -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) by push_cast; ring]; exact hf _ (by omega)
    have e2 : f (-(k : ℤ)) = -(w k : ℤ) := hf k (by omega)
    have e3 : f (-(k : ℤ) + 1) = -(w (k - 1) : ℤ) := by
      rw [show -(k : ℤ) + 1 = -((k - 1 : ℕ) : ℤ) by omega]; exact hf _ (by omega)
    unfold InA223578
    rw [e1, e2, e3]
    constructor
    · rintro ⟨_, a, b⟩; exact ⟨hk, by omega, by omega⟩
    · rintro ⟨_, a, b⟩; exact ⟨hk, by omega, by omega⟩
  · unfold InA223578; constructor
    · rintro ⟨h, _⟩; exact absurd h hk
    · rintro ⟨h, _⟩; exact absurd h hk

lemma hP (k : ℕ) : InA223577 k ↔ ∃ i, InA223578 i ∧ w i = k := by
  constructor
  · rintro ⟨hk, m, ⟨hm0, hmf⟩, huniq⟩
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, m = -(j : ℤ) := ⟨m.natAbs, by omega⟩
    have hj : 1 ≤ j := by omega
    rw [hf j hj] at hmf
    have hwj : w j = k := by omega
    have hj2 : 2 ≤ j := by
      by_contra h
      have : j = 1 := by omega
      subst this; rw [w_one] at hwj; omega
    refine ⟨j, (hQ j).2 ⟨hj2, ?_, ?_⟩, hwj⟩
    · by_contra hlt
      have hle := (w_step (j - 1) (by omega)).1
      rw [show j - 1 + 1 = j by omega] at hle
      have heq : w (j - 1) = w j := by omega
      have := huniq (-((j - 1 : ℕ) : ℤ)) ⟨by omega, by rw [hf _ (by omega)]; omega⟩
      omega
    · by_contra hlt
      have hle := (w_step j hj).1
      have heq : w (j + 1) = w j := by omega
      have := huniq (-((j + 1 : ℕ) : ℤ)) ⟨by omega, by rw [hf _ (by omega)]; omega⟩
      omega
  · rintro ⟨i, hi, rfl⟩
    have hq := (hQ i).1 hi
    refine ⟨by omega, -(i : ℤ), ⟨by omega, hf i (by omega)⟩, ?_⟩
    rintro m ⟨hm0, hmf⟩
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, m = -(j : ℤ) := ⟨m.natAbs, by omega⟩
    have hj : 1 ≤ j := by omega
    rw [hf j hj] at hmf
    have hwj : w j = w i := by omega
    by_contra hne
    have hne' : j ≠ i := by omega
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · have := w_mono j (i - 1) hj (by omega)
      rw [show i - 1 = i - 1 from rfl] at this
      omega
    · have := w_mono (i + 1) j (by omega) h
      omega

theorem solve : ∀ n : ℕ, 1 ≤ n → (A223577 n : ℚ) = ((A223578 n : ℚ) + n - 1) / 2 := by
  intro n hn
  have key := comb w w_one w_two w_step w_step2 w_growth InA223577 InA223578 hP hQ (n - 1)
  unfold A223577 A223578
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at key ⊢
  have : (2 * Nat.nth InA223577 N : ℚ) = (Nat.nth InA223578 N + N : ℕ) := by
    exact_mod_cast key
  push_cast at this ⊢
  linarith

end OMA.A223577Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a223577.main :=
  OMA.A223577Proof.solve
