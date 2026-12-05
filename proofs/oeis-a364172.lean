import OMAStatements.S_oeis_a364172
-- Credit: @LordMike. Shortened from the proof by @xor2k.
import Mathlib
open Finset Real


namespace OMA.P_oeis_a364172

open Nat

/-- P n = (n + 3) (n + 6) ... (4 n); Gamma(4n/3 + 1) = Gamma(n/3 + 1) * P n / 3^n. -/
def P (n : ℕ) : ℕ := ∏ j ∈ Icc 1 n, (n + 3 * j)

lemma P_ne_zero (n : ℕ) : P n ≠ 0 := by
  unfold P
  rw [prod_ne_zero_iff]
  intro j hj
  rw [mem_Icc] at hj
  omega

lemma cnt_window (q n a l : ℕ) (hq : Nat.Coprime q 3) (hl : l ≤ q) :
    (filter (fun j => q ∣ n + 3 * j) (Ico a (a + l))).card ≤ 1 := by
  have key : ∀ x y : ℕ, x < y → y < x + q → q ∣ n + 3 * x → q ∣ n + 3 * y → False := by
    intro x y hxy hyq hx hy
    have h1 : q ∣ (n + 3 * y) - (n + 3 * x) := Nat.dvd_sub hy hx
    rw [show n + 3 * y - (n + 3 * x) = (y - x) * 3 by omega] at h1
    have h2 : q ∣ y - x := hq.dvd_of_dvd_mul_right h1
    have h3 := Nat.le_of_dvd (by omega) h2
    omega
  rw [card_le_one]
  intro x hx y hy
  simp only [mem_filter, mem_Ico] at hx hy
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact key x y h (by omega) hx.2 hy.2
  · exact key y x h (by omega) hy.2 hx.2

lemma cnt_blocks (q n : ℕ) (hq : Nat.Coprime q 3) (A a : ℕ) :
    (filter (fun j => q ∣ n + 3 * j) (Ico a (a + q * A))).card ≤ A := by
  induction A with
  | zero => simp
  | succ A ih =>
    have hsplit : Ico a (a + q * (A + 1)) =
        Ico a (a + q * A) ∪ Ico (a + q * A) (a + q * A + q) := by
      rw [Ico_union_Ico_eq_Ico (by omega) (by omega)]
      congr 1
      ring
    rw [hsplit, filter_union]
    exact (card_union_le _ _).trans (Nat.add_le_add ih (cnt_window q n _ q hq le_rfl))

lemma cnt_le (q A r : ℕ) (hq : Nat.Coprime q 3) (hr : r < q) :
    (filter (fun j => q ∣ (q * A + r) + 3 * j) (Icc 1 (q * A + r))).card ≤
      A + (if q ≤ 4 * r then 1 else 0) := by
  have hsplit : Icc 1 (q * A + r) =
      Ico 1 (1 + q * A) ∪ Ico (1 + q * A) (1 + q * A + r) := by
    rw [Ico_union_Ico_eq_Ico (by omega) (by omega)]
    ext x
    simp only [mem_Icc, mem_Ico]
    omega
  rw [hsplit, filter_union]
  refine (card_union_le _ _).trans (Nat.add_le_add (cnt_blocks q _ hq A 1) ?_)
  split_ifs with h
  · exact cnt_window q _ _ r hq hr.le
  · rw [Nat.le_zero, Finset.card_eq_zero, filter_eq_empty_iff]
    intro x hx hd
    rw [mem_Ico] at hx
    have e : q * (4 * A) = 4 * (q * A) := by ring
    have h1 : q ∣ (q * A + r + 3 * x) - q * (4 * A) := Nat.dvd_sub hd (dvd_mul_right _ _)
    have h3 := Nat.le_of_dvd (by omega) h1
    omega

lemma floor_cop (q n : ℕ) (hq : Nat.Coprime q 3) (hq0 : 0 < q) :
    3 * n / q + 2 * n / q + (filter (fun j => q ∣ n + 3 * j) (Icc 1 n)).card ≤
      6 * n / q := by
  obtain ⟨A, r, hr, rfl⟩ : ∃ A r, r < q ∧ n = q * A + r :=
    ⟨n / q, n % q, Nat.mod_lt _ hq0, (Nat.div_add_mod n q).symm⟩
  have hc := cnt_le q A r hq hr
  have e1 : 3 * (q * A + r) / q = 3 * A + 3 * r / q := by
    rw [show 3 * (q * A + r) = q * (3 * A) + 3 * r by ring, Nat.mul_add_div hq0]
  have e2 : 2 * (q * A + r) / q = 2 * A + 2 * r / q := by
    rw [show 2 * (q * A + r) = q * (2 * A) + 2 * r by ring, Nat.mul_add_div hq0]
  have e3 : 6 * (q * A + r) / q = 6 * A + 6 * r / q := by
    rw [show 6 * (q * A + r) = q * (6 * A) + 6 * r by ring, Nat.mul_add_div hq0]
  rw [e1, e2, e3]
  have x1 := Nat.div_mul_le_self (3 * r) q
  have x2 := Nat.lt_mul_div_succ (3 * r) hq0
  have xb : 3 * r / q < 3 := Nat.div_lt_of_lt_mul (by omega)
  have y1 := Nat.div_mul_le_self (2 * r) q
  have y2 := Nat.lt_mul_div_succ (2 * r) hq0
  have yb : 2 * r / q < 2 := Nat.div_lt_of_lt_mul (by omega)
  have hw : 3 * r / q + 2 * r / q + (if q ≤ 4 * r then 1 else 0) ≤ 6 * r / q := by
    rw [Nat.le_div_iff_mul_le hq0]
    generalize 3 * r / q = x at *
    generalize 2 * r / q = y at *
    interval_cases x <;> interval_cases y <;> split_ifs <;> omega
  omega

lemma floor_p (p i n : ℕ) (hp : p.Prime) (h3 : n % 3 ≠ 0) :
    3 * n / p ^ i + 2 * n / p ^ i +
      (filter (fun j => p ^ i ∣ n + 3 * j) (Icc 1 n)).card ≤ 6 * n / p ^ i := by
  have hq0 : 0 < p ^ i := pow_pos hp.pos i
  by_cases hc : Nat.Coprime (p ^ i) 3
  · exact floor_cop (p ^ i) n hc hq0
  · have h3d : 3 ∣ p ^ i := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three, not_not] at hc
      exact hc
    have hz : (filter (fun j => p ^ i ∣ n + 3 * j) (Icc 1 n)).card = 0 := by
      rw [Finset.card_eq_zero, filter_eq_empty_iff]
      intro j _ hd
      have : 3 ∣ n + 3 * j := dvd_trans h3d hd
      omega
    rw [hz, Nat.add_zero]
    exact Nat.div_add_div_le_add_div.trans (Nat.div_le_div_right (by omega))

lemma fact_val (p n B : ℕ) (hp : p.Prime) (h : n < B) :
    (n !).factorization p = ∑ i ∈ Ico 1 B, n / p ^ i := by
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp]
  exact padicValNat_factorial (lt_of_le_of_lt (Nat.log_le_self _ _) h)

lemma fmul (a b p : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).factorization p = a.factorization p + b.factorization p := by
  rw [Nat.factorization_mul ha hb]; rfl

lemma P_val (p n B : ℕ) (hp : p.Prime) (h : 4 * n < B) :
    (P n).factorization p = ∑ i ∈ Ico 1 B,
      (filter (fun j => p ^ i ∣ n + 3 * j) (Icc 1 n)).card := by
  have key : ∀ j ∈ Icc 1 n, (n + 3 * j).factorization p =
      ∑ i ∈ Ico 1 B, if p ^ i ∣ n + 3 * j then 1 else 0 := by
    intro j hj
    rw [mem_Icc] at hj
    have hB : B < p ^ B := lt_of_lt_of_le (Nat.lt_pow_self (by norm_num : 1 < 2))
      (Nat.pow_le_pow_left hp.two_le B)
    rw [Nat.factorization_eq_card_pow_dvd_of_lt (b := B) hp (by omega) (by omega), card_filter]
  unfold P
  rw [Nat.factorization_prod (fun j hj => by rw [mem_Icc] at hj; omega),
    Finsupp.finsetSum_apply, sum_congr rfl key, sum_comm]
  simp only [card_filter]

lemma dvd_gen (n : ℕ) (h3 : n % 3 ≠ 0) : (3 * n)! * (2 * n)! * P n ∣ (6 * n)! := by
  have f := Nat.factorial_ne_zero
  have hP := P_ne_zero n
  rw [← Nat.factorization_le_iff_dvd (mul_ne_zero (mul_ne_zero (f _) (f _)) hP) (f _)]
  intro p
  by_cases hp : p.Prime
  · rw [fmul _ _ p (mul_ne_zero (f _) (f _)) hP, fmul _ _ p (f _) (f _)]
    rw [fact_val p _ (6 * n + 1) hp (by omega), fact_val p _ (6 * n + 1) hp (by omega),
      fact_val p _ (6 * n + 1) hp (by omega), P_val p n (6 * n + 1) hp (by omega)]
    simp only [← sum_add_distrib]
    exact sum_le_sum (fun i _ => floor_p p i n hp h3)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma gamma_shift (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    Gamma (x + k + 1) = Gamma (x + 1) * ∏ j ∈ Icc 1 k, (x + j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_Icc_succ_top (by omega), ← mul_assoc, ← ih]
    push_cast
    rw [show x + (k + 1 : ℝ) + 1 = (x + k + 1) + 1 by ring, Gamma_add_one (by positivity)]
    ring

lemma gamma_third (n : ℕ) :
    Gamma (4 * (n : ℝ) / 3 + 1) = Gamma ((n : ℝ) / 3 + 1) * ((P n : ℝ) / 3 ^ n) := by
  have h := gamma_shift ((n : ℝ) / 3) (by positivity) n
  rw [show (n : ℝ) / 3 + n + 1 = 4 * (n : ℝ) / 3 + 1 by ring] at h
  rw [h]
  congr 1
  have e : ∀ j : ℕ, (n : ℝ) / 3 + j = ((n : ℝ) + 3 * j) / 3 := by intro j; ring
  unfold P
  simp only [e]
  rw [prod_div_distrib, prod_const, Nat.card_Icc]
  push_cast
  simp

lemma a_gen (n : ℕ) (h3 : n % 3 ≠ 0) : ∃ z : ℤ, OMA.S_oeis_a364172.a n = (z : ℝ) := by
  obtain ⟨c, hc⟩ := dvd_gen n h3
  refine ⟨(3 ^ n * c : ℕ), ?_⟩
  unfold OMA.S_oeis_a364172.a
  rw [gamma_third]
  have e0 : (6 * (n : ℝ) + 1) = ((6 * n : ℕ) : ℝ) + 1 := by push_cast; ring
  have e1 : (2 * (n : ℝ) + 1) = ((2 * n : ℕ) : ℝ) + 1 := by push_cast; ring
  have e2 : (3 * (n : ℝ) + 1) = ((3 * n : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [e0, e2, e1]
  simp only [Gamma_nat_eq_factorial]
  have hc' : (((6 * n)! : ℕ) : ℝ) = (((3 * n)! * (2 * n)! * P n * c : ℕ) : ℝ) := by rw [hc]
  have hg : Gamma ((n : ℝ) / 3 + 1) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hP : (P n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (P_ne_zero n)
  rw [hc']
  push_cast
  field_simp

lemma floor_three (m q : ℕ) :
    9 * m / q + 6 * m / q + 4 * m / q ≤ 18 * m / q + m / q := by
  have h1 : m / q = 36 * m / q / 36 := by
    rw [Nat.div_div_eq_div_mul, show 36 * m = m * 36 by ring,
      Nat.mul_div_mul_right _ _ (by norm_num)]
  have h4 : 4 * m / q = 36 * m / q / 9 := by
    rw [Nat.div_div_eq_div_mul, show 36 * m = 4 * m * 9 by ring,
      Nat.mul_div_mul_right _ _ (by norm_num)]
  have h6 : 6 * m / q = 36 * m / q / 6 := by
    rw [Nat.div_div_eq_div_mul, show 36 * m = 6 * m * 6 by ring,
      Nat.mul_div_mul_right _ _ (by norm_num)]
  have h9 : 9 * m / q = 36 * m / q / 4 := by
    rw [Nat.div_div_eq_div_mul, show 36 * m = 9 * m * 4 by ring,
      Nat.mul_div_mul_right _ _ (by norm_num)]
  have h18 : 18 * m / q = 36 * m / q / 2 := by
    rw [Nat.div_div_eq_div_mul, show 36 * m = 18 * m * 2 by ring,
      Nat.mul_div_mul_right _ _ (by norm_num)]
  rw [h1, h4, h6, h9, h18]
  generalize 36 * m / q = j
  have hr : j % 36 < 36 := Nat.mod_lt _ (by norm_num)
  have hjd : j = 36 * (j / 36) + j % 36 := (Nat.div_add_mod j 36).symm
  generalize j % 36 = r at *
  generalize j / 36 = t at *
  subst hjd
  interval_cases r <;> omega

lemma dvd_three (m : ℕ) :
    (9 * m)! * (6 * m)! * (4 * m)! ∣ (18 * m)! * (m)! := by
  have f := Nat.factorial_ne_zero
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  · rw [fmul _ _ p (mul_ne_zero (f _) (f _)) (f _),
      fmul _ _ p (f _) (f _),
      fmul _ _ p (f _) (f _)]
    rw [fact_val p _ (18 * m + 1) hp (by omega),
      fact_val p _ (18 * m + 1) hp (by omega),
      fact_val p _ (18 * m + 1) hp (by omega),
      fact_val p _ (18 * m + 1) hp (by omega),
      fact_val p _ (18 * m + 1) hp (by omega)]
    simp only [← sum_add_distrib]
    exact sum_le_sum (fun i _ => floor_three m (p ^ i))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma a_three (m : ℕ) : ∃ z : ℤ, OMA.S_oeis_a364172.a (3 * m) = (z : ℝ) := by
  obtain ⟨c, hc⟩ := dvd_three m
  refine ⟨(c : ℤ), ?_⟩
  unfold OMA.S_oeis_a364172.a
  have e0 : (6 * ((3 * m : ℕ) : ℝ) + 1) = ((18 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e1 : (((3 * m : ℕ) : ℝ) / 3 + 1) = ((m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e2 : (3 * ((3 * m : ℕ) : ℝ) + 1) = ((9 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e3 : (2 * ((3 * m : ℕ) : ℝ) + 1) = ((6 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e4 : (4 * ((3 * m : ℕ) : ℝ) / 3 + 1) = ((4 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [e0, e1, e2, e3, e4]
  simp only [Gamma_nat_eq_factorial]
  have hc' : ((((18 * m)! * (m)! : ℕ) : ℝ)) =
      ((((9 * m)! * (6 * m)! * (4 * m)! * c : ℕ) : ℝ)) := by rw [hc]
  rw [div_eq_iff (by positivity)]
  push_cast at hc' ⊢
  rw [hc']; ring

end OMA.P_oeis_a364172

theorem OMA.solution : type_of% @OMA.S_oeis_a364172.main := by
  intro n
  by_cases h3 : n % 3 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m := ⟨n / 3, by omega⟩
    exact OMA.P_oeis_a364172.a_three m
  · exact OMA.P_oeis_a364172.a_gen n h3
