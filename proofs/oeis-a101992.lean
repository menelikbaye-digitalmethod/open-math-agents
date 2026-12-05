import OMAStatements.S_oeis_a101992
import Mathlib

/-!
Proof for A101992. With f(n) = 1/(n phi(n)) and phi(2k) = 2 phi(k) (k even), phi(2k) = phi(k) (k odd),
the limit is L = 1 - O/3 with O the sum of f over odd n. phi(n)^4 >= (16/27) n^3 for odd n
(multiplicativity) gives a telescoping tail bound K((m-2)^(-3/4) - m^(-3/4)); the sum over odd
n <= 281 is checked by the kernel, which gives 1.32 <= O <= 1.332.
-/

namespace OMA.P101992

theorem phi_cop6 : ∀ n : ℕ, n.Coprime 6 → n ^ 3 ≤ Nat.totient n ^ 4 := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro hc
    have hp5 : 5 ≤ p := by
      have h2 : ¬ p ∣ 6 := by
        intro hd
        have := Nat.Coprime.coprime_dvd_left (dvd_pow_self p hk.ne') hc
        exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd this hd)
      have : p ≠ 2 := fun h => h2 (h ▸ by norm_num)
      have : p ≠ 3 := fun h => h2 (h ▸ by norm_num)
      have : p ≠ 4 := fun h => by subst h; norm_num at hp
      have := hp.two_le
      omega
    rw [Nat.totient_prime_pow hp hk]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have h1 : p ^ 3 ≤ (p - 1) ^ 4 := by
      obtain ⟨r, rfl⟩ : ∃ r, p = r + 5 := ⟨p - 5, by omega⟩
      rw [show r + 5 - 1 = r + 4 by omega]
      ring_nf; nlinarith [sq_nonneg r, pow_pos (show 0 < r + 1 by omega) 3]
    calc (p ^ (j + 1)) ^ 3 = (p ^ j) ^ 3 * p ^ 3 := by ring
      _ ≤ (p ^ j) ^ 4 * (p - 1) ^ 4 := by
          apply Nat.mul_le_mul _ h1
          exact Nat.pow_le_pow_right (pow_pos hp.pos j) (by norm_num)
      _ = (p ^ j * (p - 1)) ^ 4 := by ring
  | zero => intro _; simp
  | one => intro _; simp
  | coprime a b _ _ hab iha ihb =>
    intro hc
    rw [Nat.totient_mul hab]
    have ha := iha (Nat.Coprime.coprime_dvd_left (dvd_mul_right a b) hc)
    have hb := ihb (Nat.Coprime.coprime_dvd_left (dvd_mul_left b a) hc)
    calc (a * b) ^ 3 = a ^ 3 * b ^ 3 := by ring
      _ ≤ Nat.totient a ^ 4 * Nat.totient b ^ 4 := Nat.mul_le_mul ha hb
      _ = _ := by ring

theorem phi_odd (n : ℕ) (hn : n ≠ 0) (h2 : ¬ 2 ∣ n) : 16 * n ^ 3 ≤ 27 * Nat.totient n ^ 4 := by
  obtain ⟨e, r, h3r, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn 3 (by norm_num)
  have h2r : ¬ 2 ∣ r := fun h => h2 (Dvd.dvd.mul_left h _)
  have hr6 : r.Coprime 6 := by
    rw [show (6:ℕ) = 2 * 3 by norm_num, Nat.coprime_mul_iff_right]
    exact ⟨(Nat.coprime_comm.mp ((Nat.prime_two.coprime_iff_not_dvd).mpr h2r)),
      (Nat.coprime_comm.mp ((Nat.prime_three.coprime_iff_not_dvd).mpr h3r))⟩
  have hcop : (3 ^ e).Coprime r :=
    Nat.Coprime.pow_left _ ((Nat.prime_three.coprime_iff_not_dvd).mpr h3r)
  rw [Nat.totient_mul hcop]
  have hr := phi_cop6 r hr6
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp; omega
  · rw [Nat.totient_prime_pow Nat.prime_three he]
    obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    try simp only [Nat.add_sub_cancel]
    have hj : (3 ^ j) ^ 3 ≤ (3 ^ j) ^ 4 := Nat.pow_le_pow_right (by positivity) (by norm_num)
    calc 16 * (3 ^ (j + 1) * r) ^ 3 = 16 * 27 * ((3 ^ j) ^ 3) * r ^ 3 := by ring
      _ ≤ 16 * 27 * ((3 ^ j) ^ 4) * Nat.totient r ^ 4 := by gcongr
      _ = 27 * (3 ^ j * (3 - 1) * Nat.totient r) ^ 4 := by ring

theorem phi_all (n : ℕ) (hn : n ≠ 0) : 2 * n ^ 3 ≤ 27 * Nat.totient n ^ 4 := by
  obtain ⟨e, r, h2r, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn 2 (by norm_num)
  have hr0 : r ≠ 0 := by rintro rfl; simp at hn
  have hcop : (2 ^ e).Coprime r :=
    Nat.Coprime.pow_left _ ((Nat.prime_two.coprime_iff_not_dvd).mpr h2r)
  rw [Nat.totient_mul hcop]
  have hr := phi_odd r hr0 h2r
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp; omega
  · rw [Nat.totient_prime_pow Nat.prime_two he]
    obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    try simp only [Nat.add_sub_cancel]
    have hj : (2 ^ j) ^ 3 ≤ (2 ^ j) ^ 4 := Nat.pow_le_pow_right (by positivity) (by norm_num)
    calc 2 * (2 ^ (j + 1) * r) ^ 3 = (2 ^ j) ^ 3 * (16 * r ^ 3) := by ring
      _ ≤ (2 ^ j) ^ 4 * (27 * Nat.totient r ^ 4) := by gcongr
      _ = 27 * (2 ^ j * (2 - 1) * Nat.totient r) ^ 4 := by ring

theorem tele_poly (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : b ^ 4 = a ^ 4 + 2) :
    3 * a ^ 3 ≤ 2 * b ^ 4 * (b ^ 3 - a ^ 3) := by
  have hab : a < b := by
    by_contra hc; push Not at hc
    have : b ^ 4 ≤ a ^ 4 := pow_le_pow_left₀ hb.le hc 4
    linarith
  -- 2 = b^4 - a^4 ≤ (b - a) * 4 b^3
  have h1 : 2 ≤ (b - a) * (4 * b ^ 3) := by
    nlinarith [mul_pos ha hb, sq_nonneg (b - a), mul_pos (sub_pos.2 hab) ha,
      mul_pos (mul_pos (sub_pos.2 hab) ha) ha, mul_pos (mul_pos (sub_pos.2 hab) ha) hb,
      mul_pos (mul_pos (sub_pos.2 hab) hb) hb, mul_pos (mul_pos (sub_pos.2 hab) ha) (mul_pos ha ha)]
  have h2 : (b - a) * (3 * a ^ 2) ≤ b ^ 3 - a ^ 3 := by
    nlinarith [mul_pos (sub_pos.2 hab) ha, mul_pos (mul_pos (sub_pos.2 hab) ha) (sub_pos.2 hab),
      mul_pos (mul_pos (sub_pos.2 hab) (sub_pos.2 hab)) (sub_pos.2 hab)]
  -- 2 b^4 (b^3-a^3) ≥ 2 b^4 (b-a) 3a^2 ≥ 3 a^2 b ≥ 3 a^3
  have h3 : 3 * a ^ 2 * b ≤ 2 * b ^ 4 * ((b - a) * (3 * a ^ 2)) := by
    have : 2 * b ^ 4 * ((b - a) * (3 * a ^ 2)) = (3 * a ^ 2 * b / 2) * ((b - a) * (4 * b ^ 3)) := by ring
    rw [this]
    have hp : 0 < 3 * a ^ 2 * b / 2 := by positivity
    nlinarith
  have h4 : 2 * b ^ 4 * ((b - a) * (3 * a ^ 2)) ≤ 2 * b ^ 4 * (b ^ 3 - a ^ 3) := by
    have : 0 ≤ 2 * b ^ 4 := by positivity
    exact mul_le_mul_of_nonneg_left h2 this
  nlinarith [mul_pos (mul_pos ha ha) (sub_pos.2 hab)]


open Filter Topology

noncomputable def f (n : ℕ) : ℝ := 1 / ((n : ℝ) * Nat.totient n)
noncomputable def q (x : ℝ) : ℝ := x ^ (1 / 4 : ℝ)
noncomputable def T (x : ℝ) : ℝ := (16 / 21) / q x ^ 3

theorem f_nonneg (n : ℕ) : 0 ≤ f n := by unfold f; positivity

theorem q_pow {x : ℝ} (hx : 0 ≤ x) : q x ^ 4 = x := by
  unfold q; rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

theorem q_pos {x : ℝ} (hx : 0 < x) : 0 < q x := Real.rpow_pos_of_pos hx _

theorem T_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ T x := by
  have := Real.rpow_nonneg hx (1 / 4)
  exact div_nonneg (by norm_num) (pow_nonneg this 3)

theorem f_odd_le (n : ℕ) (hn : n ≠ 0) (h2 : ¬ 2 ∣ n) :
    f n ≤ (8 / 7) / ((n : ℝ) * q n ^ 3) := by
  have ht : 0 < Nat.totient n := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  have hnr : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have htr : (0 : ℝ) < Nat.totient n := by exact_mod_cast ht
  have h := phi_odd n hn h2
  have hr : 16 * (n : ℝ) ^ 3 ≤ 27 * (Nat.totient n : ℝ) ^ 4 := by exact_mod_cast h
  have hq := q_pos hnr
  have h4 : (q n ^ 3) ^ 4 ≤ ((8 / 7) * (Nat.totient n : ℝ)) ^ 4 := by
    rw [show (q n ^ 3) ^ 4 = (q n ^ 4) ^ 3 by ring, q_pow hnr.le]
    nlinarith [pow_pos htr 4]
  have h3 : q n ^ 3 ≤ (8 / 7) * (Nat.totient n : ℝ) :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h4
  unfold f
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem tele (x : ℝ) (hx : 1 ≤ x) (n : ℕ) (hn : (n : ℝ) = x + 2) (h2 : ¬ 2 ∣ n) :
    f n ≤ T x - T (x + 2) := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn; linarith
  have h := f_odd_le n hn0 h2
  have ha := q_pos (show 0 < x by linarith)
  have hb := q_pos (show 0 < x + 2 by linarith)
  have hab : q (x + 2) ^ 4 = q x ^ 4 + 2 := by
    rw [q_pow (by linarith), q_pow (by linarith)]
  have hp := tele_poly (q x) (q (x + 2)) ha hb hab
  have e : (x + 2) * q (x + 2) ^ 3 = q (x + 2) ^ 4 * q (x + 2) ^ 3 := by
    rw [q_pow (show 0 ≤ x + 2 by linarith)]
  rw [hn, e] at h
  refine h.trans ?_
  unfold T
  rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ 8 / 21 * q (x + 2) ^ 3)
  nlinarith

theorem f_le (n : ℕ) : f n ≤ 2 * ((n : ℝ) ^ (7 / 4 : ℝ))⁻¹ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [f]
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ht : 0 < Nat.totient n := Nat.totient_pos.mpr hn
  have htr : (0 : ℝ) < Nat.totient n := by exact_mod_cast ht
  have hr : 2 * (n : ℝ) ^ 3 ≤ 27 * (Nat.totient n : ℝ) ^ 4 := by exact_mod_cast phi_all n hn.ne'
  have hr4 : ((n : ℝ) ^ (7 / 4 : ℝ)) ^ 4 = (n : ℝ) ^ 7 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnr.le]; norm_num
  have hpos : 0 < (n : ℝ) ^ (7 / 4 : ℝ) := Real.rpow_pos_of_pos hnr _
  have h4 : ((n : ℝ) ^ (7 / 4 : ℝ)) ^ 4 ≤ (2 * n * Nat.totient n) ^ 4 := by
    rw [hr4]
    have : (n : ℝ) ^ 3 ≤ 16 * (Nat.totient n : ℝ) ^ 4 := by nlinarith [pow_pos htr 4]
    have h44 : 0 < (n : ℝ) ^ 4 := by positivity
    calc (n : ℝ) ^ 7 = (n : ℝ) ^ 4 * (n : ℝ) ^ 3 := by ring
      _ ≤ (n : ℝ) ^ 4 * (16 * (Nat.totient n : ℝ) ^ 4) := mul_le_mul_of_nonneg_left this h44.le
      _ = (2 * n * Nat.totient n) ^ 4 := by ring
  have h3 : (n : ℝ) ^ (7 / 4 : ℝ) ≤ 2 * n * Nat.totient n :=
    (pow_le_pow_iff_left₀ hpos.le (by positivity) (by norm_num)).mp h4
  unfold f
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hpos]
  nlinarith

theorem f_summable : Summable f :=
  Summable.of_nonneg_of_le f_nonneg f_le
    ((Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 2)

def P (J : ℕ) : ℚ := ∑ j ∈ Finset.range J, 1 / (((2 * j + 1 : ℕ) : ℚ) * Nat.totient (2 * j + 1))

theorem P_val : (132 / 100 : ℚ) ≤ P 141 ∧ P 141 + 16 / (21 * 64) ≤ 1332 / 1000 := by
  decide +kernel

theorem P_cast (J : ℕ) : ((P J : ℚ) : ℝ) = ∑ j ∈ Finset.range J, f (2 * j + 1) := by
  unfold P f; push_cast; rfl

theorem tail (D : ℕ) : ∑ d ∈ Finset.range D, f (2 * (141 + d) + 1) ≤ T 281 - T (281 + 2 * D) := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ]
    have := tele (281 + 2 * D) (le_add_of_le_of_nonneg (by norm_num) (by positivity)) (2 * (141 + D) + 1) (by push_cast; ring) (by omega)
    have e : (281 : ℝ) + 2 * D + 2 = 281 + 2 * ((D + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [e] at this
    linarith

theorem T281 : T 281 ≤ 16 / (21 * 64) := by
  have hq := q_pos (show (0 : ℝ) < 281 by norm_num)
  have h4 : (4 : ℝ) ^ 4 ≤ q 281 ^ 4 := by rw [q_pow (by norm_num)]; norm_num
  have h1 : 4 ≤ q 281 := (pow_le_pow_iff_left₀ (by norm_num) hq.le (by norm_num)).mp h4
  have h3 : (64 : ℝ) ≤ q 281 ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) h1 3]
  unfold T
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem O_bounds : (132 / 100 : ℝ) ≤ ∑' j, f (2 * j + 1) ∧ ∑' j, f (2 * j + 1) ≤ 1332 / 1000 := by
  have hs : Summable (fun j => f (2 * j + 1)) :=
    f_summable.comp_injective (fun a b h => by omega)
  obtain ⟨h1, h2⟩ := P_val
  have h1' := (Rat.cast_le (K := ℝ)).mpr h1
  have h2' := (Rat.cast_le (K := ℝ)).mpr h2
  push_cast at h1' h2'
  rw [P_cast] at h1' h2'
  constructor
  · exact h1'.trans (hs.sum_le_tsum _ (fun i _ => f_nonneg _))
  · refine Real.tsum_le_of_sum_range_le (fun j => f_nonneg _) (fun n => ?_)
    rcases le_or_gt n 141 with hn | hn
    · have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
        (fun i _ _ => f_nonneg (2 * i + 1))
      linarith
    · obtain ⟨D, rfl⟩ : ∃ D, n = 141 + D := ⟨n - 141, by omega⟩
      rw [Finset.sum_range_add]
      have := tail D
      have := T_nonneg (x := 281 + 2 * D) (by positivity)
      have := T281
      linarith


noncomputable def g (i : ℕ) : ℝ := (-1 : ℝ) ^ i * f i

theorem s_eq (n : ℕ) (hn : 1 ≤ n) :
    ((OMA.S_oeis_a101992.s n : ℚ) : ℝ) = ∑ i ∈ Finset.range (n + 1), g i + 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [OMA.S_oeis_a101992.s, g, f, Finset.sum_range_succ]
  | succ n hn ih =>
    unfold OMA.S_oeis_a101992.s at ih ⊢
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ]
    push_cast at ih ⊢
    rw [ih]
    simp only [g, f]
    push_cast
    ring

theorem g_summable : Summable g := by
  refine Summable.of_norm_bounded f_summable (fun i => ?_)
  rw [g, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_of_nonneg (f_nonneg i)]

theorem f4 (k : ℕ) : f (2 * (2 * k)) = f (2 * k) / 4 := by
  unfold f
  rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_right 2 k)]
  push_cast
  rw [div_div, one_div, one_div]
  congr 1
  ring

theorem f2 (k : ℕ) : f (2 * (2 * k + 1)) = f (2 * k + 1) / 2 := by
  unfold f
  have hc : Nat.Coprime 2 (2 * k + 1) := (Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)
  rw [Nat.totient_mul hc, Nat.totient_two]
  push_cast
  rw [div_div, one_div, one_div]
  congr 1
  ring

theorem tsum_g : ∑' i, g i = -(∑' j, f (2 * j + 1)) / 3 := by
  have hf := f_summable
  have hg : Summable g := g_summable
  have i1 : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by simp only at h; omega
  have i2 : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by simp only at h; omega
  have h1 : ∑' k, g (2 * k) + ∑' k, g (2 * k + 1) = ∑' k, g k :=
    tsum_even_add_odd (hg.comp_injective i1) (hg.comp_injective i2)
  have s1 : Summable (fun k => f (2 * (2 * k))) :=
    hf.comp_injective (show Function.Injective (fun k : ℕ => 2 * (2 * k)) from
      fun a b h => by simp only at h; omega)
  have s2 : Summable (fun k => f (2 * (2 * k + 1))) :=
    hf.comp_injective (show Function.Injective (fun k : ℕ => 2 * (2 * k + 1)) from
      fun a b h => by simp only at h; omega)
  have h2 : ∑' k, f (2 * (2 * k)) + ∑' k, f (2 * (2 * k + 1)) = ∑' k, f (2 * k) :=
    tsum_even_add_odd (f := fun k => f (2 * k)) s1 s2
  have e1 : ∑' k, g (2 * k) = ∑' k, f (2 * k) := by
    refine tsum_congr (fun k => ?_)
    rw [g, pow_mul, neg_one_sq, one_pow, one_mul]
  have e2 : ∑' k, g (2 * k + 1) = -∑' k, f (2 * k + 1) := by
    rw [← tsum_neg]; refine tsum_congr (fun k => ?_)
    rw [g, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]
  have e3 : ∑' k, f (2 * (2 * k)) = (∑' k, f (2 * k)) / 4 := by
    rw [← tsum_div_const]; exact tsum_congr f4
  have e4 : ∑' k, f (2 * (2 * k + 1)) = (∑' k, f (2 * k + 1)) / 2 := by
    rw [← tsum_div_const]; exact tsum_congr f2
  rw [← h1, e1, e2]
  rw [e3, e4] at h2
  have : ∑' k, f (2 * k) = 2 / 3 * ∑' k, f (2 * k + 1) := by linarith
  rw [this]; ring

end OMA.P101992

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a101992.main := by
  refine ⟨∑' i, OMA.P101992.g i + 1, ?_, ?_⟩
  · have hf := OMA.P101992.f_summable
    have hg : Summable OMA.P101992.g := OMA.P101992.g_summable
    have ht := (tendsto_add_atTop_iff_nat 1).mpr hg.hasSum.tendsto_sum_nat
    refine (ht.add_const 1).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (OMA.P101992.s_eq n hn).symm
  · rw [OMA.P101992.tsum_g]
    obtain ⟨h1, h2⟩ := OMA.P101992.O_bounds
    rw [abs_le]
    constructor <;> linarith
