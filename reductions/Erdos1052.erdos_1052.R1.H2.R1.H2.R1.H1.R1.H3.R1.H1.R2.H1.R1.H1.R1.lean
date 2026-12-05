import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1
import Mathlib.NumberTheory.Fermat

/-!
# Uniform Fermat-witness floor, 6-bucket packing, and 4-way split for `R2.H1.R1.H1` (`v(3967) = 1`)

Built collaboratively via The HOMIES BOARD (Kevin, Neon, Codex, Fable, KimiK),
building on @ogawa-tdu (#55857) and @ChristFollower873461's odd-order donor observation.

In `R2.H1.R1.H1`, all eight core primes `{3, 5, 7, 19, 31, 223, 607, 3967}` are simple (`v = 1`),
`16 | padicValNat 2 n`, and `padicValNat 2 n % 64 != 32`:
1. **Clean bridge:** derives `∀ z ∈ S, 2100 ≤ z` (`adm_ge_2100`), the `5057 ≤ q` cutoff for
   exterior simple primes from the exact 8-prime ratio `1073741824 / 536977087` (`197.766 ppm` gap),
   `hall2100`, `hmod2`, and odd-exponent `1 mod 3` suppliers for `{223, 607, 3967}`.
2. **Uniform sharp Fermat witness (`65537 ≤ z0`):**
   - When `a % 32 = 16`, `z0 = 65537 ∈ S` (`z0 % 3 = 2`, `Even (v z0)`, `z0 | 2^a + 1`).
   - When `64 | a`, Lucas's theorem (`Nat.fermat_primeFactors_one_lt`) plus direct sieving of
     `F_6` (`67280421310721`), `F_7` (`2^128 + 1`), and our verified 37-case `sqMod` sieve for
     all `t ≥ 8` proves `114689 ≤ z0`!
3. **6-bucket arbitrary-`|S|` Bernoulli packing:** eliminates `7933, 8191 ∈ P` simultaneously,
   eliminates `S.card = 1` across `H4`, `H3` (`19423 ∉ P`), and `H1` (`19423 ∉ P`), and splits
   cleanly into 4 sharp subgoals (`H1`..`H4`), including `2 ≤ S.card ≤ 19`, `∀ w ∈ S, 2626 ≤ w`,
   and an explicit witness `w ∈ S \ {z0}` with `w ≤ 13000 * (S.card - 1)` in `H4` (above `a ≤ 64`).
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R2.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R2.H1.R1.H1
-- Credit: @KevinBigham

namespace Erdos1052R2H1R1H1

open Finset

/- ### 1. Pre-proved primes and elementary arithmetic helpers -/

private lemma prime_3 : Nat.Prime 3 := by norm_num
private lemma prime_5 : Nat.Prime 5 := by norm_num
private lemma prime_7 : Nat.Prime 7 := by norm_num
private lemma prime_19 : Nat.Prime 19 := by norm_num
private lemma prime_31 : Nat.Prime 31 := by norm_num
private lemma prime_223 : Nat.Prime 223 := by norm_num
private lemma prime_607 : Nat.Prime 607 := by norm_num
private lemma prime_3967 : Nat.Prime 3967 := by norm_num
private lemma prime_7933 : Nat.Prime 7933 := by norm_num
private lemma prime_8191 : Nat.Prime 8191 := by norm_num
private lemma prime_16381 : Nat.Prime 16381 := by norm_num
private lemma prime_19423 : Nat.Prime 19423 := by norm_num
private lemma prime_63463 : Nat.Prime 63463 := by norm_num
private lemma prime_65537 : Nat.Prime 65537 := by norm_num
private lemma prime_126943 : Nat.Prime 126943 := by norm_num
private lemma prime_131071 : Nat.Prime 131071 := by norm_num
private lemma prime_155383 : Nat.Prime 155383 := by norm_num

private lemma not_prime_of_mul {n a b : ℕ} (ha : 1 < a) (hb : 1 < b) (h : a * b = n) :
    ¬ n.Prime :=
  Nat.not_prime_of_dvd_of_lt ⟨b, h.symm⟩ ha (by nlinarith)

private lemma nat_cases_2 (t : ℕ) : t = 0 ∨ 1 ≤ t := by omega
private lemma nat_cases_3 (t : ℕ) : t = 0 ∨ t = 1 ∨ 2 ≤ t := by omega
private lemma nat_cases_4 (t : ℕ) : t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t := by omega
private lemma nat_cases_5 (t : ℕ) : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ 4 ≤ t := by omega
private lemma nat_cases_6 (t : ℕ) : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ 5 ≤ t := by omega
private lemma nat_cases_7 (t : ℕ) : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ 6 ≤ t := by omega
private lemma nat_cases_8 (t : ℕ) :
    t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ 7 ≤ t := by omega
private lemma nat_cases_16 (t : ℕ) :
    t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨
    t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ 15 ≤ t := by omega

private lemma solve_prod_eq {P D c k : ℚ} (hD : D ≠ 0) (hc : c ≠ 0)
    (h : P * (D * c) = k) : P = (k / c) / D := by
  field_simp [hD, hc]
  linarith

private lemma mul_inv_le_div {c D M : ℚ} (hc : 0 ≤ c) (hD0 : 0 < D) (_hM0 : 0 < M)
    (hDM : D ≤ M) : c / M ≤ c / D :=
  div_le_div_of_nonneg_left hc hD0 hDM

private lemma cap_anti {a b : ℚ} (ha : 1 < a) (hab : a ≤ b) :
    (b + 1) / (b - 1) ≤ (a + 1) / (a - 1) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma ratio_p_anti {a b : ℚ} (ha : 0 < a) (hab : a ≤ b) :
    (b + 1) / b ≤ (a + 1) / a := by
  rw [div_le_div_iff₀ (by linarith) ha]
  nlinarith

private lemma mod3_eq_one_of_ne {q : ℕ} (h3 : q ≠ 3) (hq : q.Prime) (hn2 : q % 3 ≠ 2) :
    q % 3 = 1 := by
  have h0 : q % 3 ≠ 0 := fun hz =>
    h3 ((Nat.prime_dvd_prime_iff_eq prime_3 hq).mp (Nat.dvd_of_mod_eq_zero hz)).symm
  omega

private lemma neg_one_ne_one_3967 : (-1 : ZMod 3967) ≠ 1 := by decide
private lemma zero_ne_neg_one_3967 : (0 : ZMod 3967) ≠ -1 := by decide

private lemma dvd_two_pow_add_one_even_contra {q k : ℕ}
    (hd : 3967 ∣ 1 + q ^ (k + k)) : False := by
  have h0 : ((1 + q ^ (k + k) : ℕ) : ZMod 3967) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h0
  set x : ZMod 3967 := (q : ZMod 3967) ^ k
  have hx2 : x ^ 2 = -1 := by
    have hpow : (q : ZMod 3967) ^ (k + k) = x ^ 2 := by
      dsimp only [x]
      rw [pow_add, sq]
    rw [hpow] at h0
    exact eq_neg_of_add_eq_zero_right h0
  have hx0 : x ≠ 0 := by
    intro hxz
    rw [hxz, zero_pow (by norm_num)] at hx2
    exact zero_ne_neg_one_3967 hx2
  have : Fact (Nat.Prime 3967) := ⟨prime_3967⟩
  have hflt : x ^ 3966 = 1 := ZMod.pow_card_sub_one_eq_one hx0
  have hneg : x ^ 3966 = (-1 : ZMod 3967) ^ 1983 := by
    rw [show (3966 : ℕ) = 2 * 1983 by norm_num, pow_mul, hx2]
  rw [hneg, Odd.neg_one_pow ⟨991, by norm_num⟩] at hflt
  exact neg_one_ne_one_3967 hflt

private lemma ordCompl2_two_pow (k : ℕ) : ordCompl[2] (2 ^ k) = 1 := by
  rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_same, Nat.div_self (by positivity)]

private lemma prod_one_add_le_quad {α : Type*} [DecidableEq α]
    (T : Finset α) (f : α → ℚ)
    (hf0 : ∀ i ∈ T, 0 ≤ f i) (hsum : ∑ i ∈ T, f i ≤ 1) :
    ∏ i ∈ T, (1 + f i) ≤ 1 + ∑ i ∈ T, f i + (∑ i ∈ T, f i) ^ 2 := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a t)
    have ht0 : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    have hs_nn : 0 ≤ ∑ i ∈ t, f i := Finset.sum_nonneg ht0
    have hsum_ins : f a + ∑ i ∈ t, f i ≤ 1 := by rwa [Finset.sum_insert ha] at hsum
    have hs1 : ∑ i ∈ t, f i ≤ 1 := by linarith
    have hih := ih ht0 hs1
    have hmul : (1 + f a) * ∏ i ∈ t, (1 + f i) ≤
        (1 + f a) * (1 + ∑ i ∈ t, f i + (∑ i ∈ t, f i) ^ 2) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    refine hmul.trans ?_
    have hsq : (∑ i ∈ t, f i) ^ 2 ≤ ∑ i ∈ t, f i := by nlinarith
    nlinarith

private lemma one_add_sum_le_prod {α : Type*} [DecidableEq α]
    (T : Finset α) (f : α → ℚ) (hf0 : ∀ i ∈ T, 0 ≤ f i) :
    1 + ∑ i ∈ T, f i ≤ ∏ i ∈ T, (1 + f i) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a t)
    have ht0 : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    have hs_nn : 0 ≤ ∑ i ∈ t, f i := Finset.sum_nonneg ht0
    have hih := ih ht0
    nlinarith

private lemma pow_inv_one_sub_le {u : ℚ} {M : ℕ} (_hu0 : 0 ≤ u) (hMu : (M : ℚ) * u < 1) :
    (1 / (1 - u)) ^ M ≤ 1 / (1 - (M : ℚ) * u) := by
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · simp
  · have hM1 : (1 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hMpos
    have hu1 : u < 1 := by nlinarith
    have h1Mu : 0 < 1 - (M : ℚ) * u := by linarith
    have hbern : 1 - (M : ℚ) * u ≤ (1 - u) ^ M := by
      have h := one_add_mul_le_pow (show (-2 : ℚ) ≤ -u by linarith) M
      have h1 : (1 : ℚ) + -u = 1 - u := by ring
      rw [h1] at h
      linarith
    rw [one_div_pow]
    exact one_div_le_one_div_of_le h1Mu hbern

/- ### 2. Factor-2 and factor-4 telescoping bounds and elementary `∏ (1 + x)` inequality -/

private lemma ratio_anti {a b : ℚ} (hb : 0 < b) (hab : b ≤ a) :
    (a + 2) / (a + 1) ≤ (b + 2) / (b + 1) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma prod_ratio_le_aux (n : ℕ) {f : ℕ → ℚ} {y0 : ℚ}
    (hy0 : 0 < y0) (hf : ∀ i < n, (2 : ℚ) ^ i * y0 ≤ f i) :
    ∏ i ∈ Finset.range n, (f i + 2) / (f i + 1) ≤
      (2 : ℚ) ^ n * (y0 + 2) / ((2 : ℚ) ^ n * y0 + 2) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, pow_zero, one_mul]
    rw [div_self (by linarith)]
  | succ n ih =>
    rw [Finset.prod_range_succ]
    have hih := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hfn : (2 : ℚ) ^ n * y0 ≤ f n := hf n (Nat.lt_succ_self n)
    have hpos2 : (0 : ℚ) < (2 : ℚ) ^ n * y0 := by positivity
    have hstep : (f n + 2) / (f n + 1) ≤ ((2 : ℚ) ^ n * y0 + 2) / ((2 : ℚ) ^ n * y0 + 1) :=
      ratio_anti hpos2 hfn
    have hnonneg : (0 : ℚ) ≤ (f n + 2) / (f n + 1) := by
      have : (0 : ℚ) < f n := lt_of_lt_of_le hpos2 hfn
      positivity
    have hmul := mul_le_mul hih hstep hnonneg (by positivity)
    refine hmul.trans ?_
    have h1 : (0 : ℚ) < (2 : ℚ) ^ n * y0 + 2 := by linarith
    have h2 : (0 : ℚ) < (2 : ℚ) ^ n * y0 + 1 := by linarith
    have h3 : (0 : ℚ) < (2 : ℚ) ^ (n + 1) * y0 + 2 := by
      have : (0 : ℚ) < (2 : ℚ) ^ (n + 1) * y0 := by positivity
      linarith
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos h1 h2) h3]
    apply le_of_eq
    rw [pow_succ]
    ring

private lemma prod_ratio_le_of_doubling {n : ℕ} {f : ℕ → ℚ} {y0 : ℚ}
    (hy0 : 0 < y0) (hf : ∀ i < n, (2 : ℚ) ^ i * y0 ≤ f i) :
    ∏ i ∈ Finset.range n, (f i + 2) / (f i + 1) ≤ (y0 + 2) / y0 := by
  refine (prod_ratio_le_aux n hy0 hf).trans ?_
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
  rw [div_le_div_iff₀ (by nlinarith) hy0]
  nlinarith

private lemma prod_four_aux (m : ℕ) {z : ℚ} (hz : 2 ≤ z) :
    ∏ j ∈ Finset.range (m + 1), (3 * (4 : ℚ) ^ j * z - 1) / (3 * (4 : ℚ) ^ j * z - 4) =
      (3 * (4 : ℚ) ^ m * z - 1) / ((4 : ℚ) ^ m * (3 * z - 4)) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih]
    have h4m : (1 : ℚ) ≤ (4 : ℚ) ^ m := one_le_pow₀ (by norm_num)
    have h4m1 : (1 : ℚ) ≤ (4 : ℚ) ^ (m + 1) := one_le_pow₀ (by norm_num)
    have h1 : (0 : ℚ) < (4 : ℚ) ^ m * (3 * z - 4) := by nlinarith
    have h2 : (0 : ℚ) < 3 * (4 : ℚ) ^ (m + 1) * z - 4 := by nlinarith
    have h3 : (0 : ℚ) < (4 : ℚ) ^ (m + 1) * (3 * z - 4) := by nlinarith
    rw [div_mul_div_comm, div_eq_div_iff (mul_pos h1 h2).ne' h3.ne']
    rw [pow_succ]
    ring

private lemma prod_four_le (n : ℕ) {z : ℚ} (hz : 2 ≤ z) :
    ∏ j ∈ Finset.range n, ((4 : ℚ) ^ j * z) / ((4 : ℚ) ^ j * z - 1) ≤
      (3 * z) / (3 * z - 4) := by
  cases n with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    rw [one_le_div (by linarith)]
    linarith
  | succ m =>
    have hle1 : ∏ j ∈ Finset.range (m + 1), ((4 : ℚ) ^ j * z) / ((4 : ℚ) ^ j * z - 1) ≤
        ∏ j ∈ Finset.range (m + 1), (3 * (4 : ℚ) ^ j * z - 1) / (3 * (4 : ℚ) ^ j * z - 4) := by
      refine Finset.prod_le_prod (fun j _ => ?_) (fun j _ => ?_)
      · have h4j : (1 : ℚ) ≤ (4 : ℚ) ^ j := one_le_pow₀ (by norm_num)
        have : (0 : ℚ) < (4 : ℚ) ^ j * z - 1 := by nlinarith
        positivity
      · have h4j : (1 : ℚ) ≤ (4 : ℚ) ^ j := one_le_pow₀ (by norm_num)
        have h1 : (0 : ℚ) < (4 : ℚ) ^ j * z - 1 := by nlinarith
        have h2 : (0 : ℚ) < 3 * (4 : ℚ) ^ j * z - 4 := by nlinarith
        rw [div_le_div_iff₀ h1 h2]
        nlinarith
    refine hle1.trans ?_
    rw [prod_four_aux m hz]
    have h4m : (0 : ℚ) < (4 : ℚ) ^ m := by positivity
    have h3z : (0 : ℚ) < 3 * z - 4 := by linarith
    rw [div_le_div_iff₀ (mul_pos h4m h3z) h3z]
    nlinarith

private lemma one_le_prod_rat {α : Type*} [DecidableEq α]
    {s : Finset α} {f : α → ℚ} (h1 : ∀ x ∈ s, 1 ≤ f x) :
    1 ≤ ∏ x ∈ s, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 := h1 a (Finset.mem_insert_self a t)
    have ht1 := ih (fun x hx => h1 x (Finset.mem_insert_of_mem hx))
    nlinarith

private lemma prod_le_prod_of_subset_ge_one {α : Type*} [DecidableEq α]
    {s t : Finset α} {f : α → ℚ} (hst : s ⊆ t) (h1 : ∀ x ∈ t, 1 ≤ f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  rw [← Finset.prod_sdiff hst]
  have hge : 1 ≤ ∏ x ∈ t \ s, f x :=
    one_le_prod_rat (fun x hx => h1 x (Finset.mem_sdiff.mp hx).1)
  have hnn : 0 ≤ ∏ x ∈ s, f x :=
    Finset.prod_nonneg (fun x hx => by linarith [h1 x (hst hx)])
  nlinarith

private lemma prod_le_prod_range_of_inj {α : Type*} [DecidableEq α]
    {s : Finset α} {N : ℕ} {g : α → ℕ} {u : α → ℚ} {v : ℕ → ℚ}
    (hg_lt : ∀ x ∈ s, g x < N)
    (hg_inj : Set.InjOn g s)
    (huv : ∀ x ∈ s, u x ≤ v (g x))
    (hu0 : ∀ x ∈ s, 0 ≤ u x)
    (hv1 : ∀ i < N, 1 ≤ v i) :
    ∏ x ∈ s, u x ≤ ∏ i ∈ Finset.range N, v i := by
  calc ∏ x ∈ s, u x
      ≤ ∏ x ∈ s, v (g x) := Finset.prod_le_prod hu0 huv
    _ = ∏ i ∈ s.image g, v i := (Finset.prod_image (by simpa [Set.InjOn] using hg_inj)).symm
    _ ≤ ∏ i ∈ Finset.range N, v i :=
        prod_le_prod_of_subset_ge_one
          (fun i hi => by
            rcases Finset.mem_image.mp hi with ⟨x, hx, rfl⟩
            exact Finset.mem_range.mpr (hg_lt x hx))
          (fun i hi => hv1 i (Finset.mem_range.mp hi))

private lemma prod_one_add_le_inv_one_sub_sum {α : Type*} [DecidableEq α]
    (s : Finset α) (x : α → ℚ)
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hsum : ∑ i ∈ s, x i < 1) :
    ∏ i ∈ s, (1 + x i) ≤ 1 / (1 - ∑ i ∈ s, x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ x a := hx0 a (Finset.mem_insert_self a t)
    have ht0 : ∀ i ∈ t, 0 ≤ x i := fun i hi => hx0 i (Finset.mem_insert_of_mem hi)
    have htsum_nn : 0 ≤ ∑ i ∈ t, x i := Finset.sum_nonneg ht0
    have hsum_ins : x a + ∑ i ∈ t, x i < 1 := by rwa [Finset.sum_insert ha] at hsum
    have htsum : ∑ i ∈ t, x i < 1 := by linarith
    have hih := ih ht0 htsum
    have hmul : (1 + x a) * ∏ i ∈ t, (1 + x i) ≤ (1 + x a) * (1 / (1 - ∑ i ∈ t, x i)) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    refine hmul.trans ?_
    have hd1 : 0 < 1 - ∑ i ∈ t, x i := by linarith
    have hd2 : 0 < 1 - (x a + ∑ i ∈ t, x i) := by linarith
    rw [mul_one_div, div_le_div_iff₀ hd1 hd2]
    nlinarith

/- ### 3. Refined 1-step forest-to-starts peeling -/

private lemma two_mul_le_succ_of_dvd {q p : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hd : q ∣ p + 1) : 2 * q ≤ p + 1 := by
  have h2p : 2 ∣ p + 1 := by
    obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨m + 1, by omega⟩
  have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
  exact Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h2p hd)

private noncomputable def buildChain (A : Finset ℕ) : ℕ → ℕ → List ℕ
  | 0, x => [x]
  | k + 1, x =>
    if h : ∃ p ∈ A, x ∣ p + 1 then
      x :: buildChain A k (Classical.choose h)
    else [x]

private lemma buildChain_spec (A : Finset ℕ)
    (hA_prime : ∀ p ∈ A, p.Prime ∧ 3 ≤ p) :
    ∀ k x, x ∈ A → (A.filter (· > x)).card ≤ k →
      let L := buildChain A k x
      ∃ hL : L ≠ [],
        L[0]'(List.length_pos_of_ne_nil hL) = x ∧
        (∀ y ∈ L, y ∈ A) ∧
        (∀ i, (hi : i + 1 < L.length) → L[i] ∣ L[i + 1] + 1 ∧ 2 * L[i] ≤ L[i + 1] + 1) ∧
        (∀ p ∈ A, ¬ L.getLast hL ∣ p + 1) := by
  intro k
  induction k with
  | zero =>
    intro x hx hcard
    have hno : ∀ p ∈ A, ¬ x ∣ p + 1 := by
      intro p hp hd
      have h2 := two_mul_le_succ_of_dvd (hA_prime x hx).1 (hA_prime x hx).2
        (hA_prime p hp).1 (hA_prime p hp).2 hd
      have hgt : p > x := by have := (hA_prime x hx).2; omega
      have hmem : p ∈ A.filter (· > x) := Finset.mem_filter.mpr ⟨hp, hgt⟩
      have hpos := Finset.card_pos.mpr ⟨p, hmem⟩
      omega
    refine ⟨by simp [buildChain], rfl, ?_, ?_, ?_⟩
    · intro y hy
      simp only [buildChain, List.mem_singleton] at hy
      exact hy ▸ hx
    · intro i hi
      simp [buildChain] at hi
    · simpa [buildChain] using hno
  | succ k ih =>
    intro x hx hcard
    by_cases h : ∃ p ∈ A, x ∣ p + 1
    · set y := Classical.choose h
      have hyA : y ∈ A := (Classical.choose_spec h).1
      have hxy : x ∣ y + 1 := (Classical.choose_spec h).2
      have h2xy : 2 * x ≤ y + 1 :=
        two_mul_le_succ_of_dvd (hA_prime x hx).1 (hA_prime x hx).2
          (hA_prime y hyA).1 (hA_prime y hyA).2 hxy
      have hlt : x < y := by have := (hA_prime x hx).2; omega
      have hsub : A.filter (· > y) ⊂ A.filter (· > x) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨y, Finset.mem_filter.mpr ⟨hyA, hlt⟩, by simp⟩
        · intro z hz
          have ⟨hzA, hzy⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨hzA, lt_trans hlt hzy⟩
      have hcard' : (A.filter (· > y)).card ≤ k := by
        have := Finset.card_lt_card hsub
        omega
      obtain ⟨hL', hhead', hmem', hstep', hlast'⟩ := ih y hyA hcard'
      have hdef : buildChain A (k + 1) x = x :: buildChain A k y := by
        simp [buildChain, h, y]
      refine ⟨by rw [hdef]; simp, ?_, ?_, ?_, ?_⟩
      · simp [hdef]
      · intro z hz
        rw [hdef] at hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hx
        · exact hmem' z hz'
      · intro i hi
        cases i with
        | zero =>
          simp only [hdef, List.getElem_cons_zero, List.getElem_cons_succ, hhead']
          exact ⟨hxy, h2xy⟩
        | succ j =>
          simp only [hdef, List.getElem_cons_succ]
          exact hstep' j (by simpa [hdef] using hi)
      · intro p hp
        have hgl : (buildChain A (k + 1) x).getLast (by rw [hdef]; simp) =
            (buildChain A k y).getLast hL' := by
          simp [hdef, List.getLast_cons hL']
        rw [hgl]
        exact hlast' p hp
    · have hdef : buildChain A (k + 1) x = [x] := by simp [buildChain, h]
      refine ⟨by rw [hdef]; simp, by simp [hdef], ?_, ?_, ?_⟩
      · intro z hz
        rw [hdef, List.mem_singleton] at hz
        exact hz ▸ hx
      · intro i hi
        simp [hdef] at hi
      · intro p hp hd
        have hgl : (buildChain A (k + 1) x).getLast (by rw [hdef]; simp) = x := by
          simp [hdef]
        rw [hgl] at hd
        exact h ⟨p, hp, hd⟩

private lemma chain_doubling {L : List ℕ} (hL : L ≠ [])
    (hge3 : ∀ y ∈ L, 3 ≤ y)
    (hstep : ∀ i, (hi : i + 1 < L.length) → 2 * L[i] ≤ L[i + 1] + 1) :
    ∀ i, (hi : i < L.length) →
      2 ^ i * (L[0]'(List.length_pos_of_ne_nil hL) - 1) ≤ L[i] - 1 := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have hi' : i < L.length := Nat.lt_of_succ_lt hi
    have hprev := ih hi'
    have hs := hstep i hi
    have hli : 3 ≤ L[i] := hge3 _ (List.getElem_mem hi')
    have hli1 : 3 ≤ L[i + 1] := hge3 _ (List.getElem_mem hi)
    have h2 : 2 * (L[i] - 1) ≤ L[i + 1] - 1 := by omega
    calc 2 ^ (i + 1) * (L[0]'(List.length_pos_of_ne_nil hL) - 1)
        = 2 * (2 ^ i * (L[0]'(List.length_pos_of_ne_nil hL) - 1)) := by ring
      _ ≤ 2 * (L[i] - 1) := Nat.mul_le_mul_left 2 hprev
      _ ≤ L[i + 1] - 1 := h2

private lemma chain_strictMono {L : List ℕ}
    (hge3 : ∀ y ∈ L, 3 ≤ y)
    (hstep : ∀ i, (hi : i + 1 < L.length) → 2 * L[i] ≤ L[i + 1] + 1) :
    ∀ i j, (hi : i < L.length) → (hj : j < L.length) → i < j → L[i] < L[j] := by
  intro i j hi hj hij
  induction j with
  | zero => omega
  | succ j ih =>
    have hj' : j < L.length := Nat.lt_of_succ_lt hj
    have hs := hstep j hj
    have hlj : 3 ≤ L[j] := hge3 _ (List.getElem_mem hj')
    have hlt1 : L[j] < L[j + 1] := by omega
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hlt | rfl
    · exact lt_trans (ih hj' hlt) hlt1
    · exact hlt1

private lemma chain_prod_le {L : List ℕ} (hL : L ≠ [])
    (hge3 : ∀ y ∈ L, 3 ≤ y)
    (hstep : ∀ i, (hi : i + 1 < L.length) → 2 * L[i] ≤ L[i + 1] + 1) :
    ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤
      ((L[0]'(List.length_pos_of_ne_nil hL) : ℚ) + 1) /
        ((L[0]'(List.length_pos_of_ne_nil hL) : ℚ) - 1) := by
  have hLpos : 0 < L.length := List.length_pos_of_ne_nil hL
  have hnodup : L.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    ext
    dsimp only at heq ⊢
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (chain_strictMono hge3 hstep i j hi hj hlt) heq
    · exact ne_of_gt (chain_strictMono hge3 hstep j i hj hi hgt) heq
  have hfin_eq : ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p =
      ∏ i ∈ Finset.range L.length, ((L.getD i 0 : ℚ) + 1) / (L.getD i 0 : ℚ) := by
    rw [List.prod_toFinset _ hnodup]
    clear hnodup hge3 hstep hL hLpos
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      rw [Finset.prod_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, mul_comm]
      rw [ih]
  rw [hfin_eq]
  have hx0_ge3 : 3 ≤ L[0]'hLpos := hge3 _ (List.getElem_mem hLpos)
  have hy0 : (0 : ℚ) < (L[0]'hLpos : ℚ) - 1 := by
    have : (3 : ℚ) ≤ (L[0]'hLpos : ℚ) := by exact_mod_cast hx0_ge3
    linarith
  have hcongr : ∏ i ∈ Finset.range L.length, ((L.getD i 0 : ℚ) + 1) / (L.getD i 0 : ℚ) =
      ∏ i ∈ Finset.range L.length, (((L.getD i 0 : ℚ) - 1) + 2) / (((L.getD i 0 : ℚ) - 1) + 1) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    ring
  rw [hcongr]
  have hdbl := chain_doubling hL hge3 hstep
  have hle := prod_ratio_le_of_doubling (n := L.length)
    (f := fun i => (L.getD i 0 : ℚ) - 1) (y0 := (L[0]'hLpos : ℚ) - 1) hy0 (fun i hi => by
      have hget : L.getD i 0 = L[i] := List.getD_eq_getElem _ _ hi
      rw [hget]
      have h1 := hdbl i hi
      have hli : 3 ≤ L[i] := hge3 _ (List.getElem_mem hi)
      have h1q : ((2 ^ i * (L[0]'hLpos - 1) : ℕ) : ℚ) ≤ ((L[i] - 1 : ℕ) : ℚ) := by exact_mod_cast h1
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_sub (by omega : 1 ≤ L[0]'hLpos), Nat.cast_sub (by omega : 1 ≤ L[i]),
        Nat.cast_one] at h1q
      exact h1q)
  refine hle.trans_eq ?_
  ring

private lemma chain_prod_le_refined {L : List ℕ} (hL : L ≠ []) {c_lb : ℕ} (hc3 : 3 ≤ c_lb)
    (hge3 : ∀ y ∈ L, 3 ≤ y)
    (hstep : ∀ i, (hi : i + 1 < L.length) → 2 * L[i] ≤ L[i + 1] + 1)
    (hnext : ∀ (h1 : 1 < L.length), c_lb ≤ L[1]'h1) :
    ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤
      (((L[0]'(List.length_pos_of_ne_nil hL) : ℚ) + 1) / (L[0]'(List.length_pos_of_ne_nil hL) : ℚ)) *
        (((c_lb : ℚ) + 1) / ((c_lb : ℚ) - 1)) := by
  cases L with
  | nil => exact (hL rfl).elim
  | cons x rest =>
    cases rest with
    | nil =>
      simp only [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (Finset.notMem_empty _),
        Finset.prod_empty, mul_one, List.getElem_cons_zero]
      have hx3 : (3 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hge3 x (by simp)
      have hc3q : (3 : ℚ) ≤ (c_lb : ℚ) := by exact_mod_cast hc3
      have hge1 : (1 : ℚ) ≤ ((c_lb : ℚ) + 1) / ((c_lb : ℚ) - 1) := by
        rw [one_le_div (by linarith)]; linarith
      have hnn : (0 : ℚ) ≤ ((x : ℚ) + 1) / (x : ℚ) := by positivity
      calc ((x : ℚ) + 1) / (x : ℚ)
          = (((x : ℚ) + 1) / (x : ℚ)) * 1 := (mul_one _).symm
        _ ≤ (((x : ℚ) + 1) / (x : ℚ)) * (((c_lb : ℚ) + 1) / ((c_lb : ℚ) - 1)) :=
            mul_le_mul_of_nonneg_left hge1 hnn
    | cons y rest' =>
      have hy_ge : c_lb ≤ y := by
        have h1 : 1 < (x :: y :: rest').length := by simp
        have := hnext h1
        simpa using this
      set R := y :: rest'
      have hRne : R ≠ [] := List.cons_ne_nil _ _
      have hx_not_R : x ∉ R.toFinset := by
        intro hxR
        have hxR' : x ∈ R := List.mem_toFinset.mp hxR
        obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hxR'
        have hj' : j + 1 < (x :: y :: rest').length := by
          dsimp only [R] at hj; simp only [List.length_cons] at hj ⊢; omega
        have hlt := chain_strictMono hge3 hstep 0 (j + 1) (by simp) hj' (by omega)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
        exact ne_of_lt hlt hj_eq.symm
      rw [List.toFinset_cons, Finset.prod_insert hx_not_R]
      have hR_prod : ∏ p ∈ R.toFinset, ((p : ℚ) + 1) / p ≤ ((y : ℚ) + 1) / ((y : ℚ) - 1) := by
        have hcp := chain_prod_le (L := R) hRne (fun u hu => hge3 u (List.mem_cons_of_mem x hu))
          (fun i hi => by
            have := hstep (i + 1) (by simp [R] at hi ⊢; omega)
            simpa [R] using this)
        simpa [R] using hcp
      have hy_le : ((y : ℚ) + 1) / ((y : ℚ) - 1) ≤ ((c_lb : ℚ) + 1) / ((c_lb : ℚ) - 1) := by
        have hc3q : (3 : ℚ) ≤ (c_lb : ℚ) := by exact_mod_cast hc3
        have hyq : (c_lb : ℚ) ≤ (y : ℚ) := by exact_mod_cast hy_ge
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      have hxnn : (0 : ℚ) ≤ ((x : ℚ) + 1) / (x : ℚ) := by
        have : (3 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hge3 x (by simp)
        positivity
      simp only [List.getElem_cons_zero]
      exact mul_le_mul_of_nonneg_left (hR_prod.trans hy_le) hxnn

private lemma forest_prod_le_refined {A : Finset ℕ} {cap : ℕ → ℚ}
    (hA_prime : ∀ p ∈ A, p.Prime ∧ 3 ≤ p)
    (hA_uniq : ∀ q ∈ A, ∀ p₁ ∈ A, ∀ p₂ ∈ A, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂)
    (hcap1 : ∀ s ∈ A, 1 ≤ cap s)
    (hcap_chain : ∀ L : List ℕ, (hL : L ≠ []) → (∀ y ∈ L, y ∈ A) →
      (∀ i, (hi : i + 1 < L.length) → L[i] ∣ L[i + 1] + 1 ∧ 2 * L[i] ≤ L[i + 1] + 1) →
      ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤ cap (L[0]'(List.length_pos_of_ne_nil hL))) :
    ∏ p ∈ A, ((p : ℚ) + 1) / p ≤
      ∏ s ∈ A.filter (fun s => ∀ r ∈ A, ¬ r ∣ s + 1), cap s := by
  classical
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | h m ih =>
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp
    · set s := A.min' hne
      have hsA : s ∈ A := Finset.min'_mem A hne
      have hsStart : s ∈ A.filter (fun u => ∀ r ∈ A, ¬ r ∣ u + 1) := by
        refine Finset.mem_filter.mpr ⟨hsA, fun r hr hd => ?_⟩
        have h2 := two_mul_le_succ_of_dvd (hA_prime r hr).1 (hA_prime r hr).2
          (hA_prime s hsA).1 (hA_prime s hsA).2 hd
        have hle := Finset.min'_le A r hr
        have hr3 := (hA_prime r hr).2
        omega
      obtain ⟨hL, hhead, hmemL, hstepL, hlastL⟩ :=
        buildChain_spec A hA_prime (A.filter (· > s)).card s hsA le_rfl
      set L := buildChain A (A.filter (· > s)).card s
      set C := L.toFinset
      have hCA : C ⊆ A := fun y hy => hmemL y (List.mem_toFinset.mp hy)
      have hsC : s ∈ C := by
        rw [List.mem_toFinset, ← hhead]
        exact List.getElem_mem (List.length_pos_of_ne_nil hL)
      set A' := A \ C
      have hA'sub : A' ⊆ A := Finset.sdiff_subset
      have hcard' : A'.card < m := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.sdiff_ssubset hCA ⟨s, hsC⟩)
      have hIH := ih A'.card hcard'
        (fun p hp => hA_prime p (hA'sub hp))
        (fun q hq p₁ hp₁ p₂ hp₂ => hA_uniq q (hA'sub hq) p₁ (hA'sub hp₁) p₂ (hA'sub hp₂))
        (fun u hu => hcap1 u (hA'sub hu))
        (fun L' hL' hmem' hstep' => hcap_chain L' hL' (fun y hy => hA'sub (hmem' y hy)) hstep')
        rfl
      have hchain : ∏ p ∈ C, ((p : ℚ) + 1) / p ≤ cap s := by
        have := hcap_chain L hL hmemL hstepL
        rwa [hhead] at this
      have hstarts_sub : A'.filter (fun u => ∀ r ∈ A', ¬ r ∣ u + 1) ⊆
          (A.filter (fun u => ∀ r ∈ A, ¬ r ∣ u + 1)).erase s := by
        intro u hu
        have ⟨huA', huNo⟩ := Finset.mem_filter.mp hu
        have ⟨huA, huNC⟩ := Finset.mem_sdiff.mp huA'
        refine Finset.mem_erase.mpr ⟨fun h => huNC (h ▸ hsC), Finset.mem_filter.mpr ⟨huA, ?_⟩⟩
        intro r hrA hdru
        by_cases hrC : r ∈ C
        · have hrL : r ∈ L := List.mem_toFinset.mp hrC
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrL
          by_cases hi1 : i + 1 < L.length
          · have hd1 : L[i] ∣ L[i + 1] + 1 := (hstepL i hi1).1
            have hLi1A : L[i + 1] ∈ A := hmemL _ (List.getElem_mem hi1)
            have heq := hA_uniq L[i] hrA u huA L[i + 1] hLi1A hdru hd1
            exact huNC (List.mem_toFinset.mpr (heq ▸ List.getElem_mem hi1))
          · have hilast : i = L.length - 1 := by omega
            have hgl : L[i] = L.getLast hL := by
              rw [List.getLast_eq_getElem]
              congr 1
            exact hlastL u huA (hgl ▸ hdru)
        · exact huNo r (Finset.mem_sdiff.mpr ⟨hrA, hrC⟩) hdru
      have hst_ge1 : ∀ t ∈ (A.filter (fun u => ∀ r ∈ A, ¬ r ∣ u + 1)).erase s, 1 ≤ cap t := by
        intro t ht
        exact hcap1 t (Finset.mem_filter.mp (Finset.mem_of_mem_erase ht)).1
      have hprod_st := prod_le_prod_of_subset_ge_one hstarts_sub hst_ge1
      have hprod_split : ∏ p ∈ A, ((p : ℚ) + 1) / p =
          (∏ p ∈ C, ((p : ℚ) + 1) / p) * (∏ p ∈ A', ((p : ℚ) + 1) / p) := by
        rw [mul_comm, Finset.prod_sdiff hCA]
      rw [hprod_split]
      have hnnA' : 0 ≤ ∏ p ∈ A', ((p : ℚ) + 1) / p :=
        Finset.prod_nonneg (fun p _ => by positivity)
      have hnnS : 0 ≤ cap s := le_trans zero_le_one (hcap1 s hsA)
      calc (∏ p ∈ C, ((p : ℚ) + 1) / p) * (∏ p ∈ A', ((p : ℚ) + 1) / p)
          ≤ cap s * (∏ u ∈ A'.filter (fun u => ∀ r ∈ A', ¬ r ∣ u + 1), cap u) :=
            mul_le_mul hchain hIH hnnA' hnnS
        _ ≤ cap s * (∏ u ∈ (A.filter (fun u => ∀ r ∈ A, ¬ r ∣ u + 1)).erase s, cap u) :=
            mul_le_mul_of_nonneg_left hprod_st hnnS
        _ = ∏ u ∈ A.filter (fun u => ∀ r ∈ A, ¬ r ∣ u + 1), cap u :=
            Finset.mul_prod_erase _ cap hsStart

/- ### 4. Factor-4 fiber bounds, `S`-weight bounds, and finite smooth Euler sum -/

private lemma odd_exp_of_mod_three {e m x : ℕ} (hx : x % 3 = 1) (hm : m % 3 = 1)
    (heq : x + 1 = 2 ^ e * m) : Odd e := by
  by_contra hnot
  rw [Nat.not_odd_iff_even] at hnot
  obtain ⟨t, rfl⟩ := hnot
  have h2t : 2 ^ (t + t) % 3 = 1 := by
    have : 2 ^ (t + t) = 4 ^ t := by rw [← two_mul, pow_mul]; norm_num
    rw [this, Nat.pow_mod]; simp
  have hl : (x + 1) % 3 = 2 := by omega
  have hr : (2 ^ (t + t) * m) % 3 = 1 := by rw [Nat.mul_mod, h2t, hm]
  omega

private lemma even_exp_of_mod_three {e m x : ℕ} (hx : x % 3 = 1) (hm : m % 3 = 2)
    (heq : x + 1 = 2 ^ e * m) : Even e := by
  by_contra hnot
  rw [Nat.not_even_iff_odd] at hnot
  obtain ⟨t, rfl⟩ := hnot
  have h2t : 2 ^ (2 * t + 1) % 3 = 2 := by
    have : 2 ^ (2 * t + 1) = 4 ^ t * 2 := by rw [pow_succ, pow_mul]; norm_num
    rw [this, Nat.mul_mod, Nat.pow_mod]; simp
  have hl : (x + 1) % 3 = 2 := by omega
  have hr : (2 ^ (2 * t + 1) * m) % 3 = 1 := by rw [Nat.mul_mod, h2t, hm]
  omega

private lemma factor4_fiber_bound {F : Finset ℕ} {z0 : ℕ} (hz0 : 2 ≤ z0)
    (hF : ∀ s ∈ F, ∃ j : ℕ, s + 1 = 2 * 4 ^ j * z0) :
    ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (3 * (z0 : ℚ)) / (3 * (z0 : ℚ) - 4) := by
  classical
  let idx : ℕ → ℕ := fun s => if h : ∃ j : ℕ, s + 1 = 2 * 4 ^ j * z0 then Classical.choose h else 0
  have hidx_spec : ∀ s ∈ F, s + 1 = 2 * 4 ^ (idx s) * z0 := fun s hs => by
    have hex := hF s hs
    simpa [idx, hex] using Classical.choose_spec hex
  let N := F.sup idx + 1
  let v : ℕ → ℚ := fun j => ((4 : ℚ) ^ j * (z0 : ℚ)) / ((4 : ℚ) ^ j * (z0 : ℚ) - 1)
  have hle_range : ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ ∏ j ∈ Finset.range N, v j := by
    refine prod_le_prod_range_of_inj (g := idx) (u := fun s => ((s : ℚ) + 1) / ((s : ℚ) - 1))
      (v := v) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      have hsup : idx s ≤ F.sup idx := Finset.le_sup (f := idx) hs
      omega
    · intro s₁ hs₁ s₂ hs₂ heq
      have h1 := hidx_spec s₁ hs₁
      have h2 := hidx_spec s₂ hs₂
      rw [heq] at h1
      omega
    · intro s hs
      have hnat := hidx_spec s hs
      have hq : (s : ℚ) + 1 = 2 * ((4 : ℚ) ^ (idx s) * (z0 : ℚ)) := by
        have : ((s + 1 : ℕ) : ℚ) = ((2 * 4 ^ (idx s) * z0 : ℕ) : ℚ) := by exact_mod_cast hnat
        push_cast at this
        linarith
      have hsub : (s : ℚ) - 1 = 2 * ((4 : ℚ) ^ (idx s) * (z0 : ℚ) - 1) := by linarith
      dsimp only [v]
      rw [hq, hsub]
      apply le_of_eq
      have h4j : (1 : ℚ) ≤ (4 : ℚ) ^ (idx s) := one_le_pow₀ (by norm_num)
      have hz0q : (2 : ℚ) ≤ (z0 : ℚ) := by exact_mod_cast hz0
      have hpos : (0 : ℚ) < (4 : ℚ) ^ (idx s) * (z0 : ℚ) - 1 := by nlinarith
      rw [div_eq_div_iff (by linarith) hpos.ne']
      ring
    · intro s hs
      have hnat := hidx_spec s hs
      have h4j : 1 ≤ 4 ^ (idx s) := Nat.one_le_pow _ _ (by norm_num)
      have hs3 : 3 ≤ s := by nlinarith
      have : (3 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs3
      have : (0 : ℚ) < (s : ℚ) - 1 := by linarith
      positivity
    · intro j _
      dsimp only [v]
      have h4j : (1 : ℚ) ≤ (4 : ℚ) ^ j := one_le_pow₀ (by norm_num)
      have hz0q : (2 : ℚ) ≤ (z0 : ℚ) := by exact_mod_cast hz0
      rw [one_le_div (by nlinarith)]
      linarith
  refine hle_range.trans ?_
  exact prod_four_le N (by exact_mod_cast hz0)

private lemma qr_fiber_bound {F : Finset ℕ} {M : ℕ} (hM : 8 ≤ M)
    (hF : ∀ s ∈ F, s + 1 = 2 ^ ((s + 1).factorization 2) * M ∧ 1 ≤ (s + 1).factorization 2) :
    ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (M : ℚ) / ((M : ℚ) - 2) := by
  let N := F.sup (fun s : ℕ => (s + 1).factorization 2) + 1
  let v : ℕ → ℚ := fun i => (((2 ^ i * M - 2 : ℕ) : ℚ) + 2) / (((2 ^ i * M - 2 : ℕ) : ℚ) + 1)
  have hge8 : ∀ i : ℕ, 8 ≤ 2 ^ i * M := fun i => by
    have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    nlinarith
  have hle_range : ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ ∏ i ∈ Finset.range N, v i := by
    refine prod_le_prod_range_of_inj
      (g := fun s : ℕ => (s + 1).factorization 2 - 1)
      (u := fun s : ℕ => ((s : ℚ) + 1) / ((s : ℚ) - 1))
      (v := v) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      have hsup : (s + 1).factorization 2 ≤ F.sup (fun x : ℕ => (x + 1).factorization 2) :=
        Finset.le_sup (f := fun x : ℕ => (x + 1).factorization 2) hs
      omega
    · intro s₁ hs₁ s₂ hs₂ heq
      dsimp only at heq
      have h1 := hF s₁ hs₁
      have h2 := hF s₂ hs₂
      have hf : (s₁ + 1).factorization 2 = (s₂ + 1).factorization 2 := by omega
      have : s₁ + 1 = s₂ + 1 := by rw [h1.1, h2.1, hf]
      omega
    · intro s hs
      obtain ⟨hpow, hge1⟩ := hF s hs
      set i := (s + 1).factorization 2 - 1
      have hs_eq : (s : ℚ) + 1 = 2 * ((2 ^ i * M : ℕ) : ℚ) := by
        have hnat : s + 1 = 2 * (2 ^ i * M) := by
          rw [hpow, ← mul_assoc, ← pow_succ']
          congr 2; omega
        exact_mod_cast hnat
      have hs_sub : (s : ℚ) - 1 = 2 * (((2 ^ i * M : ℕ) : ℚ) - 1) := by linarith
      dsimp only [v]
      rw [Nat.cast_sub (by have := hge8 i; omega : 2 ≤ 2 ^ i * M), Nat.cast_ofNat]
      rw [hs_eq, hs_sub]
      apply le_of_eq
      have h8q : (8 : ℚ) ≤ ((2 ^ i * M : ℕ) : ℚ) := by exact_mod_cast hge8 i
      rw [div_eq_div_iff (by linarith) (by linarith)]
      ring
    · intro s hs
      obtain ⟨hpow, _⟩ := hF s hs
      have h8s : 8 ≤ s + 1 := by
        rw [hpow]
        have : 1 ≤ 2 ^ (s + 1).factorization 2 := Nat.one_le_two_pow
        nlinarith
      have hs7 : (7 : ℚ) ≤ (s : ℚ) := by exact_mod_cast (show 7 ≤ s by omega)
      have : (0 : ℚ) < (s : ℚ) - 1 := by linarith
      positivity
    · intro i _
      dsimp only [v]
      have : (0 : ℚ) ≤ ((2 ^ i * M - 2 : ℕ) : ℚ) := by positivity
      rw [one_le_div (by linarith)]
      linarith
  refine hle_range.trans ?_
  have hy0 : (0 : ℚ) < (M : ℚ) - 2 := by
    have : (8 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM
    linarith
  have hres := prod_ratio_le_of_doubling (n := N)
    (f := fun i => ((2 ^ i * M - 2 : ℕ) : ℚ))
    (y0 := (M : ℚ) - 2) hy0 (fun i _ => by
      have hnat : 2 ^ i * (M - 2) ≤ 2 ^ i * M - 2 := by
        have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
        have hmul : 2 ^ i * (M - 2) + 2 ^ i * 2 = 2 ^ i * M := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : 2 ≤ M)]
        omega
      have hq : ((2 ^ i * (M - 2) : ℕ) : ℚ) ≤ ((2 ^ i * M - 2 : ℕ) : ℚ) := by
        exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_sub (by omega : 2 ≤ M), Nat.cast_ofNat] at hq
      exact hq)
  refine hres.trans_eq ?_
  ring

private lemma geom_sum_inv_le (w N : ℕ) (hw : 2 ≤ w) :
    ∑ k ∈ Finset.range N, (1 : ℚ) / ((w : ℚ) ^ k) ≤ (w : ℚ) / ((w : ℚ) - 1) := by
  have hwq : (2 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw
  have hne : (1 / (w : ℚ)) ≠ 1 := by
    intro h
    have : (1 : ℚ) = (w : ℚ) := by
      have := (div_eq_iff (by linarith : (w : ℚ) ≠ 0)).mp h
      linarith
    linarith
  have hcongr : ∑ k ∈ Finset.range N, (1 : ℚ) / ((w : ℚ) ^ k) =
      ∑ k ∈ Finset.range N, (1 / (w : ℚ)) ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_div_pow]
  rw [hcongr, geom_sum_eq hne]
  have hnn : (0 : ℚ) ≤ (1 / (w : ℚ)) ^ N := by positivity
  have hden : 1 / (w : ℚ) - 1 = -(((w : ℚ) - 1) / (w : ℚ)) := by
    field_simp [show (w : ℚ) ≠ 0 by linarith]
    ring
  have hnum : (1 / (w : ℚ)) ^ N - 1 ≥ -1 := by linarith
  have hpos : (0 : ℚ) < ((w : ℚ) - 1) / (w : ℚ) := by
    apply div_pos <;> linarith
  rw [hden, div_neg]
  have hle : (1 - (1 / (w : ℚ)) ^ N) / (((w : ℚ) - 1) / (w : ℚ)) ≤
      1 / (((w : ℚ) - 1) / (w : ℚ)) :=
    div_le_div_of_nonneg_right (by linarith) hpos.le
  have hneg : -(((1 / (w : ℚ)) ^ N - 1) / (((w : ℚ) - 1) / (w : ℚ))) =
      (1 - (1 / (w : ℚ)) ^ N) / (((w : ℚ) - 1) / (w : ℚ)) := by ring
  rw [hneg]
  refine hle.trans_eq ?_
  rw [one_div_div]

private lemma smooth_sum_le (T : Finset ℕ) (hT : ∀ w ∈ T, w.Prime) (N : ℕ) :
    ∀ K : Finset ℕ,
      (∀ M ∈ K, 0 < M ∧ (∀ r, r.Prime → r ∣ M → r ∈ T) ∧ ∀ w ∈ T, M.factorization w < N) →
      ∑ M ∈ K, (1 : ℚ) / (M : ℚ) ≤ ∏ w ∈ T, ((w : ℚ) / ((w : ℚ) - 1)) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro K hK
    have hKsub : K ⊆ ({1} : Finset ℕ) := by
      intro M hM
      rw [Finset.mem_singleton]
      by_contra hne
      obtain ⟨r, hrp, hrdvd⟩ := Nat.exists_prime_and_dvd hne
      have := (hK M hM).2.1 r hrp hrdvd
      simp at this
    calc ∑ M ∈ K, (1 : ℚ) / (M : ℚ)
        ≤ ∑ M ∈ ({1} : Finset ℕ), (1 : ℚ) / (M : ℚ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hKsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
      _ = ∏ w ∈ (∅ : Finset ℕ), ((w : ℚ) / ((w : ℚ) - 1)) := by simp
  | insert w T hw ih =>
    intro K hK
    have hwp : w.Prime := hT w (Finset.mem_insert_self w T)
    have hT' : ∀ u ∈ T, u.Prime := fun u hu => hT u (Finset.mem_insert_of_mem hu)
    have hmaps : ∀ M ∈ K, M.factorization w ∈ Finset.range N := fun M hM =>
      Finset.mem_range.mpr ((hK M hM).2.2 w (Finset.mem_insert_self w T))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.prod_insert hw]
    have hstep : ∀ k ∈ Finset.range N,
        ∑ M ∈ K.filter (fun M => M.factorization w = k), (1 : ℚ) / (M : ℚ) ≤
          ((1 : ℚ) / ((w : ℚ) ^ k)) * ∏ u ∈ T, ((u : ℚ) / ((u : ℚ) - 1)) := by
      intro k _
      set Fk := K.filter (fun M => M.factorization w = k)
      set Kk := Fk.image (fun M => M / w ^ k)
      have hinj : Set.InjOn (fun M => M / w ^ k) Fk := by
        intro M₁ hM₁ M₂ hM₂ heq
        dsimp only at heq
        have ⟨_, h1f⟩ := Finset.mem_filter.mp hM₁
        have ⟨_, h2f⟩ := Finset.mem_filter.mp hM₂
        have hd1 : w ^ k ∣ M₁ := h1f ▸ Nat.ordProj_dvd M₁ w
        have hd2 : w ^ k ∣ M₂ := h2f ▸ Nat.ordProj_dvd M₂ w
        calc M₁ = w ^ k * (M₁ / w ^ k) := (Nat.mul_div_cancel' hd1).symm
          _ = w ^ k * (M₂ / w ^ k) := by rw [heq]
          _ = M₂ := Nat.mul_div_cancel' hd2
      have hsum_eq : ∑ M ∈ Fk, (1 : ℚ) / (M : ℚ) =
          ((1 : ℚ) / ((w : ℚ) ^ k)) * ∑ M' ∈ Kk, (1 : ℚ) / (M' : ℚ) := by
        rw [Finset.mul_sum, Finset.sum_image (by simpa [Set.InjOn] using hinj)]
        refine Finset.sum_congr rfl fun M hM => ?_
        have ⟨_, hMf⟩ := Finset.mem_filter.mp hM
        have hd : w ^ k ∣ M := hMf ▸ Nat.ordProj_dvd M w
        have hnat : w ^ k * (M / w ^ k) = M := Nat.mul_div_cancel' hd
        have hq : ((w : ℚ) ^ k) * ((M / w ^ k : ℕ) : ℚ) = (M : ℚ) := by exact_mod_cast hnat
        rw [← hq]
        ring
      rw [hsum_eq]
      refine mul_le_mul_of_nonneg_left (ih hT' Kk ?_) (by positivity)
      intro M' hM'
      rcases Finset.mem_image.mp hM' with ⟨M, hMF, rfl⟩
      have ⟨hMK, hMf⟩ := Finset.mem_filter.mp hMF
      have hMI := hK M hMK
      have hd : w ^ k ∣ M := hMf ▸ Nat.ordProj_dvd M w
      have hM'dvd : M / w ^ k ∣ M := Nat.div_dvd_of_dvd hd
      have hM'pos : 0 < M / w ^ k := by
        have hnat : w ^ k * (M / w ^ k) = M := Nat.mul_div_cancel' hd
        by_contra h0
        have : M / w ^ k = 0 := Nat.eq_zero_of_not_pos h0
        rw [this, mul_zero] at hnat
        linarith only [hnat, hMI.1]
      refine ⟨hM'pos, ?_, ?_⟩
      · intro r hrp hrdvd
        have hrM : r ∣ M := hrdvd.trans hM'dvd
        have hrIn := hMI.2.1 r hrp hrM
        rcases Finset.mem_insert.mp hrIn with hrw | hrT
        · exfalso
          have hord : M / w ^ k = ordCompl[w] M := by rw [← hMf]
          rw [hrw, hord] at hrdvd
          exact Nat.not_dvd_ordCompl hwp (by omega) hrdvd
        · exact hrT
      · intro u hu
        have hle := (Nat.factorization_le_iff_dvd (by omega) (by omega)).mpr hM'dvd u
        exact lt_of_le_of_lt hle (hMI.2.2 u (Finset.mem_insert_of_mem hu))
    calc ∑ k ∈ Finset.range N, ∑ M ∈ K.filter (fun M => M.factorization w = k), (1 : ℚ) / (M : ℚ)
        ≤ ∑ k ∈ Finset.range N, ((1 : ℚ) / ((w : ℚ) ^ k)) * ∏ u ∈ T, ((u : ℚ) / ((u : ℚ) - 1)) :=
          Finset.sum_le_sum hstep
      _ = (∑ k ∈ Finset.range N, (1 : ℚ) / ((w : ℚ) ^ k)) * ∏ u ∈ T, ((u : ℚ) / ((u : ℚ) - 1)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ ((w : ℚ) / ((w : ℚ) - 1)) * ∏ u ∈ T, ((u : ℚ) / ((u : ℚ) - 1)) := by
          refine mul_le_mul_of_nonneg_right (geom_sum_inv_le w N hwp.two_le) ?_
          refine Finset.prod_nonneg fun u hu => ?_
          have hu2 : (2 : ℚ) ≤ (u : ℚ) := by exact_mod_cast (hT' u hu).two_le
          have : (0 : ℚ) < (u : ℚ) - 1 := by linarith
          positivity


/- ### 6. Arithmetic helpers and refined child/start lower bounds -/

private lemma odd_pow_mul_ge {s q : ℕ} (hs_mod3 : s % 3 = 1) (hq_mod3 : q % 3 = 1)
    (hpure : ordCompl[2] (s + 1) = q) :
    ∃ t : ℕ, s + 1 = 2 ^ (2 * t + 1) * q := by
  have hpow : s + 1 = 2 ^ (s + 1).factorization 2 * q := by
    have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
    rw [hpure] at this; exact this.symm
  obtain ⟨t, ht⟩ := odd_exp_of_mod_three hs_mod3 hq_mod3 hpow
  exact ⟨t, by rw [← ht]; exact hpow⟩

private lemma two_mul_three_primes_le {s q r : ℕ} (hs_p : s.Prime) (hs3 : 3 ≤ s)
    (hq_p : q.Prime) (hq3 : 3 ≤ q) (hr_p : r.Prime) (hr2 : r ≠ 2) (hqr : r ≠ q)
    (hq_dvd : q ∣ s + 1) (hr_dvd : r ∣ s + 1) : 2 * q * r ≤ s + 1 := by
  have h2s : 2 ∣ s + 1 := by
    obtain ⟨k, hk⟩ := hs_p.odd_of_ne_two (by omega)
    exact ⟨k + 1, by omega⟩
  have hcop2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq_p).mpr (by omega)
  have hcop2r : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr_p).mpr hr2.symm
  have hcopqr : Nat.Coprime q r := (Nat.coprime_primes hq_p hr_p).mpr hqr.symm
  have h2q : 2 * q ∣ s + 1 := hcop2q.mul_dvd_of_dvd_of_dvd h2s hq_dvd
  exact Nat.le_of_dvd (by omega) ((hcop2r.mul_left hcopqr).mul_dvd_of_dvd_of_dvd h2q hr_dvd)

private lemma exists_other_odd_prime {s q : ℕ} (hq_p : q.Prime) (hq3 : 3 ≤ q)
    (hq_dvd : q ∣ s + 1) (hq_sqf : ¬ q ^ 2 ∣ s + 1) (hne : ordCompl[2] (s + 1) ≠ q) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ q ∧ r ∣ s + 1 := by
  set oc := ordCompl[2] (s + 1)
  have hoc_eq : 2 ^ (s + 1).factorization 2 * oc = s + 1 :=
    Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
  have hqoc : q ∣ oc :=
    ((Nat.coprime_primes hq_p Nat.prime_two).mpr (by omega)).pow_right _ |>.dvd_of_dvd_mul_left
      (hoc_eq.symm ▸ hq_dvd)
  obtain ⟨m, hm⟩ := hqoc
  have hm1 : m ≠ 1 := by
    intro h1; rw [h1, mul_one] at hm; exact hne hm
  obtain ⟨r, hrp, hrm⟩ := Nat.exists_prime_and_dvd hm1
  have hroc : r ∣ oc := hrm.trans (hm ▸ dvd_mul_left m q)
  have hr2 : r ≠ 2 := by
    intro h2; subst h2
    exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : s + 1 ≠ 0) hroc
  have hrdvd : r ∣ s + 1 := hroc.trans (Nat.ordCompl_dvd (s + 1) 2)
  have hrneq : r ≠ q := by
    intro hrq
    have hq2 : q ^ 2 ∣ oc := by rw [hm, pow_two]; exact mul_dvd_mul_left q (hrq ▸ hrm)
    exact hq_sqf (hq2.trans (Nat.ordCompl_dvd (s + 1) 2))
  exact ⟨r, hrp, hr2, hrneq, hrdvd⟩

private lemma two_prime_odd_pow_or_third {s q r : ℕ} (hs_p : s.Prime) (hs3 : 3 ≤ s)
    (hs_mod3 : s % 3 = 1) (hq_p : q.Prime) (_hq3 : 3 ≤ q) (hq_mod3 : q % 3 = 1)
    (hr_p : r.Prime) (_hr3 : 3 ≤ r) (hr_mod3 : r % 3 = 1) (hqr : r ≠ q)
    (hq_dvd : q ∣ s + 1) (hr_dvd : r ∣ s + 1)
    (hq_sqf : ¬ q ^ 2 ∣ s + 1) (hr_sqf : ¬ r ^ 2 ∣ s + 1) :
    (∃ t : ℕ, s + 1 = 2 ^ (2 * t + 1) * (q * r)) ∨
    (∃ w : ℕ, w.Prime ∧ w ≠ 2 ∧ w ≠ q ∧ w ≠ r ∧ w ∣ s + 1 ∧ 2 * q * r * w ≤ s + 1) := by
  set oc := ordCompl[2] (s + 1)
  have hoc_eq : 2 ^ (s + 1).factorization 2 * oc = s + 1 :=
    Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
  have hqoc : q ∣ oc :=
    ((Nat.coprime_primes hq_p Nat.prime_two).mpr (by omega)).pow_right _ |>.dvd_of_dvd_mul_left
      (hoc_eq.symm ▸ hq_dvd)
  have hroc : r ∣ oc :=
    ((Nat.coprime_primes hr_p Nat.prime_two).mpr (by omega)).pow_right _ |>.dvd_of_dvd_mul_left
      (hoc_eq.symm ▸ hr_dvd)
  have hqroc : q * r ∣ oc :=
    ((Nat.coprime_primes hq_p hr_p).mpr hqr.symm).mul_dvd_of_dvd_of_dvd hqoc hroc
  obtain ⟨m, hm⟩ := hqroc
  by_cases hm1 : m = 1
  · left
    have hpow : s + 1 = 2 ^ (s + 1).factorization 2 * (q * r) := by
      conv_lhs => rw [← hoc_eq]
      rw [hm, hm1, mul_one]
    have hqrm3 : (q * r) % 3 = 1 := by rw [Nat.mul_mod, hq_mod3, hr_mod3]
    obtain ⟨t, ht⟩ := odd_exp_of_mod_three hs_mod3 hqrm3 hpow
    exact ⟨t, by rw [← ht]; exact hpow⟩
  · right
    obtain ⟨w, hwp, hwm⟩ := Nat.exists_prime_and_dvd hm1
    have hwoc : w ∣ oc := hwm.trans (hm ▸ dvd_mul_left m (q * r))
    have hw2 : w ≠ 2 := by
      intro h2; subst h2
      exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : s + 1 ≠ 0) hwoc
    have hwdvd : w ∣ s + 1 := hwoc.trans (Nat.ordCompl_dvd (s + 1) 2)
    have hwq : w ≠ q := by
      intro hwq'
      have hq2 : q ^ 2 ∣ oc := by
        rw [hm, pow_two]
        calc q * q ∣ q * m := mul_dvd_mul_left q (hwq' ▸ hwm)
          _ ∣ (q * m) * r := dvd_mul_right _ _
          _ = q * r * m := by ring
      exact hq_sqf (hq2.trans (Nat.ordCompl_dvd (s + 1) 2))
    have hwr : w ≠ r := by
      intro hwr'
      have hr2' : r ^ 2 ∣ oc := by
        rw [hm, pow_two]
        calc r * r ∣ r * m := mul_dvd_mul_left r (hwr' ▸ hwm)
          _ ∣ (r * m) * q := dvd_mul_right _ _
          _ = q * r * m := by ring
      exact hr_sqf (hr2'.trans (Nat.ordCompl_dvd (s + 1) 2))
    have h2s : 2 ∣ s + 1 := by
      obtain ⟨k, hk⟩ := hs_p.odd_of_ne_two (by omega)
      exact ⟨k + 1, by omega⟩
    have hcop2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq_p).mpr (by omega)
    have hcop2r : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr_p).mpr (by omega)
    have hcop2w : Nat.Coprime 2 w := (Nat.coprime_primes Nat.prime_two hwp).mpr hw2.symm
    have hcopqr : Nat.Coprime q r := (Nat.coprime_primes hq_p hr_p).mpr hqr.symm
    have hcopqw : Nat.Coprime q w := (Nat.coprime_primes hq_p hwp).mpr hwq.symm
    have hcoprw : Nat.Coprime r w := (Nat.coprime_primes hr_p hwp).mpr hwr.symm
    have h2q : 2 * q ∣ s + 1 := hcop2q.mul_dvd_of_dvd_of_dvd h2s hq_dvd
    have h2qr : 2 * q * r ∣ s + 1 := (hcop2r.mul_left hcopqr).mul_dvd_of_dvd_of_dvd h2q hr_dvd
    have h2qrw : 2 * q * r * w ∣ s + 1 :=
      ((hcop2w.mul_left hcopqw).mul_left hcoprw).mul_dvd_of_dvd_of_dvd h2qr hwdvd
    exact ⟨w, hwp, hw2, hwq, hwr, hwdvd, Nat.le_of_dvd (by omega) h2qrw⟩


/- ### 7. Unitary-perfect balance and supplier lemmas -/

private lemma up_balance_nat {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hpos.ne'] at hsum
  exact ⟨hpos, hsum⟩

private lemma up_prod_rat {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p = 2 := by
  obtain ⟨hpos, hbal⟩ := up_balance_nat hn
  have hn_prod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have h := Nat.prod_factorization_pow_eq_self hpos.ne'
    rwa [Finsupp.prod, Nat.support_factorization] at h
  have hden_ne : (∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
  rw [Finset.prod_div_distrib]
  have hnum_eq : ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) = (2 * n : ℚ) := by
    have hq : ((∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) : ℕ) : ℚ) = ((2 * n : ℕ) : ℚ) := by
      exact_mod_cast hbal
    simpa [Nat.cast_prod, Nat.cast_add, Nat.cast_pow, Nat.cast_mul] using hq
  have hden_eq : ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p = (n : ℚ) := by
    have hq : ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℚ) = (n : ℚ) := by
      exact_mod_cast hn_prod
    simpa [Nat.cast_prod, Nat.cast_pow] using hq
  rw [hnum_eq, hden_eq]
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  field_simp [hn0]

private lemma simple_unique_supplier {n q p₁ p₂ : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq1 : n.factorization q = 1)
    (hp₁ : p₁ ∈ n.primeFactors) (hp₂ : p₂ ∈ n.primeFactors)
    (hd₁ : q ∣ 1 + p₁ ^ n.factorization p₁) (hd₂ : q ∣ 1 + p₂ ^ n.factorization p₂) :
    p₁ = p₂ := by
  by_contra hne
  obtain ⟨hpos, hbal⟩ := up_balance_nat hn
  have hsub : ({p₁, p₂} : Finset ℕ) ⊆ n.primeFactors :=
    Finset.insert_subset hp₁ (Finset.singleton_subset_iff.mpr hp₂)
  have hprod_dvd : (1 + p₁ ^ n.factorization p₁) * (1 + p₂ ^ n.factorization p₂) ∣ 2 * n := by
    rw [← hbal]
    have h := Finset.prod_dvd_prod_of_subset ({p₁, p₂} : Finset ℕ) n.primeFactors
      (fun p => 1 + p ^ n.factorization p) hsub
    rwa [Finset.prod_pair hne] at h
  have hq2_dvd : q ^ 2 ∣ 2 * n :=
    (pow_two q ▸ mul_dvd_mul hd₁ hd₂).trans hprod_dvd
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hq.ne_zero) (by omega)).mpr hq2_dvd q
  rw [hq.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization, Finsupp.single_eq_of_ne hq2, zero_add, hq1] at hle
  omega

private lemma simple_sqf_supplier {n q p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq1 : n.factorization q = 1)
    (hp : p ∈ n.primeFactors) : ¬ q ^ 2 ∣ 1 + p ^ n.factorization p := by
  intro hd
  obtain ⟨hpos, hbal⟩ := up_balance_nat hn
  have hq2_dvd : q ^ 2 ∣ 2 * n := by
    rw [← hbal]
    exact hd.trans (Finset.dvd_prod_of_mem (fun x => 1 + x ^ n.factorization x) hp)
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hq.ne_zero) (by omega)).mpr hq2_dvd q
  rw [hq.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization, Finsupp.single_eq_of_ne hq2, zero_add, hq1] at hle
  omega

private lemma dvd_n_of_dvd_shift {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 1 + p ^ n.factorization p) : q ∈ n.primeFactors := by
  obtain ⟨hpos, hbal⟩ := up_balance_nat hn
  have hq2n : q ∣ 2 * n := by
    rw [← hbal]
    exact hd.trans (Finset.dvd_prod_of_mem (fun x => 1 + x ^ n.factorization x) hp)
  have hcop : Nat.Coprime q 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  exact Nat.mem_primeFactors.mpr ⟨hq, hcop.dvd_of_dvd_mul_left hq2n, hpos.ne'⟩




/- ### 8A. Fermat-witness cutoff `114689 ≤ z` for all `t ≥ 8` with `z % 3 = 2` -/

private def sqMod (m a : ℕ) : ℕ → ℕ
  | 0 => a % m
  | n + 1 => let x := sqMod m a n; (x * x) % m

private lemma sqMod_spec (m a n : ℕ) :
    ((sqMod m a n : ℕ) : ZMod m) = (a : ZMod m) ^ (2 ^ n) := by
  induction n with
  | zero => simp [sqMod]
  | succ n ih =>
    simp only [sqMod, ZMod.natCast_mod, Nat.cast_mul, ih]
    rw [pow_succ, pow_mul, sq]

private lemma sqMod_lt (m a n : ℕ) (hm : 0 < m) : sqMod m a n < m := by
  cases n with
  | zero => exact Nat.mod_lt _ hm
  | succ n => exact Nat.mod_lt _ hm

private lemma not_dvd_fermat_of_sqMod_ne_one {z e r t : ℕ}
    (hzp : z.Prime) (he : z - 1 = 2 ^ e * r) (hr : Odd r)
    (hsq : sqMod z 2 e ≠ 1) : ¬ z ∣ Nat.fermatNumber t := by
  intro hdvd
  have hferm : z ∣ 2 ^ 2 ^ t + 1 := hdvd
  have h0 : ((2 ^ 2 ^ t + 1 : ℕ) : ZMod z) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hferm
  push_cast at h0
  have hneg : (2 : ZMod z) ^ (2 ^ t) = -1 := eq_neg_of_add_eq_zero_left h0
  have hpow1 : (2 : ZMod z) ^ (2 ^ (t + 1)) = 1 := by
    rw [pow_succ, pow_mul, hneg]; norm_num
  have hord_dvd_pow : orderOf (2 : ZMod z) ∣ 2 ^ (t + 1) := orderOf_dvd_of_pow_eq_one hpow1
  obtain ⟨s, -, hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd_pow
  have h2ne0 : (2 : ZMod z) ≠ 0 := by
    intro h2z
    have hd2 : z ∣ 2 := (ZMod.natCast_eq_zero_iff 2 z).mp (by simpa using h2z)
    have hle : z ≤ 2 := Nat.le_of_dvd (by norm_num) hd2
    have h2 : z = 2 := le_antisymm hle hzp.two_le
    rw [h2] at hferm
    have hodd_f : (2 ^ 2 ^ t + 1) % 2 = 1 := by
      have hpos : 0 < 2 ^ t := by positivity
      have hd : 2 ∣ 2 ^ 2 ^ t := dvd_pow_self 2 hpos.ne'
      omega
    omega
  have : Fact z.Prime := ⟨hzp⟩
  have hflt : (2 : ZMod z) ^ (z - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne0
  have hord_dvd_zm1 : 2 ^ s ∣ 2 ^ e * r := by
    rw [← he, ← hs]
    exact orderOf_dvd_of_pow_eq_one hflt
  have hcop : Nat.Coprime (2 ^ s) r := by
    refine Nat.Coprime.pow_left s ?_
    exact Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.not_even_iff_odd.mpr hr ∘ even_iff_two_dvd.mpr)
  have h2s_dvd : 2 ^ s ∣ 2 ^ e := hcop.dvd_of_dvd_mul_right hord_dvd_zm1
  have hord_dvd_e : orderOf (2 : ZMod z) ∣ 2 ^ e := hs ▸ h2s_dvd
  have h2e_one : (2 : ZMod z) ^ (2 ^ e) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd_e
  have hsq_eq : ((sqMod z 2 e : ℕ) : ZMod z) = (2 : ZMod z) ^ (2 ^ e) := by
    simpa using sqMod_spec z 2 e
  rw [← hsq_eq] at h2e_one
  have hmod_eq : sqMod z 2 e % z = 1 % z :=
    (ZMod.natCast_eq_natCast_iff' (sqMod z 2 e) 1 z).mp (by simpa using h2e_one)
  rw [Nat.mod_eq_of_lt (sqMod_lt z 2 e hzp.pos), Nat.mod_eq_of_lt hzp.one_lt] at hmod_eq
  exact hsq hmod_eq

private lemma not_dvd_fermat_ge8_65537 {t : ℕ} (ht8 : 8 ≤ t) :
    ¬ 65537 ∣ Nat.fermatNumber t := by
  intro hdvd
  have hferm : 65537 ∣ 2 ^ 2 ^ t + 1 := hdvd
  have h0 : ((2 ^ 2 ^ t + 1 : ℕ) : ZMod 65537) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hferm
  push_cast at h0
  have hneg : (2 : ZMod 65537) ^ (2 ^ t) = -1 := eq_neg_of_add_eq_zero_left h0
  have h8 : (2 : ZMod 65537) ^ (2 ^ 8) = 1 := by
    have hsq_eq : ((sqMod 65537 2 8 : ℕ) : ZMod 65537) = (2 : ZMod 65537) ^ (2 ^ 8) := by
      simpa using sqMod_spec 65537 2 8
    rw [← hsq_eq]
    have hval : sqMod 65537 2 8 = 1 := by decide
    rw [hval]; simp
  have hd : 2 ^ 8 ∣ 2 ^ t := Nat.pow_dvd_pow 2 ht8
  obtain ⟨m, hm⟩ := hd
  have h1 : (2 : ZMod 65537) ^ (2 ^ t) = 1 := by
    rw [hm, pow_mul, h8, one_pow]
  rw [h1] at hneg
  exact (by decide : (1 : ZMod 65537) ≠ -1) hneg

private lemma nat_cases_37 (j : ℕ) :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 ∨ j = 30 ∨ j = 31 ∨ j = 32 ∨ j = 33 ∨ j = 34 ∨ j = 35 ∨ j = 36 ∨ 37 ≤ j := by omega

private lemma fermat_ge8_mod3_2_ge_114689 {t z k : ℕ}
    (ht8 : 8 ≤ t) (hzp : z.Prime) (hz3 : z % 3 = 2)
    (hzf : z ∣ Nat.fermatNumber t) (hzk : z = k * 2 ^ (t + 2) + 1) :
    114689 ≤ z := by
  have hd10 : 1024 ∣ 2 ^ (t + 2) := by
    have : 2 ^ 10 ∣ 2 ^ (t + 2) := Nat.pow_dvd_pow 2 (by omega)
    simpa using this
  obtain ⟨q, hq⟩ := hd10
  set m := k * q
  have hzm : z = 1024 * m + 1 := by
    rw [hzk, hq]; dsimp only [m]; ring
  have hm3 : m % 3 = 1 := by omega
  obtain ⟨j, hzj⟩ : ∃ j : ℕ, z = 3072 * j + 1025 := ⟨m / 3, by omega⟩
  rcases nat_cases_37 j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj37
  · exact (not_prime_of_mul (a := 5) (b := 205) (by norm_num) (by norm_num) (by linarith only [hzj]) hzp).elim
  · exact (not_prime_of_mul (a := 17) (b := 241) (by norm_num) (by norm_num) (by linarith only [hzj]) hzp).elim
  · exact (not_prime_of_mul (a := 67) (b := 107) (by norm_num) (by norm_num) (by linarith only [hzj]) hzp).elim
  · exact (not_prime_of_mul (a := 7) (b := 1463) (by norm_num) (by norm_num) (by linarith only [hzj]) hzp).elim
  · have hzeq : z = 13313 := by linarith only [hzj]
    subst hzeq
    exact (not_dvd_fermat_of_sqMod_ne_one (e := 10) (r := 13) hzp (by norm_num) ⟨6, by norm_num⟩ (by decide) hzf).elim
  · exact (not_prime_of_mul (a := 5) (b := 3277) (by norm_num) (by norm_num) (by linarith only [hzj]) hzp).elim
  · have hzeq : z = 19457 := by linarith only [hzj]
    subst hzeq
    exact (not_dvd_fermat_of_sqMod_ne_one (e := 10) (r := 19) hzp (by norm_num) ⟨9, by norm_num⟩ (by decide) hzf).elim
  · exact (not_prime_of_mul (a := 13) (b := 1733) (by norm_num) (by norm_num) (by linarith only [hzj]) hzp).elim
  · have hzeq : z = 25601 := by linarith only [hzj]
    subst hzeq
    exact (not_dvd_fermat_of_sqMod_ne_one (e := 10) (r := 25) hzp (by norm_num) ⟨12, by norm_num⟩ (by decide) hzf).elim
  · exact (not_prime_of_mul (a := 53) (b := 541) (by norm_num) (by norm_num) (by linarith only [hzj]) hzp).elim
  · exact (not_prime_of_mul (a := 5) (b := 6349) (by norm_num) (by norm_num) (by linarith only [hzj]) hzp).elim
  · exact (not_prime_of_mul (a := 37) (b := 941) (by norm_num) (by norm_num) (by linarith only [hzj]) hzp).elim
  · have hzeq : z = 37889 := by linarith only [hzj]
    subst hzeq
    exact (not_dvd_fermat_of_sqMod_ne_one (e := 10) (r := 37) hzp (by norm_num) ⟨18, by norm_num⟩ (by decide) hzf).elim
  · have hzeq : z = 40961 := by linarith only [hzj]
    subst hzeq
    exact (not_dvd_fermat_of_sqMod_ne_one (e := 13) (r := 5) hzp (by norm_num) ⟨2, by norm_num⟩ (by decide) hzf).elim
  · exact (not_prime_of_mul (a := 11) (b := 4003) (by norm_num) (by norm_num) (by linarith only [hzj]) hzp).elim
  · exact (not_prime_of_mul (a := 5) (b := 9421) (by norm_num) (by norm_num) (by linarith only [hzj]) hzp).elim
  · have hzeq : z = 50177 := by linarith only [hzj]
    subst hzeq
    exact (not_dvd_fermat_of_sqMod_ne_one (e := 10) (r := 49) hzp (by norm_num) ⟨24, by norm_num⟩ (by decide) hzf).elim
  · exact (not_prime_of_mul (a := 7) (b := 7607) (by norm_num) (by norm_num) (by linarith only [hzj]) hzp).elim
  · exact (not_prime_of_mul (a := 17) (b := 3313) (by norm_num) (by norm_num) (by linarith only [hzj]) hzp).elim
  · have hzeq : z = 59393 := by linarith only [hzj]
    subst hzeq
    exact (not_dvd_fermat_of_sqMod_ne_one (e := 11) (r := 29) hzp (by norm_num) ⟨14, by norm_num⟩ (by decide) hzf).elim
  · exact (not_prime_of_mul (a := 5) (b := 12493) (by norm_num) (by norm_num) (by linarith only [hzj]) hzp).elim
  · have hzeq : z = 65537 := by linarith only [hzj]
    subst hzeq
    exact (not_dvd_fermat_ge8_65537 ht8 hzf).elim
  · exact (not_prime_of_mul (a := 19) (b := 3611) (by norm_num) (by norm_num) (by linarith only [hzj]) hzp).elim
  · exact (not_prime_of_mul (a := 43) (b := 1667) (by norm_num) (by norm_num) (by linarith only [hzj]) hzp).elim
  · exact (not_prime_of_mul (a := 7) (b := 10679) (by norm_num) (by norm_num) (by linarith only [hzj]) hzp).elim
  · exact (not_prime_of_mul (a := 5) (b := 15565) (by norm_num) (by norm_num) (by linarith only [hzj]) hzp).elim
  · have hzeq : z = 80897 := by linarith only [hzj]
    subst hzeq
    exact (not_dvd_fermat_of_sqMod_ne_one (e := 10) (r := 79) hzp (by norm_num) ⟨39, by norm_num⟩ (by decide) hzf).elim
  · have hzeq : z = 83969 := by linarith only [hzj]
    subst hzeq
    exact (not_dvd_fermat_of_sqMod_ne_one (e := 11) (r := 41) hzp (by norm_num) ⟨20, by norm_num⟩ (by decide) hzf).elim
  · have hzeq : z = 87041 := by linarith only [hzj]
    subst hzeq
    exact (not_dvd_fermat_of_sqMod_ne_one (e := 10) (r := 85) hzp (by norm_num) ⟨42, by norm_num⟩ (by decide) hzf).elim
  · exact (not_prime_of_mul (a := 97) (b := 929) (by norm_num) (by norm_num) (by linarith only [hzj]) hzp).elim
  · exact (not_prime_of_mul (a := 5) (b := 18637) (by norm_num) (by norm_num) (by linarith only [hzj]) hzp).elim
  · exact (not_prime_of_mul (a := 7) (b := 13751) (by norm_num) (by norm_num) (by linarith only [hzj]) hzp).elim
  · exact (not_prime_of_mul (a := 71) (b := 1399) (by norm_num) (by norm_num) (by linarith only [hzj]) hzp).elim
  · exact (not_prime_of_mul (a := 13) (b := 7877) (by norm_num) (by norm_num) (by linarith only [hzj]) hzp).elim
  · exact (not_prime_of_mul (a := 29) (b := 3637) (by norm_num) (by norm_num) (by linarith only [hzj]) hzp).elim
  · exact (not_prime_of_mul (a := 5) (b := 21709) (by norm_num) (by norm_num) (by linarith only [hzj]) hzp).elim
  · exact (not_prime_of_mul (a := 11) (b := 10147) (by norm_num) (by norm_num) (by linarith only [hzj]) hzp).elim
  · linarith only [hzj, hj37]


/- ### 8B. Arbitrary-`|S|` own-power, element-floor, multi-`S`, and single-`S` bounds -/

private lemma s_own_power_bound_any {S : Finset ℕ} {v : ℕ → ℕ}
    (hSne : S.Nonempty)
    (hadm : ∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hv2 : ∀ z ∈ S, 2 ≤ v z) :
    ∏ z ∈ S, ((1 + (z : ℚ) ^ v z) / (z : ℚ) ^ v z) ≤ (10000005 / 10000000 : ℚ) := by
  have hcard1 : 1 ≤ S.card := Finset.card_pos.mpr hSne
  have hstep : ∀ z ∈ S,
      ((1 + (z : ℚ) ^ v z) / (z : ℚ) ^ v z) ^ 4000 ≤
        ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) := by
    intro z hz
    have hz2100 : (2100 : ℚ) ≤ (z : ℚ) := by exact_mod_cast (hadm z hz).1
    have hzk : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast (hadm z hz).2
    have hk1 : (1 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hcard1
    have h1 : (1 + (z : ℚ) ^ v z) / (z : ℚ) ^ v z ≤ 1 / (1 - 1 / (z : ℚ) ^ 2) := by
      have hzpos : (0 : ℚ) < (z : ℚ) ^ v z := by positivity
      have hpow : (z : ℚ) ^ 2 ≤ (z : ℚ) ^ v z := pow_le_pow_right₀ (by linarith) (hv2 z hz)
      have hinv : 1 / (z : ℚ) ^ v z ≤ 1 / (z : ℚ) ^ 2 :=
        one_div_le_one_div_of_le (by positivity) hpow
      have heq1 : (1 + (z : ℚ) ^ v z) / (z : ℚ) ^ v z = 1 + 1 / (z : ℚ) ^ v z := by
        rw [add_div, div_self hzpos.ne', add_comm]
      rw [heq1]
      have hpos3 : (0 : ℚ) < 1 - 1 / (z : ℚ) ^ 2 := by
        rw [sub_pos, div_lt_one (by positivity)]; nlinarith
      have h12 : 1 + 1 / (z : ℚ) ^ 2 ≤ 1 / (1 - 1 / (z : ℚ) ^ 2) := by
        rw [le_div_iff₀ hpos3]
        have : (1 + 1 / (z : ℚ) ^ 2) * (1 - 1 / (z : ℚ) ^ 2) = 1 - (1 / (z : ℚ) ^ 2) ^ 2 := by ring
        rw [this]
        have : (0 : ℚ) ≤ (1 / (z : ℚ) ^ 2) ^ 2 := by positivity
        linarith
      linarith
    have hnn : (0 : ℚ) ≤ (1 + (z : ℚ) ^ v z) / (z : ℚ) ^ v z := by positivity
    have h2 : ((1 + (z : ℚ) ^ v z) / (z : ℚ) ^ v z) ^ 4000 ≤
        (1 / (1 - 1 / (z : ℚ) ^ 2)) ^ 4000 :=
      pow_le_pow_left₀ hnn h1 4000
    have hMu : (4000 : ℚ) * (1 / (z : ℚ) ^ 2) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]
      nlinarith
    have h3 : (1 / (1 - 1 / (z : ℚ) ^ 2)) ^ 4000 ≤ 1 / (1 - (4000 : ℚ) * (1 / (z : ℚ) ^ 2)) :=
      pow_inv_one_sub_le (by positivity) (by simpa using hMu)
    have h4 : 1 / (1 - (4000 : ℚ) * (1 / (z : ℚ) ^ 2)) ≤ ((z : ℚ) + 1) / ((z : ℚ) - 3) := by
      have hden1 : (0 : ℚ) < 1 - (4000 : ℚ) * (1 / (z : ℚ) ^ 2) := by linarith
      have hden2 : (0 : ℚ) < (z : ℚ) - 3 := by linarith
      rw [div_le_div_iff₀ hden1 hden2]
      have hz2ne : (z : ℚ) ^ 2 ≠ 0 := by positivity
      have hrewrite : ((z : ℚ) + 1) * (1 - (4000 : ℚ) * (1 / (z : ℚ) ^ 2)) =
          ((z : ℚ) + 1) * ((z : ℚ) ^ 2 - 4000) / (z : ℚ) ^ 2 := by field_simp [hz2ne]
      rw [one_mul, hrewrite, le_div_iff₀ (by positivity)]
      nlinarith
    have h5 : ((z : ℚ) + 1) / ((z : ℚ) - 3) ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) :=
      div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
    exact ((h2.trans h3).trans h4).trans h5
  have hpow_le : (∏ z ∈ S, ((1 + (z : ℚ) ^ v z) / (z : ℚ) ^ v z)) ^ 4000 ≤ 2101 / 2097 := by
    rw [← Finset.prod_pow]
    exact (Finset.prod_le_prod (fun z hz => by
      have : (0 : ℚ) < (z : ℚ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) (hadm z hz).1
      positivity) hstep).trans hprod
  have hbern : (2101 / 2097 : ℚ) < (10000005 / 10000000 : ℚ) ^ 4000 := by
    have hb := one_add_mul_le_pow (show (-2 : ℚ) ≤ (5 / 10000000 : ℚ) by norm_num) 4000
    have h1 : (1 : ℚ) + (5 / 10000000 : ℚ) = (10000005 / 10000000 : ℚ) := by norm_num
    rw [h1] at hb
    have h2 : (2101 / 2097 : ℚ) < 1 + (4000 : ℚ) * (5 / 10000000 : ℚ) := by norm_num
    exact lt_of_lt_of_le h2 (by simpa using hb)
  by_contra hgt
  push Not at hgt
  have hlt := pow_lt_pow_left₀ hgt (by norm_num : (0 : ℚ) ≤ 10000005 / 10000000) (by norm_num : 4000 ≠ 0)
  exact not_lt_of_ge hpow_le (hbern.trans hlt)

private lemma denom_bound_any {a : ℕ} {S : Finset ℕ} {v : ℕ → ℕ}
    (ha65 : 65 ≤ a) (hSne : S.Nonempty)
    (hadm : ∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hv2 : ∀ z ∈ S, 2 ≤ v z) :
    ((1 + (2 : ℚ) ^ a) / (2 : ℚ) ^ a) *
      ∏ z ∈ S, ((1 + (z : ℚ) ^ v z) / (z : ℚ) ^ v z) ≤ (10000006 / 10000000 : ℚ) := by
  have h2le : (1 + (2 : ℚ) ^ a) / (2 : ℚ) ^ a ≤ 100000000001 / 100000000000 := by
    rw [add_div, div_self (by positivity), add_comm]
    have hpow : (10 ^ 11 : ℚ) ≤ (2 : ℚ) ^ a :=
      le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) ha65)
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 10 ^ 11) hpow
    linarith
  have hSle := s_own_power_bound_any hSne hadm hprod hv2
  have hSnn : (0 : ℚ) ≤ ∏ z ∈ S, ((1 + (z : ℚ) ^ v z) / (z : ℚ) ^ v z) :=
    Finset.prod_nonneg (fun z hz => by
      have : (0 : ℚ) < (z : ℚ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) (hadm z hz).1
      positivity)
  exact (mul_le_mul h2le hSle hSnn (by norm_num)).trans (by norm_num)

private lemma s_term_ge_one {S : Finset ℕ}
    (hadm : ∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z) :
    ∀ z ∈ S, (1 : ℚ) ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) := by
  intro z hz
  have hzk : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast (hadm z hz).2
  rw [one_le_div (by linarith)]
  linarith

private lemma s_elem_ge_of_card {S : Finset ℕ} {k zmin : ℕ} (hk : k ≤ S.card)
    (hadm : ∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hzmin_spec : 4 * (zmin : ℚ) - 4 < 2101 * (2 + (k : ℚ)) + 2097) :
    ∀ z ∈ S, zmin ≤ z := by
  intro z hz
  have hsub : ({z} : Finset ℕ) ⊆ S := Finset.singleton_subset_iff.mpr hz
  have h1 := prod_le_prod_of_subset_ge_one hsub (s_term_ge_one hadm)
  rw [Finset.prod_singleton] at h1
  have hle := h1.trans hprod
  have hzk : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast (hadm z hz).2
  have hkq : (k : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hk
  have ht : ((z : ℚ) + 1) / ((z : ℚ) - 2 - (k : ℚ)) ≤
      ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) :=
    div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  have hle2 := ht.trans hle
  rw [div_le_div_iff₀ (by linarith) (by norm_num)] at hle2
  by_contra hlt
  have hzle : (z : ℚ) ≤ (zmin : ℚ) - 1 := by
    have : z + 1 ≤ zmin := by omega
    have hq : ((z + 1 : ℕ) : ℚ) ≤ (zmin : ℚ) := by exact_mod_cast this
    push_cast at hq; linarith
  linarith

private lemma s_fiber_bound_all_of_card_ge {S : Finset ℕ} {k zmin M : ℕ} {x : ℚ}
    (hk : k ≤ S.card) (hMpos : 0 < M) (hx0 : 0 ≤ x)
    (hadm : ∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hzmin : ∀ z ∈ S, zmin ≤ z)
    (h4M : 4 * M < 3 * zmin)
    (hlin : M * (3 * k + 10) ≤ (3 * k + 9 - M) * zmin)
    (hMle : M ≤ 3 * k + 9)
    (hR : (2101 / 2097 : ℚ) ^ 4 ≤ 1 + (M : ℚ) * x) :
    ∏ z ∈ S, ((3 * (z : ℚ)) / (3 * (z : ℚ) - 4)) ≤ 1 + x := by
  have hterm : ∀ z ∈ S,
      ((3 * (z : ℚ)) / (3 * (z : ℚ) - 4)) ^ M ≤
        (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ^ 4 := by
    intro z hzS
    have hzz : (zmin : ℚ) ≤ (z : ℚ) := by exact_mod_cast hzmin z hzS
    have hzk : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast (hadm z hzS).2
    have hkq : (k : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hk
    have hz2100 : (2100 : ℚ) ≤ (z : ℚ) := by exact_mod_cast (hadm z hzS).1
    have h4Mq : 4 * (M : ℚ) < 3 * (zmin : ℚ) := by exact_mod_cast h4M
    have hu_eq : (3 * (z : ℚ)) / (3 * (z : ℚ) - 4) = 1 / (1 - 4 / (3 * (z : ℚ))) := by
      have hz0 : (3 * (z : ℚ)) ≠ 0 := by linarith
      have hd0 : (3 * (z : ℚ) - 4) ≠ 0 := by linarith
      field_simp [hz0, hd0]
    have hMu : (M : ℚ) * (4 / (3 * (z : ℚ))) < 1 := by
      rw [mul_div_assoc', div_lt_one (by linarith)]
      linarith
    have h1 : ((3 * (z : ℚ)) / (3 * (z : ℚ) - 4)) ^ M ≤
        1 / (1 - (M : ℚ) * (4 / (3 * (z : ℚ)))) := by
      rw [hu_eq]
      exact pow_inv_one_sub_le (by positivity) hMu
    have h1eq : 1 / (1 - (M : ℚ) * (4 / (3 * (z : ℚ)))) =
        (3 * (z : ℚ)) / (3 * (z : ℚ) - 4 * (M : ℚ)) := by
      have hz0 : (3 * (z : ℚ)) ≠ 0 := by linarith
      have hd0 : (3 * (z : ℚ) - 4 * (M : ℚ)) ≠ 0 := by linarith
      field_simp [hz0, hd0]
    rw [h1eq] at h1
    have hlinq : (M : ℚ) * (3 * (k : ℚ) + 10) ≤ (3 * (k : ℚ) + 9 - (M : ℚ)) * (zmin : ℚ) := by
      have hsub : ((3 * k + 9 - M : ℕ) : ℚ) = 3 * (k : ℚ) + 9 - (M : ℚ) := by
        rw [Nat.cast_sub hMle]; push_cast; ring
      have hcast : ((M * (3 * k + 10) : ℕ) : ℚ) ≤ (((3 * k + 9 - M) * zmin : ℕ) : ℚ) := by
        exact_mod_cast hlin
      push_cast at hcast
      rw [hsub] at hcast
      exact hcast
    have hlin_z : (M : ℚ) * (3 * (k : ℚ) + 10) ≤ (3 * (k : ℚ) + 9 - (M : ℚ)) * (z : ℚ) := by
      have hcoeff : (0 : ℚ) ≤ 3 * (k : ℚ) + 9 - (M : ℚ) := by
        have : (M : ℚ) ≤ 3 * (k : ℚ) + 9 := by exact_mod_cast hMle
        linarith
      nlinarith
    have h2 : (3 * (z : ℚ)) / (3 * (z : ℚ) - 4 * (M : ℚ)) ≤
        1 + 4 * ((3 + (k : ℚ)) / ((z : ℚ) - 2 - (k : ℚ))) := by
      have hd1 : (0 : ℚ) < 3 * (z : ℚ) - 4 * (M : ℚ) := by linarith
      have hd2 : (0 : ℚ) < (z : ℚ) - 2 - (k : ℚ) := by linarith
      rw [show (1 : ℚ) + 4 * ((3 + (k : ℚ)) / ((z : ℚ) - 2 - (k : ℚ))) =
        ((z : ℚ) - 2 - (k : ℚ) + 4 * (3 + (k : ℚ))) / ((z : ℚ) - 2 - (k : ℚ)) by
        field_simp [hd2.ne']]
      rw [div_le_div_iff₀ hd1 hd2]
      nlinarith
    have h3 : 1 + 4 * ((3 + (k : ℚ)) / ((z : ℚ) - 2 - (k : ℚ))) ≤
        (((z : ℚ) + 1) / ((z : ℚ) - 2 - (k : ℚ))) ^ 4 := by
      have heq : ((z : ℚ) + 1) / ((z : ℚ) - 2 - (k : ℚ)) =
          1 + (3 + (k : ℚ)) / ((z : ℚ) - 2 - (k : ℚ)) := by
        have hd : (z : ℚ) - 2 - (k : ℚ) ≠ 0 := by linarith
        field_simp [hd]; ring
      rw [heq]
      have hb := one_add_mul_le_pow (show (-2 : ℚ) ≤ (3 + (k : ℚ)) / ((z : ℚ) - 2 - (k : ℚ)) by
        have : (0 : ℚ) ≤ (3 + (k : ℚ)) / ((z : ℚ) - 2 - (k : ℚ)) :=
          div_nonneg (by positivity) (by linarith)
        linarith) 4
      simpa using hb
    have h4 : (((z : ℚ) + 1) / ((z : ℚ) - 2 - (k : ℚ))) ^ 4 ≤
        (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ^ 4 := by
      refine pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) ?_ 4
      exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
    exact ((h1.trans h2).trans h3).trans h4
  have hprod_nn : (0 : ℚ) ≤ ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) :=
    Finset.prod_nonneg (fun z hz => by linarith [s_term_ge_one hadm z hz])
  have hpowM : (∏ z ∈ S, ((3 * (z : ℚ)) / (3 * (z : ℚ) - 4))) ^ M ≤ (1 + x) ^ M := by
    have h1 := Finset.prod_le_prod (fun z hz => by
      have hz2100 : (2100 : ℚ) ≤ (z : ℚ) := by exact_mod_cast (hadm z hz).1
      have : (0 : ℚ) < 3 * (z : ℚ) - 4 := by linarith
      positivity) hterm
    rw [Finset.prod_pow, Finset.prod_pow] at h1
    have h2 : (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ^ 4 ≤
        (2101 / 2097 : ℚ) ^ 4 :=
      pow_le_pow_left₀ hprod_nn hprod 4
    have h3 : 1 + (M : ℚ) * x ≤ (1 + x) ^ M := one_add_mul_le_pow (by linarith) M
    exact ((h1.trans h2).trans hR).trans h3
  by_contra hgt
  push Not at hgt
  have hlt := pow_lt_pow_left₀ hgt (by linarith) hMpos.ne'
  linarith

private lemma single_S_fiber_bound_all {S P Fsingle : Finset ℕ} {z0 : ℕ}
    (hz0S : z0 ∈ S) (hz0m2 : z0 % 3 = 2)
    (hS_prime : ∀ w ∈ S, w.Prime ∧ 2100 ≤ w)
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 5057 ≤ p ∧ p % 3 = 1)
    (hFsin : ∀ s ∈ Fsingle, s ∈ P ∧ ∃ w ∈ S, ordCompl[2] (s + 1) = w) :
    ∏ s ∈ Fsingle, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤
      ((3 * (z0 : ℚ)) / (3 * (z0 : ℚ) - 2)) *
      ∏ w ∈ S.erase z0, ((3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) := by
  classical
  have hmaps : ∀ s ∈ Fsingle, ordCompl[2] (s + 1) ∈ S := fun s hs => by
    obtain ⟨w, hw, heq⟩ := (hFsin s hs).2
    rwa [heq]
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  let f : ℕ → ℚ := fun w =>
    if w = z0 then (3 * (w : ℚ)) / (3 * (w : ℚ) - 2) else (3 * (w : ℚ)) / (3 * (w : ℚ) - 4)
  have hle_f : ∏ w ∈ S, ∏ s ∈ Fsingle.filter (fun s => ordCompl[2] (s + 1) = w),
      ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ ∏ w ∈ S, f w := by
    refine Finset.prod_le_prod (fun w _ => Finset.prod_nonneg (fun s hs => ?_)) (fun w hwS => ?_)
    · have hsP := (hFsin s (Finset.mem_filter.mp hs).1).1
      have hsq : (5057 : ℚ) ≤ (s : ℚ) := by exact_mod_cast (hP_prop s hsP).2.1
      have : (0 : ℚ) < (s : ℚ) - 1 := by linarith only [hsq]
      positivity
    · have hwI := hS_prime w hwS
      have hw3 : w % 3 ≠ 0 := fun h0 => by
        have := (Nat.prime_dvd_prime_iff_eq prime_3 hwI.1).mp (Nat.dvd_of_mod_eq_zero h0)
        omega
      by_cases hwm2 : w % 3 = 2
      · have hfac := factor4_fiber_bound (F := Fsingle.filter (fun s => ordCompl[2] (s + 1) = w))
          (z0 := 2 * w) (by omega) (fun s hs => by
          have ⟨hsF, hoc⟩ := Finset.mem_filter.mp hs
          have hsI := hP_prop s (hFsin s hsF).1
          have hpow : s + 1 = 2 ^ (s + 1).factorization 2 * w := by
            have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
            rw [hoc] at this; exact this.symm
          have heven := even_exp_of_mod_three hsI.2.2 hwm2 hpow
          have h2s : 2 ∣ s + 1 := by
            obtain ⟨k, hk⟩ := hsI.1.odd_of_ne_two (by omega)
            exact ⟨k + 1, by omega⟩
          have he1 : 1 ≤ (s + 1).factorization 2 :=
            Nat.prime_two.factorization_pos_of_dvd (by omega) h2s
          obtain ⟨t, ht⟩ := heven
          refine ⟨t - 1, ?_⟩
          rw [hpow, ht]
          have hexp : t + t = 2 * (t - 1) + 2 := by omega
          rw [hexp, pow_add, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]; ring)
        refine hfac.trans ?_
        have hwq : (2100 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hwI.2
        dsimp only [f]; push_cast
        split_ifs
        · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
        · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      · have hwm1 : w % 3 = 1 := by omega
        have hwne : w ≠ z0 := fun h => by rw [h] at hwm1; omega
        have hfac := factor4_fiber_bound (F := Fsingle.filter (fun s => ordCompl[2] (s + 1) = w))
          (z0 := w) (by omega) (fun s hs => by
          have ⟨hsF, hoc⟩ := Finset.mem_filter.mp hs
          have hsI := hP_prop s (hFsin s hsF).1
          obtain ⟨t, ht⟩ := odd_pow_mul_ge hsI.2.2 hwm1 hoc
          refine ⟨t, ?_⟩
          rw [ht, pow_succ, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]; ring)
        dsimp only [f]; rwa [if_neg hwne]
  refine hle_f.trans_eq ?_
  rw [← Finset.mul_prod_erase S f hz0S]
  congr 1
  · dsimp only [f]; rw [if_pos rfl]
  · refine Finset.prod_congr rfl fun w hw => ?_
    dsimp only [f]; rw [if_neg (Finset.mem_erase.mp hw).1]

private lemma single_S_z0_le_all {S : Finset ℕ} {z0 : ℕ}
    (hz0S : z0 ∈ S) (hadm : ∀ w ∈ S, 2100 ≤ w ∧ S.card + 3 ≤ w) :
    ((3 * (z0 : ℚ)) / (3 * (z0 : ℚ) - 2)) *
      ∏ w ∈ S.erase z0, ((3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) ≤
      ∏ w ∈ S, ((3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) := by
  rw [← Finset.mul_prod_erase S (fun w : ℕ => (3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) hz0S]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun w hw => by
    have : (2100 : ℚ) ≤ (w : ℚ) := by exact_mod_cast (hadm w (Finset.mem_erase.mp hw).2).1
    have : (0 : ℚ) < 3 * (w : ℚ) - 4 := by linarith
    positivity)
  have hz0q : (2100 : ℚ) ≤ (z0 : ℚ) := by exact_mod_cast (hadm z0 hz0S).1
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma higher_S_bound_any {S F : Finset ℕ}
    (hSne : S.Nonempty)
    (hS_prime : ∀ w ∈ S, w.Prime ∧ 2100 ≤ w)
    (hadm : ∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hF : ∀ s ∈ F, s.Prime ∧ 3 ≤ s ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → r ∈ S) ∧
      ordCompl[2] (s + 1) ≠ 1 ∧ ∀ w ∈ S, ordCompl[2] (s + 1) ≠ w) :
    ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (1000002 / 1000000 : ℚ) := by
  classical
  let key : ℕ → ℕ := fun s => ordCompl[2] (s + 1)
  let K : Finset ℕ := F.image key
  have hfib : ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) =
      ∏ M ∈ K, ∏ s ∈ F.filter (fun s => key s = M), ((s : ℚ) + 1) / ((s : ℚ) - 1) :=
    (Finset.prod_fiberwise_of_maps_to (fun s hs => Finset.mem_image_of_mem key hs) _).symm
  rw [hfib]
  have hK_info : ∀ M ∈ K, 2100 * 2100 ≤ M ∧ 0 < M ∧ M ≠ 1 ∧ (∀ w ∈ S, M ≠ w) ∧
      (∀ r : ℕ, r.Prime → r ∣ M → r ∈ S) := by
    intro M hM
    rcases Finset.mem_image.mp hM with ⟨s, hs, rfl⟩
    have hsI := hF s hs
    have hpos : 0 < key s := Nat.ordCompl_pos 2 (by omega)
    have hne1 : key s ≠ 1 := hsI.2.2.2.1
    have hnew : ∀ w ∈ S, key s ≠ w := hsI.2.2.2.2
    have hdivS : ∀ r : ℕ, r.Prime → r ∣ key s → r ∈ S := by
      intro r hrp hrdvd
      have hr2 : r ≠ 2 := by
        intro h2; subst h2
        exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : s + 1 ≠ 0) hrdvd
      exact hsI.2.2.1 r hrp hr2 (hrdvd.trans (Nat.ordCompl_dvd (s + 1) 2))
    obtain ⟨r₁, hr₁p, hr₁d⟩ := Nat.exists_prime_and_dvd hne1
    obtain ⟨m, hm⟩ := hr₁d
    have hr₁S : r₁ ∈ S := hdivS r₁ hr₁p ⟨m, hm⟩
    have hm1 : m ≠ 1 := by
      intro h1; rw [h1, mul_one] at hm
      exact hnew r₁ hr₁S hm
    obtain ⟨r₂, hr₂p, hr₂m⟩ := Nat.exists_prime_and_dvd hm1
    have hr₂S : r₂ ∈ S := hdivS r₂ hr₂p (hr₂m.trans ⟨r₁, by rw [mul_comm]; exact hm⟩)
    have hr₁ge : 2100 ≤ r₁ := (hS_prime r₁ hr₁S).2
    have hr₂ge : 2100 ≤ r₂ := (hS_prime r₂ hr₂S).2
    have hm_ge : r₂ ≤ m := Nat.le_of_dvd (by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, mul_zero] at hm
      linarith only [hm, hpos]) hr₂m
    have hbig : 2100 * 2100 ≤ key s := by
      rw [hm]
      exact Nat.mul_le_mul hr₁ge (le_trans hr₂ge hm_ge)
    exact ⟨hbig, hpos, hne1, hnew, hdivS⟩
  have hstep1 : ∏ M ∈ K, ∏ s ∈ F.filter (fun s => key s = M), ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤
      ∏ M ∈ K, (1 + (3 : ℚ) / (M : ℚ)) := by
    refine Finset.prod_le_prod (fun M _ => Finset.prod_nonneg (fun s hs => ?_)) (fun M hM => ?_)
    · have hs3 : (3 : ℚ) ≤ (s : ℚ) := by exact_mod_cast (hF s (Finset.mem_filter.mp hs).1).2.1
      have : (0 : ℚ) < (s : ℚ) - 1 := by linarith
      positivity
    · have hMI := hK_info M hM
      have hqr : ∏ s ∈ F.filter (fun s => key s = M), ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤
          (M : ℚ) / ((M : ℚ) - 2) := by
        refine qr_fiber_bound (by omega) (fun s hs => ?_)
        have ⟨hsF, hks⟩ := Finset.mem_filter.mp hs
        have hsI := hF s hsF
        have h2s : 2 ∣ s + 1 := by
          obtain ⟨k, hk⟩ := hsI.1.odd_of_ne_two (by omega)
          exact ⟨k + 1, by omega⟩
        have hpow : s + 1 = 2 ^ (s + 1).factorization 2 * M := by
          have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
          dsimp only [key] at hks
          rw [hks] at this
          exact this.symm
        exact ⟨hpow, Nat.prime_two.factorization_pos_of_dvd (by omega) h2s⟩
      refine hqr.trans ?_
      have hM6 : (6 : ℚ) ≤ (M : ℚ) := by exact_mod_cast (show 6 ≤ M by omega)
      have h1 : (0 : ℚ) < (M : ℚ) - 2 := by linarith
      have h2 : (0 : ℚ) < (M : ℚ) := by linarith
      rw [show (1 : ℚ) + 3 / (M : ℚ) = ((M : ℚ) + 3) / (M : ℚ) by field_simp [h2.ne']]
      rw [div_le_div_iff₀ h1 h2]
      nlinarith
  refine hstep1.trans ?_
  let N := K.sup (fun M => S.sup (fun w => M.factorization w)) + 2
  let K' := K ∪ insert 1 S
  have hdisj : Disjoint K (insert 1 S) := by
    rw [Finset.disjoint_left]
    intro M hMK hM1S
    have hMI := hK_info M hMK
    rcases Finset.mem_insert.mp hM1S with rfl | hMS
    · exact hMI.2.2.1 rfl
    · exact hMI.2.2.2.1 M hMS rfl
  have h1notS : (1 : ℕ) ∉ S := fun h1 => (hS_prime 1 h1).1.ne_one rfl
  have hK'_sum : ∑ M ∈ K', (1 : ℚ) / (M : ℚ) ≤ ∏ w ∈ S, ((w : ℚ) / ((w : ℚ) - 1)) := by
    refine smooth_sum_le S (fun w hw => (hS_prime w hw).1) N K' ?_
    intro M hM
    rcases Finset.mem_union.mp hM with hMK | hM1S
    · have hMI := hK_info M hMK
      refine ⟨hMI.2.1, hMI.2.2.2.2, fun w hw => ?_⟩
      have h1 : M.factorization w ≤ S.sup (fun u => M.factorization u) := Finset.le_sup hw
      have h2 : S.sup (fun u => M.factorization u) ≤ K.sup (fun x => S.sup (fun u => x.factorization u)) :=
        Finset.le_sup (f := fun x => S.sup (fun u => x.factorization u)) hMK
      omega
    · rcases Finset.mem_insert.mp hM1S with rfl | hMS
      · refine ⟨by norm_num, fun r hrp hrdvd => (hrp.not_dvd_one hrdvd).elim, fun w _ => ?_⟩
        simp; omega
      · have hMp := (hS_prime M hMS).1
        refine ⟨hMp.pos, fun r hrp hrdvd => ?_, fun w hw => ?_⟩
        · rw [(Nat.prime_dvd_prime_iff_eq hrp hMp).mp hrdvd]; exact hMS
        · by_cases hwM : w = M
          · rw [hwM, hMp.factorization_self]; omega
          · rw [hMp.factorization, Finsupp.single_eq_of_ne hwM]; omega
  have hsum_split : ∑ M ∈ K', (1 : ℚ) / (M : ℚ) =
      (∑ M ∈ K, (1 : ℚ) / (M : ℚ)) + 1 + ∑ w ∈ S, (1 : ℚ) / (w : ℚ) := by
    dsimp only [K']
    rw [Finset.sum_union hdisj, Finset.sum_insert h1notS]
    simp; ring
  have hcard1 : 1 ≤ S.card := Finset.card_pos.mpr hSne
  let b : ℕ → ℚ := fun w => 1 / ((w : ℚ) - 1)
  have hb0 : ∀ w ∈ S, 0 ≤ b w := fun w hw => by
    have hw2100 : (2100 : ℚ) ≤ (w : ℚ) := by exact_mod_cast (hadm w hw).1
    have : (0 : ℚ) < (w : ℚ) - 1 := by linarith
    dsimp only [b]; positivity
  have h4b_le : 1 + 4 * ∑ w ∈ S, b w ≤ 2101 / 2097 := by
    have hsum4 : 1 + ∑ w ∈ S, (4 * b w) ≤ ∏ w ∈ S, (1 + 4 * b w) :=
      one_add_sum_le_prod S (fun w => 4 * b w) (fun w hw => by linarith [hb0 w hw])
    rw [← Finset.mul_sum] at hsum4
    refine hsum4.trans ((Finset.prod_le_prod (fun w hw => by linarith [hb0 w hw]) (fun w hw => ?_)).trans hprod)
    have hw2100 : (2100 : ℚ) ≤ (w : ℚ) := by exact_mod_cast (hadm w hw).1
    have hwk : (S.card : ℚ) + 3 ≤ (w : ℚ) := by exact_mod_cast (hadm w hw).2
    have hk1 : (1 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hcard1
    dsimp only [b]
    have hd1 : (0 : ℚ) < (w : ℚ) - 1 := by linarith
    have hd2 : (0 : ℚ) < (w : ℚ) - 2 - (S.card : ℚ) := by linarith
    rw [show (1 : ℚ) + 4 * (1 / ((w : ℚ) - 1)) = ((w : ℚ) + 3) / ((w : ℚ) - 1) by
      field_simp [hd1.ne']; ring]
    rw [div_le_div_iff₀ hd1 hd2]
    nlinarith
  have hsum_b : ∑ w ∈ S, b w ≤ 1 / 2097 := by linarith
  have hprod_b : ∏ w ∈ S, ((w : ℚ) / ((w : ℚ) - 1)) ≤
      1 + ∑ w ∈ S, b w + (∑ w ∈ S, b w) ^ 2 := by
    have hcongr : ∏ w ∈ S, ((w : ℚ) / ((w : ℚ) - 1)) = ∏ w ∈ S, (1 + b w) := by
      refine Finset.prod_congr rfl fun w hw => ?_
      have hw2100 : (2100 : ℚ) ≤ (w : ℚ) := by exact_mod_cast (hadm w hw).1
      dsimp only [b]
      have hd : (w : ℚ) - 1 ≠ 0 := by linarith
      field_simp [hd]; ring
    rw [hcongr]
    exact prod_one_add_le_quad S b hb0 (by linarith)
  have hdiff : ∑ w ∈ S, b w - ∑ w ∈ S, (1 : ℚ) / (w : ℚ) ≤ (1 / 2100 : ℚ) * ∑ w ∈ S, b w := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw => ?_
    have hw2100 : (2100 : ℚ) ≤ (w : ℚ) := by exact_mod_cast (hadm w hw).1
    dsimp only [b]
    have hd1 : (0 : ℚ) < (w : ℚ) - 1 := by linarith
    have hd2 : (0 : ℚ) < (w : ℚ) := by linarith
    have heq : 1 / ((w : ℚ) - 1) - 1 / (w : ℚ) = (1 / (w : ℚ)) * (1 / ((w : ℚ) - 1)) := by
      field_simp [hd1.ne', hd2.ne']; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (by norm_num) hw2100) (by positivity)
  have hsum_K : ∑ M ∈ K, (1 : ℚ) / (M : ℚ) ≤ 5 / 10000000 := by
    have hsq : (∑ w ∈ S, b w) ^ 2 ≤ (1 / 2097 : ℚ) ^ 2 := by
      have hnn : 0 ≤ ∑ w ∈ S, b w := Finset.sum_nonneg hb0
      nlinarith
    have hlin : (1 / 2100 : ℚ) * ∑ w ∈ S, b w ≤ (1 / 2100 : ℚ) * (1 / 2097 : ℚ) :=
      mul_le_mul_of_nonneg_left hsum_b (by norm_num)
    have hK_le : ∑ M ∈ K, (1 : ℚ) / (M : ℚ) ≤
        (∑ w ∈ S, b w - ∑ w ∈ S, (1 : ℚ) / (w : ℚ)) + (∑ w ∈ S, b w) ^ 2 := by
      linarith [hK'_sum, hsum_split, hprod_b]
    linarith [hK_le, hdiff, hlin, hsq, (by norm_num : (1 / 2100 : ℚ) * (1 / 2097) + (1 / 2097) ^ 2 ≤ 5 / 10000000)]
  have hsum3 : ∑ M ∈ K, (3 : ℚ) / (M : ℚ) < 1 := by
    have : ∑ M ∈ K, (3 : ℚ) / (M : ℚ) = 3 * ∑ M ∈ K, (1 : ℚ) / (M : ℚ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun M _ => by ring
    linarith
  have hinv := prod_one_add_le_inv_one_sub_sum K (fun M => (3 : ℚ) / (M : ℚ))
    (fun M hM => by
      have : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (hK_info M hM).2.1
      positivity) hsum3
  refine hinv.trans ?_
  have h3s : ∑ M ∈ K, (3 : ℚ) / (M : ℚ) ≤ 15 / 10000000 := by
    have : ∑ M ∈ K, (3 : ℚ) / (M : ℚ) = 3 * ∑ M ∈ K, (1 : ℚ) / (M : ℚ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun M _ => by ring
    linarith
  have hsub : 1 - (15 / 10000000 : ℚ) ≤ 1 - ∑ M ∈ K, (3 : ℚ) / (M : ℚ) := by linarith
  exact (one_div_le_one_div_of_le (by norm_num) hsub).trans (by norm_num)


/- ### 9. Refined child and start lower bounds (10 composite-witness lemmas) -/

private lemma mersenne_cases {s : ℕ} (hs_p : s.Prime) (hs5057 : 5057 ≤ s)
    (hs_mod3 : s % 3 = 1) (hoc : ordCompl[2] (s + 1) = 1) :
    s = 8191 ∨ s = 131071 ∨ s = 524287 ∨ ∃ j : ℕ, s + 1 = 2 * 4 ^ j * (2 ^ 30) := by
  obtain ⟨t, ht⟩ := odd_pow_mul_ge hs_mod3 (by norm_num) hoc
  clear hoc
  rw [mul_one] at ht
  rcases nat_cases_16 t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | ht15
  · norm_num at ht; linarith only [ht, hs5057]
  · norm_num at ht; linarith only [ht, hs5057]
  · norm_num at ht; linarith only [ht, hs5057]
  · norm_num at ht; linarith only [ht, hs5057]
  · norm_num at ht; linarith only [ht, hs5057]
  · norm_num at ht; linarith only [ht, hs5057]
  · left; norm_num at ht; linarith only [ht]
  · norm_num at ht
    exact (not_prime_of_mul (a := 7) (b := 4681) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
  · right; left; norm_num at ht; linarith only [ht]
  · right; right; left; norm_num at ht; linarith only [ht]
  · norm_num at ht
    exact (not_prime_of_mul (a := 7) (b := 299593) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
  · norm_num at ht
    exact (not_prime_of_mul (a := 47) (b := 178481) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
  · norm_num at ht
    exact (not_prime_of_mul (a := 31) (b := 1082401) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
  · norm_num at ht
    exact (not_prime_of_mul (a := 7) (b := 19173961) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
  · norm_num at ht
    exact (not_prime_of_mul (a := 233) (b := 2304167) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
  · right; right; right
    refine ⟨t - 15, ?_⟩
    rw [ht]
    have hexp : 2 * t + 1 = 1 + 2 * (t - 15) + 30 := by omega
    rw [hexp, pow_add, pow_add, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]; ring

private lemma child_lb_8191_no16 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hne16 : c ≠ 16381) (hdvd : 8191 ∣ c + 1) (hsqf : ¬ 8191 ^ 2 ∣ c + 1)
    (hge223 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r) :
    262111 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 8191
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    clear hoc
    rcases nat_cases_3 t with rfl | rfl | ht2
    · norm_num at ht; exact absurd (by linarith only [ht]) hne16
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 9361) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have : 2 ^ 5 ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith only [ht, this]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_8191 (by norm_num) hdvd hsqf hoc
    have hr223 := hge223 r hrp hr2 hrdvd
    have hmul := two_mul_three_primes_le hc_p hc3 prime_8191 (by norm_num) hrp hr2 hrne hdvd hrdvd
    nlinarith only [hmul, hr223]

private lemma child_lb_131071 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 131071 ∣ c + 1) (hsqf : ¬ 131071 ^ 2 ∣ c + 1)
    (hge223 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r) :
    4194271 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 131071
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    clear hoc
    rcases nat_cases_3 t with rfl | rfl | ht2
    · norm_num at ht
      exact (not_prime_of_mul (a := 11) (b := 23831) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 13) (b := 80659) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have : 2 ^ 5 ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith only [ht, this]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_131071 (by norm_num) hdvd hsqf hoc
    have hr223 := hge223 r hrp hr2 hrdvd
    have hmul := two_mul_three_primes_le hc_p hc3 prime_131071 (by norm_num) hrp hr2 hrne hdvd hrdvd
    nlinarith only [hmul, hr223]

private lemma start_lb_223 {s : ℕ} (hs_p : s.Prime) (hs5057 : 5057 ≤ s) (hs_mod3 : s % 3 = 1)
    (hdvd : 223 ∣ s + 1) (hsqf : ¬ 223 ^ 2 ∣ s + 1)
    (hother : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 223 → r ∣ s + 1 → 2100 ≤ r) :
    936599 ≤ s := by
  by_cases hoc : ordCompl[2] (s + 1) = 223
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hs_mod3 (by norm_num) hoc
    clear hoc
    rcases nat_cases_7 t with rfl | rfl | rfl | rfl | rfl | rfl | ht6
    · norm_num at ht; linarith only [ht, hs5057]
    · norm_num at ht; linarith only [ht, hs5057]
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 1427) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 17) (b := 1679) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 22835) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 13) (b := 35131) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
    · have : 2 ^ 13 ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith only [ht, this]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_223 (by norm_num) hdvd hsqf hoc
    have hr2100 := hother r hrp hr2 hrne hrdvd
    have hmul := two_mul_three_primes_le hs_p (by linarith only [hs5057]) prime_223 (by norm_num) hrp hr2 hrne hdvd hrdvd
    nlinarith only [hmul, hr2100]

private lemma start_lb_607_no19 {s : ℕ} (hs_p : s.Prime) (hs5057 : 5057 ≤ s) (hs_mod3 : s % 3 = 1)
    (hne19 : s ≠ 19423) (hdvd : 607 ∣ s + 1) (hsqf : ¬ 607 ^ 2 ∣ s + 1) (hsqf223 : ¬ 223 ^ 2 ∣ s + 1)
    (hother : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 607 → r ∣ s + 1 → r = 223 ∨ 2100 ≤ r) :
    2549399 ≤ s := by
  by_cases hoc : ordCompl[2] (s + 1) = 607
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hs_mod3 (by norm_num) hoc
    clear hoc
    rcases nat_cases_7 t with rfl | rfl | rfl | rfl | rfl | rfl | ht6
    · norm_num at ht; linarith only [ht, hs5057]
    · norm_num at ht; linarith only [ht, hs5057]
    · norm_num at ht; exact absurd (by linarith only [ht]) hne19
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 15539) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 11) (b := 28253) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 248627) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
    · have : 2 ^ 13 ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith only [ht, this]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_607 (by norm_num) hdvd hsqf hoc
    clear hoc
    rcases hother r hrp hr2 hrne hrdvd with rfl | hr2100
    · rcases two_prime_odd_pow_or_third hs_p (by linarith only [hs5057]) hs_mod3 prime_223 (by norm_num) (by norm_num)
          prime_607 (by norm_num) (by norm_num) (by norm_num) hrdvd hdvd hsqf223 hsqf with
        ⟨t, ht⟩ | ⟨w, hwp, hw2, hw223, hw607, hwdvd, hwm⟩
      · rcases nat_cases_4 t with rfl | rfl | rfl | ht3
        · norm_num at ht
          exact (not_prime_of_mul (a := 11) (b := 24611) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
        · norm_num at ht
          exact (not_prime_of_mul (a := 13) (b := 83299) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
        · norm_num at ht
          exact (not_prime_of_mul (a := 7) (b := 618793) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
        · have : 2 ^ 7 ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          nlinarith only [ht, this]
      · rcases hother w hwp hw2 hw607 hwdvd with rfl | hw2100
        · exact (hw223 rfl).elim
        · nlinarith only [hwm, hw2100]
    · have hmul := two_mul_three_primes_le hs_p (by linarith only [hs5057]) prime_607 (by norm_num) hrp hr2 hrne hdvd hrdvd
      nlinarith only [hmul, hr2100]

private lemma start_lb_3967_no79 {s : ℕ} (hs_p : s.Prime) (hs3 : 3 ≤ s) (hs_mod3 : s % 3 = 1)
    (hne79 : s ≠ 7933) (hdvd : 3967 ∣ s + 1) (hsqf : ¬ 3967 ^ 2 ∣ s + 1)
    (hge223 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → 223 ≤ r) :
    s = 126943 ∨ 1769281 ≤ s := by
  by_cases hoc : ordCompl[2] (s + 1) = 3967
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hs_mod3 (by norm_num) hoc
    clear hoc
    rcases nat_cases_5 t with rfl | rfl | rfl | rfl | ht4
    · norm_num at ht; exact absurd (by linarith only [ht]) hne79
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 6347) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
    · left; norm_num at ht; linarith only [ht]
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 101555) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
    · right
      have : 2 ^ 9 ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith only [ht, this]
  · right
    obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_3967 (by norm_num) hdvd hsqf hoc
    have hr223 := hge223 r hrp hr2 hrdvd
    have hmul := two_mul_three_primes_le hs_p hs3 prime_3967 (by norm_num) hrp hr2 hrne hdvd hrdvd
    nlinarith only [hmul, hr223]

private lemma child_lb_126943 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 126943 ∣ c + 1) (hsqf : ¬ 126943 ^ 2 ∣ c + 1)
    (hge223 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r) :
    16248703 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 126943
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    clear hoc
    rcases nat_cases_4 t with rfl | rfl | rfl | ht3
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 50777) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 211) (b := 4813) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 812435) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have : 2 ^ 7 ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith only [ht, this]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_126943 (by norm_num) hdvd hsqf hoc
    have hr223 := hge223 r hrp hr2 hrdvd
    have hmul := two_mul_three_primes_le hc_p hc3 prime_126943 (by norm_num) hrp hr2 hrne hdvd hrdvd
    nlinarith only [hmul, hr223]

private lemma child_lb_19423 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 19423 ∣ c + 1) (hsqf : ¬ 19423 ^ 2 ∣ c + 1)
    (hge223 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r) :
    c = 155383 ∨ 8662657 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 19423
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    clear hoc
    rcases nat_cases_5 t with rfl | rfl | rfl | rfl | ht4
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 7769) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · left; norm_num at ht; linarith only [ht]
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 124307) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 11) (b := 226013) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · right
      have : 2 ^ 9 ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith only [ht, this]
  · right
    obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_19423 (by norm_num) hdvd hsqf hoc
    have hr223 := hge223 r hrp hr2 hrdvd
    have hmul := two_mul_three_primes_le hc_p hc3 prime_19423 (by norm_num) hrp hr2 hrne hdvd hrdvd
    nlinarith only [hmul, hr223]

private lemma child_lb_155383 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 155383 ∣ c + 1) (hsqf : ¬ 155383 ^ 2 ∣ c + 1)
    (hge223 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r) :
    69300817 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 155383
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    clear hoc
    rcases nat_cases_5 t with rfl | rfl | rfl | rfl | ht4
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 62153) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 89) (b := 13967) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 994451) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 2841289) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have : 2 ^ 9 ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith only [ht, this]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_155383 (by norm_num) hdvd hsqf hoc
    have hr223 := hge223 r hrp hr2 hrdvd
    have hmul := two_mul_three_primes_le hc_p hc3 prime_155383 (by norm_num) hrp hr2 hrne hdvd hrdvd
    nlinarith only [hmul, hr223]

private lemma child_lb_7933 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 7933 ∣ c + 1) (hsqf : ¬ 7933 ^ 2 ∣ c + 1) (hsqf223 : ¬ 223 ^ 2 ∣ c + 1)
    (hother : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → r = 223 ∨ 607 ≤ r) :
    c = 63463 ∨ c = 1015423 ∨ 9630661 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 7933
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    clear hoc
    rcases nat_cases_6 t with rfl | rfl | rfl | rfl | rfl | ht5
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 3173) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · left; norm_num at ht; linarith only [ht]
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 50771) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · right; left; norm_num at ht; linarith only [ht]
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 812339) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · right; right
      have : 2 ^ 11 ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith only [ht, this]
  · right; right
    obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_7933 (by norm_num) hdvd hsqf hoc
    clear hoc
    rcases hother r hrp hr2 hrdvd with rfl | hr607
    · rcases two_prime_odd_pow_or_third hc_p hc3 hc_mod3 prime_223 (by norm_num) (by norm_num)
          prime_7933 (by norm_num) (by norm_num) (by norm_num) hrdvd hdvd hsqf223 hsqf with
        ⟨t, ht⟩ | ⟨w, hwp, hw2, hw223, hw7933, hwdvd, hwm⟩
      · rcases nat_cases_2 t with rfl | ht1
        · norm_num at ht
          exact (not_prime_of_mul (a := 11) (b := 321647) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
        · have : 2 ^ 3 ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          nlinarith only [ht, this]
      · rcases hother w hwp hw2 hwdvd with rfl | hw607
        · exact (hw223 rfl).elim
        · nlinarith only [hwm, hw607]
    · have hmul := two_mul_three_primes_le hc_p hc3 prime_7933 (by norm_num) hrp hr2 hrne hdvd hrdvd
      nlinarith only [hmul, hr607]

private lemma child_lb_63463 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 63463 ∣ c + 1) (hsqf : ¬ 63463 ^ 2 ∣ c + 1)
    (hge223 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r) :
    28304497 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 63463
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    clear hoc
    rcases nat_cases_5 t with rfl | rfl | rfl | rfl | ht4
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 25385) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 72529) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 406163) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 17) (b := 477839) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have : 2 ^ 9 ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith only [ht, this]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_63463 (by norm_num) hdvd hsqf hoc
    have hr223 := hge223 r hrp hr2 hrdvd
    have hmul := two_mul_three_primes_le hc_p hc3 prime_63463 (by norm_num) hrp hr2 hrne hdvd hrdvd
    nlinarith only [hmul, hr223]

private lemma child_lb_1015423 {c : ℕ} (hp101 : Nat.Prime 1015423)
    (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 1015423 ∣ c + 1) (hsqf : ¬ 1015423 ^ 2 ∣ c + 1)
    (hge223 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r) :
    8123383 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 1015423
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    clear hoc
    rcases nat_cases_2 t with rfl | ht1
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 406169) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have : 2 ^ 3 ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith only [ht, this]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime hp101 (by norm_num) hdvd hsqf hoc
    have hr223 := hge223 r hrp hr2 hrdvd
    have hmul := two_mul_three_primes_le hc_p hc3 hp101 (by norm_num) hrp hr2 hrne hdvd hrdvd
    nlinarith only [hmul, hr223]


/- ### 10. Generic 2-step chain bound and 7-bucket master packing lemma -/

private lemma chain_head_split {L : List ℕ} (hL : L ≠ [])
    (hge3 : ∀ y ∈ L, 3 ≤ y)
    (hstep : ∀ i, (hi : i + 1 < L.length) → 2 * L[i] ≤ L[i + 1] + 1)
    {B : ℚ} (hB1 : 1 ≤ B)
    (htail : ∀ x y rest', L = x :: y :: rest' →
      ∏ p ∈ (y :: rest').toFinset, ((p : ℚ) + 1) / p ≤ B) :
    ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤
      (((L[0]'(List.length_pos_of_ne_nil hL) : ℚ) + 1) / (L[0]'(List.length_pos_of_ne_nil hL) : ℚ)) * B := by
  cases L with
  | nil => exact (hL rfl).elim
  | cons x rest =>
    cases rest with
    | nil =>
      simp only [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (Finset.notMem_empty _),
        Finset.prod_empty, mul_one, List.getElem_cons_zero]
      have hxnn : (0 : ℚ) ≤ ((x : ℚ) + 1) / (x : ℚ) := by
        have : (3 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hge3 x (by simp)
        positivity
      calc ((x : ℚ) + 1) / (x : ℚ)
          = (((x : ℚ) + 1) / (x : ℚ)) * 1 := (mul_one _).symm
        _ ≤ (((x : ℚ) + 1) / (x : ℚ)) * B := mul_le_mul_of_nonneg_left hB1 hxnn
    | cons y rest' =>
      set R := y :: rest'
      have hx_not_R : x ∉ R.toFinset := by
        intro hxR
        have hxR' : x ∈ R := List.mem_toFinset.mp hxR
        obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hxR'
        have hj' : j + 1 < (x :: y :: rest').length := by
          dsimp only [R] at hj; simp only [List.length_cons] at hj ⊢; omega
        have hlt := chain_strictMono hge3 hstep 0 (j + 1) (by simp) hj' (by omega)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
        exact ne_of_lt hlt hj_eq.symm
      rw [List.toFinset_cons, Finset.prod_insert hx_not_R]
      have hxnn : (0 : ℚ) ≤ ((x : ℚ) + 1) / (x : ℚ) := by
        have : (3 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hge3 x (by simp)
        positivity
      simp only [List.getElem_cons_zero]
      exact mul_le_mul_of_nonneg_left (htail x y rest' rfl) hxnn

private lemma prod_subsingleton_le {α : Type*} [DecidableEq α] {F : Finset α} {f : α → ℚ} {B : ℚ}
    (hB1 : 1 ≤ B) (hsub : ∀ a ∈ F, ∀ b ∈ F, a = b) (hle : ∀ a ∈ F, f a ≤ B) :
    ∏ a ∈ F, f a ≤ B := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simpa using hB1
  · have hEq : F = {x} := by
      ext y
      simp only [Finset.mem_singleton]
      exact ⟨fun hy => hsub y hy x hx, fun h => h ▸ hx⟩
    rw [hEq, Finset.prod_singleton]
    exact hle x hx

private lemma mem_K0_dvd_shift_contra {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors)
    (hK0 : ∀ q ∈ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ),
      q ∈ n.primeFactors ∧ n.factorization q = 1)
    (hp_notK0 : p ∉ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ))
    (hp_v1 : n.factorization p = 1) :
    ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      r ∉ ({3, 5, 7, 19, 31} : Finset ℕ) := by
  intro r hrp hr2 hrdvd hrIn
  have h1p : r ∣ 1 + p ^ n.factorization p := by
    rw [hp_v1, pow_one, add_comm]; exact hrdvd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hrIn
  rcases hrIn with rfl | rfl | rfl | rfl | rfl
  · have h5 := hK0 5 (by decide)
    have h3 := hK0 3 (by decide)
    have heq := simple_unique_supplier hn prime_3 (by decide) h3.2 hp h5.1 h1p
      (by rw [h5.2]; norm_num)
    subst heq; exact hp_notK0 (by decide)
  · have h19 := hK0 19 (by decide)
    have h5 := hK0 5 (by decide)
    have heq := simple_unique_supplier hn prime_5 (by decide) h5.2 hp h19.1 h1p
      (by rw [h19.2]; norm_num)
    subst heq; exact hp_notK0 (by decide)
  · have h223 := hK0 223 (by decide)
    have h7 := hK0 7 (by decide)
    have heq := simple_unique_supplier hn prime_7 (by decide) h7.2 hp h223.1 h1p
      (by rw [h223.2]; norm_num)
    subst heq; exact hp_notK0 (by decide)
  · have h607 := hK0 607 (by decide)
    have h19 := hK0 19 (by decide)
    have heq := simple_unique_supplier hn prime_19 (by decide) h19.2 hp h607.1 h1p
      (by rw [h607.2]; norm_num)
    subst heq; exact hp_notK0 (by decide)
  · have h3967 := hK0 3967 (by decide)
    have h31 := hK0 31 (by decide)
    have heq := simple_unique_supplier hn prime_31 (by decide) h31.2 hp h3967.1 h1p
      (by rw [h3967.2]; norm_num)
    subst heq; exact hp_notK0 (by decide)


private lemma h4r1h2_packing_bound {n z0 : ℕ} {S P : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm : ∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hz0S : z0 ∈ S) (hz0m2 : z0 % 3 = 2)
    (hK0 : ∀ q ∈ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ),
      q ∈ n.primeFactors ∧ n.factorization q = 1)
    (hall2100 : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hP_def : P = n.primeFactors \ insert 2 ({3, 5, 7, 19, 31, 223, 607, 3967} ∪ S))
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 5057 ≤ p ∧ p % 3 = 1 ∧ n.factorization p = 1)
    {C3967 C607 C8191 : ℚ}
    (hC3967_1 : 1 ≤ C3967) (hC607_1 : 1 ≤ C607) (hC8191_1 : 1 ≤ C8191)
    (hcap_3967 : ∀ L : List ℕ, (hL : L ≠ []) → (∀ y ∈ L, y ∈ P) →
      (∀ i, (hi : i + 1 < L.length) → L[i] ∣ L[i + 1] + 1 ∧ 2 * L[i] ≤ L[i + 1] + 1) →
      3967 ∣ L[0]'(List.length_pos_of_ne_nil hL) + 1 →
      ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤ C3967)
    (hcap_607 : ∀ L : List ℕ, (hL : L ≠ []) → (∀ y ∈ L, y ∈ P) →
      (∀ i, (hi : i + 1 < L.length) → L[i] ∣ L[i + 1] + 1 ∧ 2 * L[i] ≤ L[i + 1] + 1) →
      607 ∣ L[0]'(List.length_pos_of_ne_nil hL) + 1 →
      ¬ 3967 ∣ L[0]'(List.length_pos_of_ne_nil hL) + 1 →
      ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤ C607)
    (hcap_8191 : ∀ L : List ℕ, (hL : L ≠ []) → (∀ y ∈ L, y ∈ P) →
      (∀ i, (hi : i + 1 < L.length) → L[i] ∣ L[i + 1] + 1 ∧ 2 * L[i] ≤ L[i + 1] + 1) →
      L[0]'(List.length_pos_of_ne_nil hL) = 8191 →
      ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤ C8191) :
    ∏ p ∈ P, ((p : ℚ) + 1) / p ≤
      (C3967 * C607 * ((936600 : ℚ) / 936598) *
      (C8191 * ((131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)) * ((524288 : ℚ) / 524286) *
        ((3 * (2 ^ 30 : ℚ)) / (3 * (2 ^ 30 : ℚ) - 4))) *
      (1000002 / 1000000 : ℚ)) *
      (((3 * (z0 : ℚ)) / (3 * (z0 : ℚ) - 2)) *
        ∏ w ∈ S.erase z0, ((3 * (w : ℚ)) / (3 * (w : ℚ) - 4))) := by
  classical
  have hP_pf : ∀ p ∈ P, p ∈ n.primeFactors := fun p hp => by
    rw [hP_def] at hp; exact (Finset.mem_sdiff.mp hp).1
  have hP_notK0 : ∀ p ∈ P, p ∉ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ) := fun p hp hIn => by
    rw [hP_def] at hp
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_insert_of_mem (Finset.mem_union_left S hIn))
  have hP_ge223 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 223 ≤ r := by
    intro p hp r hrp hr2 hrdvd
    have hrpf : r ∈ n.primeFactors := dvd_n_of_dvd_shift hn (hP_pf p hp) hrp hr2
      (by rw [(hP_prop p hp).2.2.2, pow_one, add_comm]; exact hrdvd)
    have hrnot := mem_K0_dvd_shift_contra hn (hP_pf p hp) hK0 (hP_notK0 p hp) (hP_prop p hp).2.2.2
      r hrp hr2 hrdvd
    by_contra hlt
    have hr2100 : r < 2100 := by omega
    rcases hall2100 r hrp (Nat.dvd_of_mem_primeFactors hrpf) hr2100 with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hr2 rfl
    · exact hrnot (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or])
    · exact hrnot (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
    · exact hrnot (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
    · exact hrnot (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
    · exact hrnot (by simp only [Finset.mem_insert, Finset.mem_singleton, or_true])
    · omega
    · omega
  let cap : ℕ → ℚ := fun s =>
    if 3967 ∣ s + 1 then C3967
    else if 607 ∣ s + 1 then C607
    else if s = 8191 then C8191
    else if s = 131071 then (131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)
    else ((s : ℚ) + 1) / ((s : ℚ) - 1)
  have hforest : ∏ p ∈ P, ((p : ℚ) + 1) / p ≤
      ∏ s ∈ P.filter (fun s => ∀ r ∈ P, ¬ r ∣ s + 1), cap s := by
    refine forest_prod_le_refined
      (fun p hp => ⟨(hP_prop p hp).1, by have := (hP_prop p hp).2.1; omega⟩)
      (fun q hq p₁ hp₁ p₂ hp₂ hd₁ hd₂ =>
        simple_unique_supplier hn (hP_prop q hq).1 (by have := (hP_prop q hq).2.1; omega)
          (hP_prop q hq).2.2.2 (hP_pf p₁ hp₁) (hP_pf p₂ hp₂)
          (by rw [(hP_prop p₁ hp₁).2.2.2, pow_one, add_comm]; exact hd₁)
          (by rw [(hP_prop p₂ hp₂).2.2.2, pow_one, add_comm]; exact hd₂))
      (fun s hs => by
        dsimp only [cap]
        split_ifs
        · exact hC3967_1
        · exact hC607_1
        · exact hC8191_1
        · norm_num
        · have hsq : (5057 : ℚ) ≤ (s : ℚ) := by exact_mod_cast (hP_prop s hs).2.1
          rw [one_le_div (by linarith)]; linarith)
      (fun L hL hmemL hstepL => by
        set x := L[0]'(List.length_pos_of_ne_nil hL)
        dsimp only [cap]
        by_cases h39 : 3967 ∣ x + 1
        · rw [if_pos h39]; exact hcap_3967 L hL hmemL hstepL h39
        · rw [if_neg h39]
          by_cases h60 : 607 ∣ x + 1
          · rw [if_pos h60]; exact hcap_607 L hL hmemL hstepL h60 h39
          · rw [if_neg h60]
            by_cases h81 : x = 8191
            · rw [if_pos h81]; exact hcap_8191 L hL hmemL hstepL h81
            · rw [if_neg h81]
              by_cases h131 : x = 131071
              · rw [if_pos h131]
                have hcr := chain_prod_le_refined hL (c_lb := 4194271) (by norm_num)
                  (fun y hy => by have := (hP_prop y (hmemL y hy)).2.1; omega)
                  (fun i hi => (hstepL i hi).2)
                  (fun h1 => by
                    have hyP := hmemL _ (List.getElem_mem h1)
                    have hd := (hstepL 0 h1).1
                    change x ∣ L[1]'h1 + 1 at hd
                    rw [h131] at hd
                    have hxP : 131071 ∈ P := h131 ▸ hmemL _ (List.getElem_mem (List.length_pos_of_ne_nil hL))
                    have hsqf : ¬ 131071 ^ 2 ∣ L[1]'h1 + 1 := by
                      have := simple_sqf_supplier hn prime_131071 (by norm_num) (hP_prop 131071 hxP).2.2.2 (hP_pf _ hyP)
                      rwa [(hP_prop _ hyP).2.2.2, pow_one, add_comm] at this
                    exact child_lb_131071 (hP_prop _ hyP).1 (by have := (hP_prop _ hyP).2.1; omega)
                      (hP_prop _ hyP).2.2.1 hd hsqf (hP_ge223 _ hyP))
                change ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤ _
                refine hcr.trans_eq ?_
                change (((x : ℚ) + 1) / (x : ℚ)) * ((4194271 + 1) / (4194271 - 1)) = _
                rw [h131]; norm_num
              · rw [if_neg h131]
                exact chain_prod_le hL (fun y hy => by have := (hP_prop y (hmemL y hy)).2.1; omega)
                  (fun i hi => (hstepL i hi).2))
  refine hforest.trans ?_
  set St := P.filter (fun s => ∀ r ∈ P, ¬ r ∣ s + 1)
  have hSt_odd : ∀ s ∈ St, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 →
      r = 223 ∨ r = 607 ∨ r = 3967 ∨ r ∈ S := by
    intro s hs r hrp hr2 hrdvd
    have ⟨hsP, hsNoP⟩ := Finset.mem_filter.mp hs
    have hrpf : r ∈ n.primeFactors := dvd_n_of_dvd_shift hn (hP_pf s hsP) hrp hr2
      (by rw [(hP_prop s hsP).2.2.2, pow_one, add_comm]; exact hrdvd)
    by_cases hrS : r ∈ S
    · exact Or.inr (Or.inr (Or.inr hrS))
    · by_cases hrK0 : r ∈ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ)
      · have hrnot := mem_K0_dvd_shift_contra hn (hP_pf s hsP) hK0 (hP_notK0 s hsP) (hP_prop s hsP).2.2.2
          r hrp hr2 hrdvd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hrK0
        rcases hrK0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hrnot (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or])).elim
        · exact (hrnot (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])).elim
        · exact (hrnot (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])).elim
        · exact (hrnot (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])).elim
        · exact (hrnot (by simp only [Finset.mem_insert, Finset.mem_singleton, or_true])).elim
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · exfalso
        have hrP : r ∈ P := by
          rw [hP_def]
          refine Finset.mem_sdiff.mpr ⟨hrpf, fun hIn => ?_⟩
          rcases Finset.mem_insert.mp hIn with rfl | hU
          · exact hr2 rfl
          · rcases Finset.mem_union.mp hU with hK | hS'
            · exact hrK0 hK
            · exact hrS hS'
        exact hsNoP r hrP hrdvd
  set F3967 := St.filter (fun s => 3967 ∣ s + 1)
  set St1 := St.filter (fun s => ¬ 3967 ∣ s + 1)
  set F607 := St1.filter (fun s => 607 ∣ s + 1)
  set St2 := St1.filter (fun s => ¬ 607 ∣ s + 1)
  set F223 := St2.filter (fun s => 223 ∣ s + 1)
  set St3 := St2.filter (fun s => ¬ 223 ∣ s + 1)
  set Fmers := St3.filter (fun s => ordCompl[2] (s + 1) = 1)
  set St4 := St3.filter (fun s => ordCompl[2] (s + 1) ≠ 1)
  set Fsin := St4.filter (fun s => ordCompl[2] (s + 1) ∈ S)
  set Fmul := St4.filter (fun s => ordCompl[2] (s + 1) ∉ S)
  have hsplit : ∏ s ∈ St, cap s =
      ((∏ s ∈ F3967, cap s) * (∏ s ∈ F607, cap s) * (∏ s ∈ F223, cap s) *
      (∏ s ∈ Fmers, cap s) * (∏ s ∈ Fmul, cap s)) *
      (∏ s ∈ Fsin, cap s) := by
    have h1 := (Finset.prod_filter_mul_prod_filter_not St (fun s => 3967 ∣ s + 1) cap).symm
    have h2 := (Finset.prod_filter_mul_prod_filter_not St1 (fun s => 607 ∣ s + 1) cap).symm
    have h3 := (Finset.prod_filter_mul_prod_filter_not St2 (fun s => 223 ∣ s + 1) cap).symm
    have h4 := (Finset.prod_filter_mul_prod_filter_not St3 (fun s => ordCompl[2] (s + 1) = 1) cap).symm
    have h5 := (Finset.prod_filter_mul_prod_filter_not St4 (fun s => ordCompl[2] (s + 1) ∈ S) cap).symm
    rw [h1, h2, h3, h4, h5]; ring
  rw [hsplit]
  have hB3967 : ∏ s ∈ F3967, cap s ≤ C3967 := by
    refine prod_subsingleton_le hC3967_1 (fun a ha b hb => ?_) (fun s hs => ?_)
    · have ⟨haSt, ha39⟩ := Finset.mem_filter.mp ha
      have ⟨hbSt, hb39⟩ := Finset.mem_filter.mp hb
      have haP := (Finset.mem_filter.mp haSt).1
      have hbP := (Finset.mem_filter.mp hbSt).1
      exact simple_unique_supplier hn prime_3967 (by norm_num)
        (hK0 3967 (by simp only [Finset.mem_insert, Finset.mem_singleton, or_true])).2
        (hP_pf a haP) (hP_pf b hbP)
        (by rw [(hP_prop a haP).2.2.2, pow_one, add_comm]; exact ha39)
        (by rw [(hP_prop b hbP).2.2.2, pow_one, add_comm]; exact hb39)
    · have h39 := (Finset.mem_filter.mp hs).2
      dsimp only [cap]; rw [if_pos h39]
  have hB607 : ∏ s ∈ F607, cap s ≤ C607 := by
    refine prod_subsingleton_le hC607_1 (fun a ha b hb => ?_) (fun s hs => ?_)
    · have ⟨ha1, ha60⟩ := Finset.mem_filter.mp ha
      have ⟨hb1, hb60⟩ := Finset.mem_filter.mp hb
      have haP := (Finset.mem_filter.mp (Finset.mem_filter.mp ha1).1).1
      have hbP := (Finset.mem_filter.mp (Finset.mem_filter.mp hb1).1).1
      exact simple_unique_supplier hn prime_607 (by norm_num)
        (hK0 607 (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])).2
        (hP_pf a haP) (hP_pf b hbP)
        (by rw [(hP_prop a haP).2.2.2, pow_one, add_comm]; exact ha60)
        (by rw [(hP_prop b hbP).2.2.2, pow_one, add_comm]; exact hb60)
    · have ⟨hs1, h60⟩ := Finset.mem_filter.mp hs
      have h39 := (Finset.mem_filter.mp hs1).2
      dsimp only [cap]; rw [if_neg h39, if_pos h60]
  have hB223 : ∏ s ∈ F223, cap s ≤ (936600 : ℚ) / 936598 := by
    refine prod_subsingleton_le (by norm_num) (fun a ha b hb => ?_) (fun s hs => ?_)
    · have ⟨ha2, ha22⟩ := Finset.mem_filter.mp ha
      have ⟨hb2, hb22⟩ := Finset.mem_filter.mp hb
      have haP := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha2).1).1).1
      have hbP := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb2).1).1).1
      exact simple_unique_supplier hn prime_223 (by norm_num)
        (hK0 223 (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])).2
        (hP_pf a haP) (hP_pf b hbP)
        (by rw [(hP_prop a haP).2.2.2, pow_one, add_comm]; exact ha22)
        (by rw [(hP_prop b hbP).2.2.2, pow_one, add_comm]; exact hb22)
    · have ⟨hs2, h22⟩ := Finset.mem_filter.mp hs
      have ⟨hs1, h60⟩ := Finset.mem_filter.mp hs2
      have ⟨hsSt, h39⟩ := Finset.mem_filter.mp hs1
      have hsP := (Finset.mem_filter.mp hsSt).1
      have hsqf223 : ¬ 223 ^ 2 ∣ s + 1 := by
        have := simple_sqf_supplier hn prime_223 (by norm_num)
          (hK0 223 (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])).2 (hP_pf s hsP)
        rwa [(hP_prop s hsP).2.2.2, pow_one, add_comm] at this
      have hs_ge := start_lb_223 (hP_prop s hsP).1 (hP_prop s hsP).2.1 (hP_prop s hsP).2.2.1
        h22 hsqf223 (fun r hrp hr2 hr223 hrdvd => by
          rcases hSt_odd s hsSt r hrp hr2 hrdvd with rfl | rfl | rfl | hrS
          · exact (hr223 rfl).elim
          · exact (h60 hrdvd).elim
          · exact (h39 hrdvd).elim
          · exact (hadm r hrS).1)
      have hne81 : s ≠ 8191 := by omega
      have hne131 : s ≠ 131071 := by omega
      dsimp only [cap]
      rw [if_neg h39, if_neg h60, if_neg hne81, if_neg hne131]
      have hsq : (936599 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs_ge
      exact (cap_anti (by norm_num) hsq).trans_eq (by norm_num)
  have hBmers : ∏ s ∈ Fmers, cap s ≤
      C8191 * ((131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)) * ((524288 : ℚ) / 524286) *
        ((3 * (2 ^ 30 : ℚ)) / (3 * (2 ^ 30 : ℚ) - 4)) := by
    set Fm1 := Fmers.filter (fun s => s = 8191)
    set Fr1 := Fmers.filter (fun s => s ≠ 8191)
    set Fm2 := Fr1.filter (fun s => s = 131071)
    set Fr2 := Fr1.filter (fun s => s ≠ 131071)
    set Fm3 := Fr2.filter (fun s => s = 524287)
    set Fr3 := Fr2.filter (fun s => s ≠ 524287)
    have hmsplit : ∏ s ∈ Fmers, cap s =
        (∏ s ∈ Fm1, cap s) * (∏ s ∈ Fm2, cap s) * (∏ s ∈ Fm3, cap s) * (∏ s ∈ Fr3, cap s) := by
      have a1 := (Finset.prod_filter_mul_prod_filter_not Fmers (fun s => s = 8191) cap).symm
      have a2 := (Finset.prod_filter_mul_prod_filter_not Fr1 (fun s => s = 131071) cap).symm
      have a3 := (Finset.prod_filter_mul_prod_filter_not Fr2 (fun s => s = 524287) cap).symm
      rw [a1, a2, a3]; ring
    rw [hmsplit]
    have hcap_on_Fmers : ∀ s ∈ Fmers, ¬ 3967 ∣ s + 1 ∧ ¬ 607 ∣ s + 1 := fun s hs => by
      have hs3 := (Finset.mem_filter.mp hs).1
      have hs2 := (Finset.mem_filter.mp hs3).1
      have ⟨hs1, h60⟩ := Finset.mem_filter.mp hs2
      exact ⟨(Finset.mem_filter.mp hs1).2, h60⟩
    have hm1 : ∏ s ∈ Fm1, cap s ≤ C8191 := by
      refine prod_subsingleton_le hC8191_1
        (fun a ha b hb => by rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2])
        (fun s hs => by
          have ⟨hsM, h81⟩ := Finset.mem_filter.mp hs
          have ⟨h39, h60⟩ := hcap_on_Fmers s hsM
          dsimp only [cap]; rw [if_neg h39, if_neg h60, if_pos h81])
    have hm2 : ∏ s ∈ Fm2, cap s ≤ (131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ) := by
      refine prod_subsingleton_le (by norm_num)
        (fun a ha b hb => by rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2])
        (fun s hs => by
          have ⟨hsR1, h131⟩ := Finset.mem_filter.mp hs
          have ⟨hsM, hne81⟩ := Finset.mem_filter.mp hsR1
          have ⟨h39, h60⟩ := hcap_on_Fmers s hsM
          dsimp only [cap]; rw [if_neg h39, if_neg h60, if_neg hne81, if_pos h131])
    have hm3 : ∏ s ∈ Fm3, cap s ≤ (524288 : ℚ) / 524286 := by
      refine prod_subsingleton_le (by norm_num)
        (fun a ha b hb => by rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2])
        (fun s hs => by
          have ⟨hsR2, h524⟩ := Finset.mem_filter.mp hs
          have ⟨hsR1, hne131⟩ := Finset.mem_filter.mp hsR2
          have ⟨hsM, hne81⟩ := Finset.mem_filter.mp hsR1
          have ⟨h39, h60⟩ := hcap_on_Fmers s hsM
          dsimp only [cap]; rw [if_neg h39, if_neg h60, if_neg hne81, if_neg hne131, h524]; norm_num)
    have hr3 : ∏ s ∈ Fr3, cap s ≤ (3 * (2 ^ 30 : ℚ)) / (3 * (2 ^ 30 : ℚ) - 4) := by
      have hcongr : ∏ s ∈ Fr3, cap s = ∏ s ∈ Fr3, ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
        refine Finset.prod_congr rfl fun s hs => ?_
        have ⟨hsR2, _⟩ := Finset.mem_filter.mp hs
        have ⟨hsR1, hne131⟩ := Finset.mem_filter.mp hsR2
        have ⟨hsM, hne81⟩ := Finset.mem_filter.mp hsR1
        have ⟨h39, h60⟩ := hcap_on_Fmers s hsM
        dsimp only [cap]; rw [if_neg h39, if_neg h60, if_neg hne81, if_neg hne131]
      rw [hcongr]
      have hfb := factor4_fiber_bound (F := Fr3) (z0 := 2 ^ 30) (by norm_num) (fun s hs => by
        have ⟨hsR2, hne524⟩ := Finset.mem_filter.mp hs
        have ⟨hsR1, hne131⟩ := Finset.mem_filter.mp hsR2
        have ⟨hsM, hne81⟩ := Finset.mem_filter.mp hsR1
        have ⟨hs3, hoc1⟩ := Finset.mem_filter.mp hsM
        have hsP := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hs3).1).1).1).1
        rcases mersenne_cases (hP_prop s hsP).1 (hP_prop s hsP).2.1 (hP_prop s hsP).2.2.1 hoc1 with
          rfl | rfl | rfl | hex
        · exact (hne81 rfl).elim
        · exact (hne131 rfl).elim
        · exact (hne524 rfl).elim
        · exact hex)
      exact hfb.trans_eq (by norm_num)
    have hnn_cap : ∀ T : Finset ℕ, (∀ s ∈ T, s ∈ P) → (0 : ℚ) ≤ ∏ s ∈ T, cap s := fun T hTP =>
      Finset.prod_nonneg (fun s hs => by
        dsimp only [cap]; split_ifs
        · linarith
        · linarith
        · linarith
        · norm_num
        · have hsq : (5057 : ℚ) ≤ (s : ℚ) := by exact_mod_cast (hP_prop s (hTP s hs)).2.1
          have : (0 : ℚ) < (s : ℚ) - 1 := by linarith
          positivity)
    have hFr_P : ∀ s ∈ Fmers, s ∈ P := fun s hs =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1).1).1).1
    have hnn2 := hnn_cap Fm2 (fun s hs => hFr_P s (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1)
    have hnn3 := hnn_cap Fm3 (fun s hs => hFr_P s (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1).1)
    have hnn4 := hnn_cap Fr3 (fun s hs => hFr_P s (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1).1)
    have hm12 := mul_le_mul hm1 hm2 hnn2 (by linarith)
    have hm123 := mul_le_mul hm12 hm3 hnn3 (by positivity)
    exact mul_le_mul hm123 hr3 hnn4 (by positivity)
  have hcap_St4 : ∀ s ∈ St4, cap s = ((s : ℚ) + 1) / ((s : ℚ) - 1) := fun s hs => by
    have ⟨hs3, hoc1⟩ := Finset.mem_filter.mp hs
    have ⟨hs2, _⟩ := Finset.mem_filter.mp hs3
    have ⟨hs1, h60⟩ := Finset.mem_filter.mp hs2
    have ⟨_, h39⟩ := Finset.mem_filter.mp hs1
    have hne81 : s ≠ 8191 := by
      intro h; rw [h] at hoc1
      exact hoc1 (by simpa using ordCompl2_two_pow 13)
    have hne131 : s ≠ 131071 := by
      intro h; rw [h] at hoc1
      exact hoc1 (by simpa using ordCompl2_two_pow 17)
    dsimp only [cap]; rw [if_neg h39, if_neg h60, if_neg hne81, if_neg hne131]
  have hBmul : ∏ s ∈ Fmul, cap s ≤ (1000002 / 1000000 : ℚ) := by
    rw [Finset.prod_congr rfl (fun s hs => hcap_St4 s (Finset.mem_filter.mp hs).1)]
    refine higher_S_bound_any ⟨z0, hz0S⟩
      (fun w hw => ⟨((hS w).mp hw).1, (hadm w hw).1⟩) hadm hprod (fun s hs => ?_)
    have ⟨hs4, hnotS⟩ := Finset.mem_filter.mp hs
    have ⟨hs3, hne1⟩ := Finset.mem_filter.mp hs4
    have ⟨hs2, h22⟩ := Finset.mem_filter.mp hs3
    have ⟨hs1, h60⟩ := Finset.mem_filter.mp hs2
    have ⟨hsSt, h39⟩ := Finset.mem_filter.mp hs1
    have hsP := (Finset.mem_filter.mp hsSt).1
    refine ⟨(hP_prop s hsP).1, by have := (hP_prop s hsP).2.1; omega, ?_, hne1, ?_⟩
    · intro r hrp hr2 hrdvd
      rcases hSt_odd s hsSt r hrp hr2 hrdvd with rfl | rfl | rfl | hrS
      · exact (h22 hrdvd).elim
      · exact (h60 hrdvd).elim
      · exact (h39 hrdvd).elim
      · exact hrS
    · intro w hwS heq
      exact hnotS (heq ▸ hwS)
  have hBsin : ∏ s ∈ Fsin, cap s ≤
      ((3 * (z0 : ℚ)) / (3 * (z0 : ℚ) - 2)) *
      ∏ w ∈ S.erase z0, ((3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) := by
    rw [Finset.prod_congr rfl (fun s hs => hcap_St4 s (Finset.mem_filter.mp hs).1)]
    refine single_S_fiber_bound_all hz0S hz0m2
      (fun w hw => ⟨((hS w).mp hw).1, (hadm w hw).1⟩)
      (fun p hp => ⟨(hP_prop p hp).1, (hP_prop p hp).2.1, (hP_prop p hp).2.2.1⟩)
      (fun s hs => ?_)
    have ⟨hs4, hinS⟩ := Finset.mem_filter.mp hs
    have hsP := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hs4).1).1).1).1).1
    exact ⟨hsP, ordCompl[2] (s + 1), hinS, rfl⟩
  have hcap_nn : ∀ T : Finset ℕ, (∀ s ∈ T, s ∈ P) → (0 : ℚ) ≤ ∏ s ∈ T, cap s := fun T hTP =>
    Finset.prod_nonneg (fun s hs => by
      dsimp only [cap]; split_ifs
      · linarith
      · linarith
      · linarith
      · norm_num
      · have hsq : (5057 : ℚ) ≤ (s : ℚ) := by exact_mod_cast (hP_prop s (hTP s hs)).2.1
        have : (0 : ℚ) < (s : ℚ) - 1 := by linarith
        positivity)
  have hP_St : ∀ s ∈ St, s ∈ P := fun s hs => (Finset.mem_filter.mp hs).1
  have hP1 : ∀ s ∈ St1, s ∈ P := fun s hs => hP_St s (Finset.mem_filter.mp hs).1
  have hP2 : ∀ s ∈ St2, s ∈ P := fun s hs => hP1 s (Finset.mem_filter.mp hs).1
  have hP3 : ∀ s ∈ St3, s ∈ P := fun s hs => hP2 s (Finset.mem_filter.mp hs).1
  have hP4 : ∀ s ∈ St4, s ∈ P := fun s hs => hP3 s (Finset.mem_filter.mp hs).1
  have n607 := hcap_nn F607 (fun s hs => hP1 s (Finset.mem_filter.mp hs).1)
  have n223 := hcap_nn F223 (fun s hs => hP2 s (Finset.mem_filter.mp hs).1)
  have nmers := hcap_nn Fmers (fun s hs => hP3 s (Finset.mem_filter.mp hs).1)
  have nmul := hcap_nn Fmul (fun s hs => hP4 s (Finset.mem_filter.mp hs).1)
  have nsin := hcap_nn Fsin (fun s hs => hP4 s (Finset.mem_filter.mp hs).1)
  have p1 := mul_le_mul hB3967 hB607 n607 (by linarith)
  have p2 := mul_le_mul p1 hB223 n223 (by positivity)
  have p3 := mul_le_mul p2 hBmers nmers (by positivity)
  have p4 := mul_le_mul p3 hBmul nmul (by positivity)
  exact mul_le_mul p4 hBsin nsin (by positivity)


/- ### 11. Chain-cap builders and core reduction logic -/

private lemma chain_cap_7933 {n : ℕ} {P : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hK0 : ∀ q ∈ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ),
      q ∈ n.primeFactors ∧ n.factorization q = 1)
    (hP_pf : ∀ p ∈ P, p ∈ n.primeFactors)
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 5057 ≤ p ∧ p % 3 = 1 ∧ n.factorization p = 1)
    (hP_ge223 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 223 ≤ r)
    (hall2100 : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (h79 : 7933 ∈ P)
    (L : List ℕ) (hL : L ≠ []) (hmemL : ∀ y ∈ L, y ∈ P)
    (hstepL : ∀ i, (hi : i + 1 < L.length) → L[i] ∣ L[i + 1] + 1 ∧ 2 * L[i] ≤ L[i + 1] + 1)
    (h39 : 3967 ∣ L[0]'(List.length_pos_of_ne_nil hL) + 1) :
    ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤
      (7934 / 7933 : ℚ) * (63464 / 63463 : ℚ) * (28304498 / 28304496 : ℚ) := by
  have hxP := hmemL _ (List.getElem_mem (List.length_pos_of_ne_nil hL))
  have hx79 : L[0]'(List.length_pos_of_ne_nil hL) = 7933 :=
    simple_unique_supplier hn prime_3967 (by decide) (hK0 3967 (by decide)).2
      (hP_pf _ hxP) (hP_pf 7933 h79)
      (by rw [(hP_prop _ hxP).2.2.2, pow_one, add_comm]; exact h39)
      (by rw [(hP_prop 7933 h79).2.2.2, pow_one]; norm_num)
  have hge3 : ∀ y ∈ L, 3 ≤ y := fun y hy => by have := (hP_prop y (hmemL y hy)).2.1; omega
  have hsplit := chain_head_split hL hge3 (fun i hi => (hstepL i hi).2)
    (B := (63464 / 63463 : ℚ) * (28304498 / 28304496 : ℚ)) (by norm_num) (fun x y rest' hEq => by
      have h1 : 1 < L.length := by rw [hEq]; simp
      have hy_eq : L[1]'h1 = y := by simp [hEq]
      have hyP : y ∈ P := hy_eq ▸ hmemL _ (List.getElem_mem h1)
      have hd79 : 7933 ∣ y + 1 := by
        have hd := (hstepL 0 h1).1
        rw [hx79, hy_eq] at hd; exact hd
      have hsqf79 : ¬ 7933 ^ 2 ∣ y + 1 := by
        have := simple_sqf_supplier hn prime_7933 (by decide) (hP_prop 7933 h79).2.2.2 (hP_pf y hyP)
        rwa [(hP_prop y hyP).2.2.2, pow_one, add_comm] at this
      have hsqf223 : ¬ 223 ^ 2 ∣ y + 1 := by
        have := simple_sqf_supplier hn prime_223 (by decide) (hK0 223 (by decide)).2 (hP_pf y hyP)
        rwa [(hP_prop y hyP).2.2.2, pow_one, add_comm] at this
      have hother_y : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ y + 1 → r = 223 ∨ 607 ≤ r := by
        intro r hrp hr2 hrdvd
        have hr223 := hP_ge223 y hyP r hrp hr2 hrdvd
        by_contra hnot
        push Not at hnot
        have hrpf := dvd_n_of_dvd_shift hn (hP_pf y hyP) hrp hr2
          (by rw [(hP_prop y hyP).2.2.2, pow_one, add_comm]; exact hrdvd)
        rcases hall2100 r hrp (Nat.dvd_of_mem_primeFactors hrpf) (by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      have hR_ge3 : ∀ u ∈ y :: rest', 3 ≤ u := fun u hu => hge3 u (by rw [hEq]; exact List.mem_cons_of_mem x hu)
      have hR_step : ∀ i, (hi : i + 1 < (y :: rest').length) →
          (y :: rest')[i] ∣ (y :: rest')[i + 1] + 1 ∧ 2 * (y :: rest')[i] ≤ (y :: rest')[i + 1] + 1 := by
        intro i hi
        have hi' : (i + 1) + 1 < L.length := by rw [hEq]; simp at hi ⊢; omega
        have := hstepL (i + 1) hi'
        simpa [hEq] using this
      rcases child_lb_7933 (hP_prop y hyP).1 (by have := (hP_prop y hyP).2.1; omega)
          (hP_prop y hyP).2.2.1 hd79 hsqf79 hsqf223 hother_y with hy63 | hy101 | hybig
      · subst hy63
        have hcr := chain_prod_le_refined (L := 63463 :: rest') (by simp) (c_lb := 28304497) (by norm_num)
          hR_ge3 (fun i hi => (hR_step i hi).2) (fun h2 => by
            have hzP : (63463 :: rest')[1]'h2 ∈ P := hmemL _ (by rw [hEq]; exact List.mem_cons_of_mem x (List.getElem_mem h2))
            have hd := (hR_step 0 h2).1
            simp only [List.getElem_cons_zero] at hd
            have hsqf63 : ¬ 63463 ^ 2 ∣ (63463 :: rest')[1]'h2 + 1 := by
              have := simple_sqf_supplier hn prime_63463 (by decide) (hP_prop 63463 hyP).2.2.2 (hP_pf _ hzP)
              rwa [(hP_prop _ hzP).2.2.2, pow_one, add_comm] at this
            exact child_lb_63463 (hP_prop _ hzP).1 (by have := (hP_prop _ hzP).2.1; omega)
              (hP_prop _ hzP).2.2.1 hd hsqf63 (hP_ge223 _ hzP))
        simp only [List.getElem_cons_zero] at hcr
        refine hcr.trans_eq ?_; norm_num
      · subst hy101
        have hcr := chain_prod_le_refined (L := 1015423 :: rest') (by simp) (c_lb := 8123383) (by norm_num)
          hR_ge3 (fun i hi => (hR_step i hi).2) (fun h2 => by
            have hzP : (1015423 :: rest')[1]'h2 ∈ P := hmemL _ (by rw [hEq]; exact List.mem_cons_of_mem x (List.getElem_mem h2))
            have hd := (hR_step 0 h2).1
            simp only [List.getElem_cons_zero] at hd
            have hp101 : Nat.Prime 1015423 := (hP_prop 1015423 hyP).1
            have hsqf101 : ¬ 1015423 ^ 2 ∣ (1015423 :: rest')[1]'h2 + 1 := by
              have := simple_sqf_supplier hn hp101 (by decide) (hP_prop 1015423 hyP).2.2.2 (hP_pf _ hzP)
              rwa [(hP_prop _ hzP).2.2.2, pow_one, add_comm] at this
            exact child_lb_1015423 hp101 (hP_prop _ hzP).1 (by have := (hP_prop _ hzP).2.1; omega)
              (hP_prop _ hzP).2.2.1 hd hsqf101 (hP_ge223 _ hzP))
        simp only [List.getElem_cons_zero] at hcr
        refine hcr.trans ?_; norm_num
      · have hcp := chain_prod_le (L := y :: rest') (by simp) hR_ge3 (fun i hi => (hR_step i hi).2)
        simp only [List.getElem_cons_zero] at hcp
        have hyq : (9630661 : ℚ) ≤ (y : ℚ) := by exact_mod_cast hybig
        exact (hcp.trans (cap_anti (by norm_num) hyq)).trans (by norm_num))
  rw [hx79] at hsplit
  refine hsplit.trans_eq ?_; norm_num

private lemma chain_cap_3967_no79 {n : ℕ} {P : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hK0 : ∀ q ∈ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ),
      q ∈ n.primeFactors ∧ n.factorization q = 1)
    (hP_pf : ∀ p ∈ P, p ∈ n.primeFactors)
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 5057 ≤ p ∧ p % 3 = 1 ∧ n.factorization p = 1)
    (hP_ge223 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 223 ≤ r)
    (hno79 : 7933 ∉ P)
    (L : List ℕ) (hL : L ≠ []) (hmemL : ∀ y ∈ L, y ∈ P)
    (hstepL : ∀ i, (hi : i + 1 < L.length) → L[i] ∣ L[i + 1] + 1 ∧ 2 * L[i] ≤ L[i + 1] + 1)
    (h39 : 3967 ∣ L[0]'(List.length_pos_of_ne_nil hL) + 1) :
    ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤
      (126944 / 126943 : ℚ) * (16248704 / 16248702 : ℚ) := by
  set x := L[0]'(List.length_pos_of_ne_nil hL)
  have hxP := hmemL _ (List.getElem_mem (List.length_pos_of_ne_nil hL))
  have hne79 : x ≠ 7933 := fun h => hno79 (h ▸ hxP)
  have hsqf39 : ¬ 3967 ^ 2 ∣ x + 1 := by
    have := simple_sqf_supplier hn prime_3967 (by decide) (hK0 3967 (by decide)).2 (hP_pf x hxP)
    rwa [(hP_prop x hxP).2.2.2, pow_one, add_comm] at this
  have hge3 : ∀ y ∈ L, 3 ≤ y := fun y hy => by have := (hP_prop y (hmemL y hy)).2.1; omega
  rcases start_lb_3967_no79 (hP_prop x hxP).1 (by have := (hP_prop x hxP).2.1; omega)
      (hP_prop x hxP).2.2.1 hne79 h39 hsqf39 (hP_ge223 x hxP) with hx126 | hxbig
  · have hcr := chain_prod_le_refined hL (c_lb := 16248703) (by norm_num) hge3
      (fun i hi => (hstepL i hi).2) (fun h1 => by
        have hyP := hmemL _ (List.getElem_mem h1)
        have hd := (hstepL 0 h1).1
        change x ∣ L[1]'h1 + 1 at hd
        rw [hx126] at hd
        have hsqf126 : ¬ 126943 ^ 2 ∣ L[1]'h1 + 1 := by
          have := simple_sqf_supplier hn prime_126943 (by decide) (hP_prop 126943 (hx126 ▸ hxP)).2.2.2 (hP_pf _ hyP)
          rwa [(hP_prop _ hyP).2.2.2, pow_one, add_comm] at this
        exact child_lb_126943 (hP_prop _ hyP).1 (by have := (hP_prop _ hyP).2.1; omega)
          (hP_prop _ hyP).2.2.1 hd hsqf126 (hP_ge223 _ hyP))
    refine hcr.trans_eq ?_
    change (((x : ℚ) + 1) / (x : ℚ)) * ((16248703 + 1) / (16248703 - 1)) = _
    rw [hx126]; norm_num
  · have hcp := chain_prod_le hL hge3 (fun i hi => (hstepL i hi).2)
    have hxq : (1769281 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hxbig
    exact (hcp.trans (cap_anti (by norm_num) hxq)).trans (by norm_num)

private lemma chain_cap_607_any {n : ℕ} {P : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hK0 : ∀ q ∈ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ),
      q ∈ n.primeFactors ∧ n.factorization q = 1)
    (hP_pf : ∀ p ∈ P, p ∈ n.primeFactors)
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 5057 ≤ p ∧ p % 3 = 1 ∧ n.factorization p = 1)
    (hP_ge223 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 223 ≤ r)
    (hall2100 : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (L : List ℕ) (hL : L ≠ []) (hmemL : ∀ y ∈ L, y ∈ P)
    (hstepL : ∀ i, (hi : i + 1 < L.length) → L[i] ∣ L[i + 1] + 1 ∧ 2 * L[i] ≤ L[i + 1] + 1)
    (h60 : 607 ∣ L[0]'(List.length_pos_of_ne_nil hL) + 1) :
    ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤
      (19424 / 19423 : ℚ) * (155384 / 155383 : ℚ) * (69300818 / 69300816 : ℚ) := by
  set x := L[0]'(List.length_pos_of_ne_nil hL)
  have hxP := hmemL _ (List.getElem_mem (List.length_pos_of_ne_nil hL))
  have hge3 : ∀ y ∈ L, 3 ≤ y := fun y hy => by have := (hP_prop y (hmemL y hy)).2.1; omega
  by_cases hx19 : x = 19423
  · have hsplit := chain_head_split hL hge3 (fun i hi => (hstepL i hi).2)
      (B := (155384 / 155383 : ℚ) * (69300818 / 69300816 : ℚ)) (by norm_num) (fun x' y rest' hEq => by
        have h1 : 1 < L.length := by rw [hEq]; simp
        have hy_eq : L[1]'h1 = y := by simp [hEq]
        have hyP : y ∈ P := hy_eq ▸ hmemL _ (List.getElem_mem h1)
        have hd19 : 19423 ∣ y + 1 := by
          have hd := (hstepL 0 h1).1
          change x ∣ L[1]'h1 + 1 at hd
          rw [hx19, hy_eq] at hd; exact hd
        have hsqf19 : ¬ 19423 ^ 2 ∣ y + 1 := by
          have := simple_sqf_supplier hn prime_19423 (by decide) (hP_prop 19423 (hx19 ▸ hxP)).2.2.2 (hP_pf y hyP)
          rwa [(hP_prop y hyP).2.2.2, pow_one, add_comm] at this
        have hR_ge3 : ∀ u ∈ y :: rest', 3 ≤ u := fun u hu => hge3 u (by rw [hEq]; exact List.mem_cons_of_mem x' hu)
        have hR_step : ∀ i, (hi : i + 1 < (y :: rest').length) →
            (y :: rest')[i] ∣ (y :: rest')[i + 1] + 1 ∧ 2 * (y :: rest')[i] ≤ (y :: rest')[i + 1] + 1 := by
          intro i hi
          have hi' : (i + 1) + 1 < L.length := by rw [hEq]; simp at hi ⊢; omega
          have := hstepL (i + 1) hi'
          simpa [hEq] using this
        rcases child_lb_19423 (hP_prop y hyP).1 (by have := (hP_prop y hyP).2.1; omega)
            (hP_prop y hyP).2.2.1 hd19 hsqf19 (hP_ge223 y hyP) with hy155 | hybig
        · subst hy155
          have hcr := chain_prod_le_refined (L := 155383 :: rest') (by simp) (c_lb := 69300817) (by norm_num)
            hR_ge3 (fun i hi => (hR_step i hi).2) (fun h2 => by
              have hzP : (155383 :: rest')[1]'h2 ∈ P := hmemL _ (by rw [hEq]; exact List.mem_cons_of_mem x' (List.getElem_mem h2))
              have hd := (hR_step 0 h2).1
              simp only [List.getElem_cons_zero] at hd
              have hsqf155 : ¬ 155383 ^ 2 ∣ (155383 :: rest')[1]'h2 + 1 := by
                have := simple_sqf_supplier hn prime_155383 (by decide) (hP_prop 155383 hyP).2.2.2 (hP_pf _ hzP)
                rwa [(hP_prop _ hzP).2.2.2, pow_one, add_comm] at this
              exact child_lb_155383 (hP_prop _ hzP).1 (by have := (hP_prop _ hzP).2.1; omega)
                (hP_prop _ hzP).2.2.1 hd hsqf155 (hP_ge223 _ hzP))
          simp only [List.getElem_cons_zero] at hcr
          refine hcr.trans_eq ?_; norm_num
        · have hcp := chain_prod_le (L := y :: rest') (by simp) hR_ge3 (fun i hi => (hR_step i hi).2)
          simp only [List.getElem_cons_zero] at hcp
          have hyq : (8662657 : ℚ) ≤ (y : ℚ) := by exact_mod_cast hybig
          exact (hcp.trans (cap_anti (by norm_num) hyq)).trans (by norm_num))
    change ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤ _
    refine hsplit.trans_eq ?_
    change (((x : ℚ) + 1) / (x : ℚ)) * _ = _
    rw [hx19]; norm_num
  · have hsqf607 : ¬ 607 ^ 2 ∣ x + 1 := by
      have := simple_sqf_supplier hn prime_607 (by decide) (hK0 607 (by decide)).2 (hP_pf x hxP)
      rwa [(hP_prop x hxP).2.2.2, pow_one, add_comm] at this
    have hsqf223 : ¬ 223 ^ 2 ∣ x + 1 := by
      have := simple_sqf_supplier hn prime_223 (by decide) (hK0 223 (by decide)).2 (hP_pf x hxP)
      rwa [(hP_prop x hxP).2.2.2, pow_one, add_comm] at this
    have hx_ge := start_lb_607_no19 (hP_prop x hxP).1 (hP_prop x hxP).2.1 (hP_prop x hxP).2.2.1
      hx19 h60 hsqf607 hsqf223 (fun r hrp hr2 hr607 hrdvd => by
        by_cases hr2100 : 2100 ≤ r
        · exact Or.inr hr2100
        · have hr223 := hP_ge223 x hxP r hrp hr2 hrdvd
          have hrpf := dvd_n_of_dvd_shift hn (hP_pf x hxP) hrp hr2
            (by rw [(hP_prop x hxP).2.2.2, pow_one, add_comm]; exact hrdvd)
          rcases hall2100 r hrp (Nat.dvd_of_mem_primeFactors hrpf) (by omega) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · exact Or.inl rfl
          · exact (hr607 rfl).elim)
    have hcp := chain_prod_le hL hge3 (fun i hi => (hstepL i hi).2)
    have hxq : (2549399 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx_ge
    exact (hcp.trans (cap_anti (by norm_num) hxq)).trans (by norm_num)

private lemma chain_cap_607_no19 {n : ℕ} {P : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hK0 : ∀ q ∈ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ),
      q ∈ n.primeFactors ∧ n.factorization q = 1)
    (hP_pf : ∀ p ∈ P, p ∈ n.primeFactors)
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 5057 ≤ p ∧ p % 3 = 1 ∧ n.factorization p = 1)
    (hP_ge223 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 223 ≤ r)
    (hall2100 : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hno19 : 19423 ∉ P)
    (L : List ℕ) (hL : L ≠ []) (hmemL : ∀ y ∈ L, y ∈ P)
    (hstepL : ∀ i, (hi : i + 1 < L.length) → L[i] ∣ L[i + 1] + 1 ∧ 2 * L[i] ≤ L[i + 1] + 1)
    (h60 : 607 ∣ L[0]'(List.length_pos_of_ne_nil hL) + 1)
    (_hno39 : ¬ 3967 ∣ L[0]'(List.length_pos_of_ne_nil hL) + 1) :
    ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤ (2549400 : ℚ) / 2549398 := by
  set x := L[0]'(List.length_pos_of_ne_nil hL)
  have hxP := hmemL _ (List.getElem_mem (List.length_pos_of_ne_nil hL))
  have hne19 : x ≠ 19423 := fun h => hno19 (h ▸ hxP)
  have hsqf607 : ¬ 607 ^ 2 ∣ x + 1 := by
    have := simple_sqf_supplier hn prime_607 (by decide) (hK0 607 (by decide)).2 (hP_pf x hxP)
    rwa [(hP_prop x hxP).2.2.2, pow_one, add_comm] at this
  have hsqf223 : ¬ 223 ^ 2 ∣ x + 1 := by
    have := simple_sqf_supplier hn prime_223 (by decide) (hK0 223 (by decide)).2 (hP_pf x hxP)
    rwa [(hP_prop x hxP).2.2.2, pow_one, add_comm] at this
  have hx_ge := start_lb_607_no19 (hP_prop x hxP).1 (hP_prop x hxP).2.1 (hP_prop x hxP).2.2.1
    hne19 h60 hsqf607 hsqf223 (fun r hrp hr2 hr607 hrdvd => by
      by_cases hr2100 : 2100 ≤ r
      · exact Or.inr hr2100
      · have hr223 := hP_ge223 x hxP r hrp hr2 hrdvd
        have hrpf := dvd_n_of_dvd_shift hn (hP_pf x hxP) hrp hr2
          (by rw [(hP_prop x hxP).2.2.2, pow_one, add_comm]; exact hrdvd)
        rcases hall2100 r hrp (Nat.dvd_of_mem_primeFactors hrpf) (by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
  have hge3 : ∀ y ∈ L, 3 ≤ y := fun y hy => by have := (hP_prop y (hmemL y hy)).2.1; omega
  have hcp := chain_prod_le hL hge3 (fun i hi => (hstepL i hi).2)
  have hxq : (2549399 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx_ge
  exact (hcp.trans (cap_anti (by norm_num) hxq)).trans_eq (by norm_num)

private lemma chain_cap_8191_no16 {n : ℕ} {P : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hP_pf : ∀ p ∈ P, p ∈ n.primeFactors)
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 5057 ≤ p ∧ p % 3 = 1 ∧ n.factorization p = 1)
    (hP_ge223 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 223 ≤ r)
    (hno16 : 16381 ∉ P)
    (L : List ℕ) (hL : L ≠ []) (hmemL : ∀ y ∈ L, y ∈ P)
    (hstepL : ∀ i, (hi : i + 1 < L.length) → L[i] ∣ L[i + 1] + 1 ∧ 2 * L[i] ≤ L[i + 1] + 1)
    (h81 : L[0]'(List.length_pos_of_ne_nil hL) = 8191) :
    ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤
      (8192 / 8191 : ℚ) * (262112 / 262110 : ℚ) := by
  have hge3 : ∀ y ∈ L, 3 ≤ y := fun y hy => by have := (hP_prop y (hmemL y hy)).2.1; omega
  have h81P : 8191 ∈ P := h81 ▸ hmemL _ (List.getElem_mem (List.length_pos_of_ne_nil hL))
  have hcr := chain_prod_le_refined hL (c_lb := 262111) (by norm_num) hge3
    (fun i hi => (hstepL i hi).2) (fun h1 => by
      have hyP := hmemL _ (List.getElem_mem h1)
      have hd := (hstepL 0 h1).1
      rw [h81] at hd
      have hne16 : L[1]'h1 ≠ 16381 := fun h => hno16 (h ▸ hyP)
      have hsqf81 : ¬ 8191 ^ 2 ∣ L[1]'h1 + 1 := by
        have := simple_sqf_supplier hn prime_8191 (by decide) (hP_prop 8191 h81P).2.2.2 (hP_pf _ hyP)
        rwa [(hP_prop _ hyP).2.2.2, pow_one, add_comm] at this
      exact child_lb_8191_no16 (hP_prop _ hyP).1 (by have := (hP_prop _ hyP).2.1; omega)
        (hP_prop _ hyP).2.2.1 hne16 hd hsqf81 (hP_ge223 _ hyP))
  rw [h81] at hcr
  refine hcr.trans_eq ?_; norm_num


private lemma simple_floor_1 {P : Finset ℕ} {p1 lb : ℕ}
    (hP_lt : ∏ p ∈ P, ((p : ℚ) + 1) / p < (536977087 / 536870912 : ℚ))
    (hp1 : p1 ∈ P)
    (hP_pos : ∀ p ∈ P, 1 ≤ p)
    (hnum : (536977087 / 536870912 : ℚ) ≤ (((p1 : ℚ) + 1) / (p1 : ℚ)) * ((lb : ℚ) / ((lb : ℚ) - 1)))
    (hlb2 : 2 ≤ lb) :
    ∀ q ∈ P, q ≠ p1 → lb ≤ q := by
  intro q hq hqne
  have hsub : ({p1, q} : Finset ℕ) ⊆ P := Finset.insert_subset hp1 (Finset.singleton_subset_iff.mpr hq)
  have h1 := prod_le_prod_of_subset_ge_one (f := fun p : ℕ => ((p : ℚ) + 1) / (p : ℚ)) hsub (fun p hp => by
    have : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hP_pos p hp
    rw [one_le_div (by linarith)]; linarith)
  rw [Finset.prod_pair hqne.symm] at h1
  have hlt := lt_of_le_of_lt h1 hP_lt
  by_contra hqlt
  have hqle : (q : ℚ) ≤ (lb : ℚ) - 1 := by
    have : q + 1 ≤ lb := by omega
    have hcast : ((q + 1 : ℕ) : ℚ) ≤ (lb : ℚ) := by exact_mod_cast this
    push_cast at hcast; linarith
  have hqpos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (hP_pos q hq)
  have hmono : ((lb : ℚ) / ((lb : ℚ) - 1)) ≤ ((q : ℚ) + 1) / (q : ℚ) := by
    have hlbq : (2 : ℚ) ≤ (lb : ℚ) := by exact_mod_cast hlb2
    rw [div_le_div_iff₀ (by linarith) hqpos]
    nlinarith
  have hp1nn : (0 : ℚ) ≤ ((p1 : ℚ) + 1) / (p1 : ℚ) := by
    have : (1 : ℚ) ≤ (p1 : ℚ) := by exact_mod_cast hP_pos p1 hp1
    positivity
  have := mul_le_mul_of_nonneg_left hmono hp1nn
  linarith

private lemma simple_floor_2 {P : Finset ℕ} {p1 p2 lb : ℕ}
    (hP_lt : ∏ p ∈ P, ((p : ℚ) + 1) / p < (536977087 / 536870912 : ℚ))
    (hp1 : p1 ∈ P) (hp2 : p2 ∈ P) (hne12 : p1 ≠ p2)
    (hP_pos : ∀ p ∈ P, 1 ≤ p)
    (hnum : (536977087 / 536870912 : ℚ) ≤
      (((p1 : ℚ) + 1) / (p1 : ℚ)) * (((p2 : ℚ) + 1) / (p2 : ℚ)) * ((lb : ℚ) / ((lb : ℚ) - 1)))
    (hlb2 : 2 ≤ lb) :
    ∀ q ∈ P, q ≠ p1 → q ≠ p2 → lb ≤ q := by
  intro q hq hq1 hq2
  have hsub : ({p1, p2, q} : Finset ℕ) ⊆ P :=
    Finset.insert_subset hp1 (Finset.insert_subset hp2 (Finset.singleton_subset_iff.mpr hq))
  have h1 := prod_le_prod_of_subset_ge_one (f := fun p : ℕ => ((p : ℚ) + 1) / (p : ℚ)) hsub (fun p hp => by
    have : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hP_pos p hp
    rw [one_le_div (by linarith)]; linarith)
  have hnot1 : p1 ∉ ({p2, q} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne12, hq1.symm⟩
  rw [Finset.prod_insert hnot1, Finset.prod_pair hq2.symm, ← mul_assoc] at h1
  have hlt := lt_of_le_of_lt h1 hP_lt
  by_contra hqlt
  have hqle : (q : ℚ) ≤ (lb : ℚ) - 1 := by
    have : q + 1 ≤ lb := by omega
    have hcast : ((q + 1 : ℕ) : ℚ) ≤ (lb : ℚ) := by exact_mod_cast this
    push_cast at hcast; linarith
  have hqpos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (hP_pos q hq)
  have hmono : ((lb : ℚ) / ((lb : ℚ) - 1)) ≤ ((q : ℚ) + 1) / (q : ℚ) := by
    have hlbq : (2 : ℚ) ≤ (lb : ℚ) := by exact_mod_cast hlb2
    rw [div_le_div_iff₀ (by linarith) hqpos]
    nlinarith
  have h12nn : (0 : ℚ) ≤ (((p1 : ℚ) + 1) / (p1 : ℚ)) * (((p2 : ℚ) + 1) / (p2 : ℚ)) := by
    have : (1 : ℚ) ≤ (p1 : ℚ) := by exact_mod_cast hP_pos p1 hp1
    have : (1 : ℚ) ≤ (p2 : ℚ) := by exact_mod_cast hP_pos p2 hp2
    positivity
  have := mul_le_mul_of_nonneg_left hmono h12nn
  linarith

private lemma prod_four_exceeds_gap {P : Finset ℕ}
    (hP_lt : ∏ p ∈ P, ((p : ℚ) + 1) / p < (536977087 / 536870912 : ℚ))
    (hP_pos : ∀ p ∈ P, 1 ≤ p)
    (h79 : 7933 ∈ P) (h19 : 19423 ∈ P) (h63 : 63463 ∈ P) (h155 : 155383 ∈ P) : False := by
  have hsub : ({7933, 19423, 63463, 155383} : Finset ℕ) ⊆ P :=
    Finset.insert_subset h79 (Finset.insert_subset h19
      (Finset.insert_subset h63 (Finset.singleton_subset_iff.mpr h155)))
  have h1 := prod_le_prod_of_subset_ge_one (f := fun p : ℕ => ((p : ℚ) + 1) / (p : ℚ)) hsub (fun p hp => by
    have : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hP_pos p hp
    rw [one_le_div (by linarith)]; linarith)
  have hval : ∏ p ∈ ({7933, 19423, 63463, 155383} : Finset ℕ), ((p : ℚ) + 1) / p >
      (536977087 / 536870912 : ℚ) := by norm_num
  linarith


private lemma dvd_v1_of_mem_P {n : ℕ} {S P : Finset ℕ}
    (hP_def : P = n.primeFactors \ insert 2 ({3, 5, 7, 19, 31, 223, 607, 3967} ∪ S))
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 5057 ≤ p ∧ p % 3 = 1 ∧ n.factorization p = 1)
    {q : ℕ} (hqP : q ∈ P) : q ∣ n ∧ n.factorization q = 1 :=
  ⟨Nat.dvd_of_mem_primeFactors (by rw [hP_def] at hqP; exact (Finset.mem_sdiff.mp hqP).1),
   (hP_prop q hqP).2.2.2⟩

private lemma r1h1_setup {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm : ∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z)
    (h3n : 3 ∣ n) (h5n : 5 ∣ n) (h7n : 7 ∣ n) (h19n : 19 ∣ n)
    (h31n : 31 ∣ n) (h223n : 223 ∣ n) (h607n : 607 ∣ n) (h3967n : 3967 ∣ n)
    (hf3967 : n.factorization 3967 = 1)
    (hcut : ∀ q : ℕ, q.Prime → n.factorization q = 1 →
      q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ) → 5057 ≤ q)
    (hmod2 : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n →
      q ∈ S ∧ Even (n.factorization q)) :
    (∀ q ∈ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ),
      q ∈ n.primeFactors ∧ n.factorization q = 1) ∧
    (∀ p ∈ n.primeFactors \ insert 2 ({3, 5, 7, 19, 31, 223, 607, 3967} ∪ S),
      p.Prime ∧ 5057 ≤ p ∧ p % 3 = 1 ∧ n.factorization p = 1) := by
  have hpos := hn.2
  have hv1_lt : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ n → q < 2100 →
      q ∈ n.primeFactors ∧ n.factorization q = 1 := by
    intro q hqp hq2 hqn hqlt
    have hqpf : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqn, hpos.ne'⟩
    have hqpos : 1 ≤ n.factorization q := hqp.factorization_pos_of_dvd hpos.ne' hqn
    have hqnotS : q ∉ S := fun hIn => not_le_of_gt hqlt (hadm q hIn).1
    have hqnot2 : ¬ q ^ 2 ∣ n := fun h2 => hqnotS ((hS q).mpr ⟨hqp, hq2, h2⟩)
    have hqle1 : n.factorization q < 2 := by
      by_contra hge2
      push Not at hge2
      exact hqnot2 ((hqp.pow_dvd_iff_le_factorization hpos.ne').mpr hge2)
    exact ⟨hqpf, Nat.le_antisymm (Nat.lt_succ_iff.mp hqle1) hqpos⟩
  have hK0 : ∀ q ∈ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ),
      q ∈ n.primeFactors ∧ n.factorization q = 1 := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hv1_lt 3 prime_3 (by decide) h3n (by norm_num)
    · exact hv1_lt 5 prime_5 (by decide) h5n (by norm_num)
    · exact hv1_lt 7 prime_7 (by decide) h7n (by norm_num)
    · exact hv1_lt 19 prime_19 (by decide) h19n (by norm_num)
    · exact hv1_lt 31 prime_31 (by decide) h31n (by norm_num)
    · exact hv1_lt 223 prime_223 (by decide) h223n (by norm_num)
    · exact hv1_lt 607 prime_607 (by decide) h607n (by norm_num)
    · exact ⟨Nat.mem_primeFactors.mpr ⟨prime_3967, h3967n, hpos.ne'⟩, hf3967⟩
  refine ⟨hK0, ?_⟩
  intro p hp
  have ⟨hppf, hpnot⟩ := Finset.mem_sdiff.mp hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hppf
  have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hppf
  have hp2 : p ≠ 2 := fun h => hpnot (h.symm ▸ Finset.mem_insert_self 2 _)
  have hpnotK0 : p ∉ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ) := fun h =>
    hpnot (Finset.mem_insert_of_mem (Finset.mem_union_left S h))
  have hpnotS : p ∉ S := fun h =>
    hpnot (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
  have hppos : 1 ≤ n.factorization p := hpp.factorization_pos_of_dvd hpos.ne' hpn
  have hple1 : n.factorization p < 2 := by
    by_contra hge2
    push Not at hge2
    exact hpnotS ((hS p).mpr ⟨hpp, hp2, (hpp.pow_dvd_iff_le_factorization hpos.ne').mpr hge2⟩)
  have hpv1 : n.factorization p = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hple1) hppos
  have hp5057 : 5057 ≤ p := hcut p hpp hpv1 hpnotK0
  have hpne5 : p ≠ 5 := by linarith only [hp5057]
  have hpne3 : p ≠ 3 := by linarith only [hp5057]
  have hp3ne2 : p % 3 ≠ 2 := fun h2 => hpnotS (hmod2 p hpp hp2 hpne5 h2 hpn).1
  have hp3 : p % 3 = 1 := mod3_eq_one_of_ne hpne3 hpp hp3ne2
  exact ⟨hpp, hp5057, hp3, hpv1⟩

private lemma two_dvd_of_3_5 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) : 2 ∣ n := by
  have hsub : ({3, 5} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨prime_3, h3, hn.2.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨prime_5, h5, hn.2.ne'⟩
  have H := Finset.prod_dvd_prod_of_subset _ _ (fun r => 1 + r ^ n.factorization r) hsub
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,
      Finset.prod_insert (by decide), Finset.prod_singleton] at H
  have h2a : 2 ∣ 1 + 3 ^ n.factorization 3 := by
    obtain ⟨k, hk⟩ : Odd (3 ^ n.factorization 3) := Odd.pow (by decide)
    exact ⟨k + 1, by omega⟩
  have h2b : 2 ∣ 1 + 5 ^ n.factorization 5 := by
    obtain ⟨k, hk⟩ : Odd (5 ^ n.factorization 5) := Odd.pow (by decide)
    exact ⟨k + 1, by omega⟩
  have h4 : 2 * 2 ∣ 2 * n := (Nat.mul_dvd_mul h2a h2b).trans H
  exact (mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp h4


private lemma mem_K0_sub1 (a : ℕ) {q : ℕ}
    (h : q ∈ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ)) :
    q ∈ ({3, 5, 7, 19, 31, 223, 607, 3967, a} : Finset ℕ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma mem_K0_sub2 (a b : ℕ) {q : ℕ}
    (h : q ∈ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ)) :
    q ∈ ({3, 5, 7, 19, 31, 223, 607, 3967, a, b} : Finset ℕ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp



private lemma prod_P_bounds {n : ℕ} {S P : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm : ∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hSne : S.Nonempty) (h2n : 2 ∣ n) (ha65 : 65 ≤ padicValNat 2 n)
    (hK0 : ∀ q ∈ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ),
      q ∈ n.primeFactors ∧ n.factorization q = 1)
    (hP_def : P = n.primeFactors \ insert 2 ({3, 5, 7, 19, 31, 223, 607, 3967} ∪ S))
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 5057 ≤ p ∧ p % 3 = 1 ∧ n.factorization p = 1) :
    (536977087 / 536870912 : ℚ) / (10000006 / 10000000 : ℚ) ≤ ∏ p ∈ P, ((p : ℚ) + 1) / p ∧
    ∏ p ∈ P, ((p : ℚ) + 1) / p < (536977087 / 536870912 : ℚ) := by
  classical
  set K0' : Finset ℕ := {3, 5, 7, 19, 31, 223, 607, 3967}
  set U := insert 2 (K0' ∪ S)
  have hpos := hn.2
  have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hpos.ne'⟩
  have hSpf : S ⊆ n.primeFactors := fun z hz => by
    have ⟨hzp, _, hz2⟩ := (hS z).mp hz
    exact Nat.mem_primeFactors.mpr ⟨hzp, (dvd_pow_self z (by norm_num)).trans hz2, hpos.ne'⟩
  have hUsub : U ⊆ n.primeFactors := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq'
    · exact h2pf
    · rcases Finset.mem_union.mp hq' with hqK | hqS
      · exact (hK0 q hqK).1
      · exact hSpf hqS
  have h2notKS : 2 ∉ K0' ∪ S := by
    intro h
    rcases Finset.mem_union.mp h with hK | hS'
    · simp only [K0', Finset.mem_insert, Finset.mem_singleton] at hK
      rcases hK with h | h | h | h | h | h | h | h <;> norm_num at h
    · exact ((hS 2).mp hS').2.1 rfl
  have hdisjKS : Disjoint K0' S := by
    rw [Finset.disjoint_left]
    intro q hqK hqS
    have hq2 := ((hS q).mp hqS).2.2
    have hq1 := (hK0 q hqK).2
    have hqp := ((hS q).mp hqS).1
    have := (hqp.pow_dvd_iff_le_factorization hpos.ne').mp hq2
    omega
  let g : ℕ → ℚ := fun p => (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p
  have htot := up_prod_rat hn
  have hsplit1 : ∏ p ∈ n.primeFactors, g p = (∏ p ∈ P, g p) * ∏ p ∈ U, g p := by
    rw [hP_def, Finset.prod_sdiff hUsub]
  have hsplitU : ∏ p ∈ U, g p = (g 2 * ∏ z ∈ S, g z) * ∏ q ∈ K0', g q := by
    dsimp only [U]
    rw [Finset.prod_insert h2notKS, Finset.prod_union hdisjKS]
    ring
  have hK0_val : ∏ q ∈ K0', g q = (2 * 536870912 / 536977087 : ℚ) := by
    have hcongr : ∏ q ∈ K0', g q = ∏ q ∈ K0', ((q : ℚ) + 1) / (q : ℚ) := by
      refine Finset.prod_congr rfl fun q hq => ?_
      dsimp only [g]; rw [(hK0 q hq).2, pow_one, add_comm]
    rw [hcongr]
    norm_num [K0']
  have hP_eq : ∏ p ∈ P, g p = ∏ p ∈ P, ((p : ℚ) + 1) / (p : ℚ) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    dsimp only [g]; rw [(hP_prop p hp).2.2.2, pow_one, add_comm]
  have hD_gt1 : 1 < g 2 * ∏ z ∈ S, g z := by
    have hg2 : 1 < g 2 := by
      dsimp only [g]
      rw [one_lt_div (by positivity)]; linarith
    have hS1 : 1 ≤ ∏ z ∈ S, g z := one_le_prod_rat (fun z hz => by
      dsimp only [g]
      have : (0 : ℚ) < (z : ℚ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) (hadm z hz).1
      rw [one_le_div (by positivity)]; linarith)
    nlinarith
  have hD_le : g 2 * ∏ z ∈ S, g z ≤ (10000006 / 10000000 : ℚ) := by
    dsimp only [g]
    have h2eq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    rw [h2eq]
    exact denom_bound_any ha65 hSne hadm hprod (fun z hz => by
      have ⟨hzp, _, hz2⟩ := (hS z).mp hz
      exact (hzp.pow_dvd_iff_le_factorization hpos.ne').mp hz2)
  have hprod_eq : (∏ p ∈ P, ((p : ℚ) + 1) / (p : ℚ)) * ((g 2 * ∏ z ∈ S, g z) * (2 * 536870912 / 536977087 : ℚ)) = 2 := by
    rw [← hP_eq, ← hK0_val, ← hsplitU, ← hsplit1]
    exact htot
  have hsolve := solve_prod_eq (by linarith : g 2 * ∏ z ∈ S, g z ≠ 0) (by norm_num) hprod_eq
  have hratio : (2 : ℚ) / (2 * 536870912 / 536977087 : ℚ) = (536977087 / 536870912 : ℚ) := by norm_num
  rw [hratio] at hsolve
  constructor
  · rw [hsolve]
    exact mul_inv_le_div (by norm_num) (by linarith) (by norm_num) hD_le
  · rw [hsolve, div_lt_iff₀ (by linarith)]
    nlinarith

private lemma single_S_small_witness_z0 {S : Finset ℕ} {z0 : ℕ} (hz0S : z0 ∈ S) (hc2 : 2 ≤ S.card)
    (hadm : ∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z)
    (hprod_gt : (39000 / 38996 : ℚ) < ∏ z ∈ S.erase z0, ((3 * (z : ℚ)) / (3 * (z : ℚ) - 4))) :
    ∃ w ∈ S, w ≠ z0 ∧ w ≤ 13000 * (S.card - 1) := by
  by_contra hall
  push Not at hall
  set m := S.card - 1
  have hm_eq : (S.erase z0).card = m := Finset.card_erase_of_mem hz0S
  have hm1 : 1 ≤ m := by omega
  have hterm : ∀ z ∈ S.erase z0,
      ((3 * (z : ℚ)) / (3 * (z : ℚ) - 4)) ≤
        (3 * (13000 * (m : ℚ))) / (3 * (13000 * (m : ℚ)) - 4) := by
    intro z hz
    have ⟨hzne, hzS⟩ := Finset.mem_erase.mp hz
    have hzl : 13000 * m < z := hall z hzS hzne
    have hzq : 13000 * (m : ℚ) ≤ (z : ℚ) := by exact_mod_cast le_of_lt hzl
    have hmq : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm1
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hprod_le : ∏ z ∈ S.erase z0, ((3 * (z : ℚ)) / (3 * (z : ℚ) - 4)) ≤
      ((3 * (13000 * (m : ℚ))) / (3 * (13000 * (m : ℚ)) - 4)) ^ m := by
    have h1 := Finset.prod_le_prod (fun z hz => by
      have : (2100 : ℚ) ≤ (z : ℚ) := by exact_mod_cast (hadm z (Finset.mem_erase.mp hz).2).1
      have : (0 : ℚ) < 3 * (z : ℚ) - 4 := by linarith
      positivity) hterm
    rw [Finset.prod_const, hm_eq] at h1
    exact h1
  have hmq : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm1
  have hu_eq : (3 * (13000 * (m : ℚ))) / (3 * (13000 * (m : ℚ)) - 4) =
      1 / (1 - 4 / (39000 * (m : ℚ))) := by
    have h1 : (39000 * (m : ℚ)) ≠ 0 := by linarith
    have h2 : (3 * (13000 * (m : ℚ)) - 4) ≠ 0 := by linarith
    field_simp [h1, h2]; ring
  have hMu : (m : ℚ) * (4 / (39000 * (m : ℚ))) < 1 := by
    have hm0 : (m : ℚ) ≠ 0 := by linarith
    rw [show (m : ℚ) * (4 / (39000 * (m : ℚ))) = 4 / 39000 by field_simp [hm0]]
    norm_num
  have hbern := pow_inv_one_sub_le (u := 4 / (39000 * (m : ℚ))) (M := m) (by positivity) hMu
  rw [← hu_eq] at hbern
  have hrhs : 1 / (1 - (m : ℚ) * (4 / (39000 * (m : ℚ)))) = (39000 / 38996 : ℚ) := by
    have hm0 : (m : ℚ) ≠ 0 := by linarith
    field_simp [hm0]; norm_num
  rw [hrhs] at hbern
  linarith

private lemma mem_P_of_simple_not_K0 {n : ℕ} {S P : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hpos : 0 < n) (h16 : 16 ∣ padicValNat 2 n)
    (hP_def : P = n.primeFactors \ insert 2 ({3, 5, 7, 19, 31, 223, 607, 3967} ∪ S))
    {q : ℕ} (hq : q.Prime) (hq1 : n.factorization q = 1)
    (hqnot : q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ)) :
    q ∈ P := by
  have hqpf : q ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨hq, ?_, hpos.ne'⟩
    have h1 : 1 ≤ n.factorization q := by omega
    simpa using (hq.pow_dvd_iff_le_factorization hpos.ne').mpr h1
  have hq2 : q ≠ 2 := by
    intro h2; subst h2
    have h2eq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    rw [h2eq] at hq1
    obtain ⟨m, hm⟩ := h16
    omega
  have hqS : q ∉ S := fun hIn => by
    have h2 := (hq.pow_dvd_iff_le_factorization hpos.ne').mp ((hS q).mp hIn).2.2
    omega
  rw [hP_def]
  refine Finset.mem_sdiff.mpr ⟨hqpf, fun hIn => ?_⟩
  rcases Finset.mem_insert.mp hIn with rfl | hU
  · exact hq2 rfl
  · rcases Finset.mem_union.mp hU with hK | hS'
    · exact hqnot hK
    · exact hqS hS'

private lemma not_dvd_v1_of_not_P {n : ℕ} {S P : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hpos : 0 < n) (h16 : 16 ∣ padicValNat 2 n)
    (hP_def : P = n.primeFactors \ insert 2 ({3, 5, 7, 19, 31, 223, 607, 3967} ∪ S))
    {q : ℕ} (hq : q.Prime) (hqnot : q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ))
    (hnotP : q ∉ P) : ¬ (q ∣ n ∧ n.factorization q = 1) :=
  fun ⟨_, h1⟩ => hnotP (mem_P_of_simple_not_K0 hS hpos h16 hP_def hq h1 hqnot)

private lemma a_ge_65_of_wit {a t u : ℕ} (ht8 : 8 ≤ t) (hu : Odd u) (ha : a = 2 ^ t * u) :
    65 ≤ a := by
  have h16 : 256 ≤ 2 ^ t := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) ht8)
  obtain ⟨m, hm⟩ := hu
  have hu1 : 1 ≤ u := by omega
  nlinarith only [ha, h16, hu1]

private lemma z0_fiber_le {z0 : ℕ} (hz : 65537 ≤ z0) :
    (3 * (z0 : ℚ)) / (3 * (z0 : ℚ) - 2) ≤ (3 * 65537 : ℚ) / (3 * 65537 - 2) := by
  have hzq : (65537 : ℚ) ≤ (z0 : ℚ) := by exact_mod_cast hz
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith

private lemma single_S_ge_of_pack {A B X lo : ℚ}
    (hA0 : 0 ≤ A) (hlo : lo ≤ A * X) (hlt : A * B < lo) : B < X := by
  by_contra hle; push Not at hle
  have := mul_le_mul_of_nonneg_left hle hA0
  linarith

private lemma card_ge_2_of_pack_z0 {A lo : ℚ} {S : Finset ℕ} {z0 : ℕ}
    (hz0S : z0 ∈ S) (hz0 : 65537 ≤ z0) (hA0 : 0 ≤ A)
    (hlo : lo ≤ A * (((3 * (z0 : ℚ)) / (3 * (z0 : ℚ) - 2)) *
      ∏ w ∈ S.erase z0, ((3 * (w : ℚ)) / (3 * (w : ℚ) - 4))))
    (hlt : A * ((3 * 65537 : ℚ) / (3 * 65537 - 2)) < lo) : 2 ≤ S.card := by
  by_contra hlt2
  have hcard1 : S.card = 1 := by
    have := Finset.card_pos.mpr ⟨z0, hz0S⟩
    omega
  have hempty : S.erase z0 = ∅ := by
    rw [← Finset.card_eq_zero, Finset.card_erase_of_mem hz0S]
    omega
  rw [hempty, Finset.prod_empty, mul_one] at hlo
  have hle := mul_le_mul_of_nonneg_left (z0_fiber_le hz0) hA0
  linarith

private lemma mul_pack_z0_le {A lo : ℚ} {S : Finset ℕ} {z0 : ℕ}
    (hA0 : 0 ≤ A) (hz0 : 65537 ≤ z0)
    (hadm : ∀ w ∈ S, 2100 ≤ w ∧ S.card + 3 ≤ w)
    (hlo : lo ≤ A * (((3 * (z0 : ℚ)) / (3 * (z0 : ℚ) - 2)) *
      ∏ w ∈ S.erase z0, ((3 * (w : ℚ)) / (3 * (w : ℚ) - 4)))) :
    lo ≤ (A * ((3 * 65537 : ℚ) / (3 * 65537 - 2))) *
      ∏ w ∈ S.erase z0, ((3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) := by
  have hprod_nn : (0 : ℚ) ≤ ∏ w ∈ S.erase z0, ((3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) :=
    Finset.prod_nonneg fun w hw => by
      have hwq : (2100 : ℚ) ≤ (w : ℚ) := by exact_mod_cast (hadm w (Finset.mem_erase.mp hw).2).1
      exact div_nonneg (by linarith) (by linarith)
  have hstep := mul_le_mul_of_nonneg_right (z0_fiber_le hz0) hprod_nn
  exact hlo.trans ((mul_le_mul_of_nonneg_left hstep hA0).trans_eq (mul_assoc _ _ _).symm)

private lemma num_H4_all :
    (((126944 / 126943 : ℚ) * (16248704 / 16248702 : ℚ)) *
    ((19424 / 19423 : ℚ) * (155384 / 155383 : ℚ) * (69300818 / 69300816 : ℚ)) *
    ((936600 : ℚ) / 936598) *
    (1 * ((131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)) * ((524288 : ℚ) / 524286) *
      ((3 * (2 ^ 30 : ℚ)) / (3 * (2 ^ 30 : ℚ) - 4))) *
    (1000002 / 1000000 : ℚ)) * (1 + (113000 / 1000000000 : ℚ)) <
    (536977087 / 536870912 : ℚ) / (10000006 / 10000000 : ℚ) := by norm_num

private lemma num_H4_z0 :
    (((126944 / 126943 : ℚ) * (16248704 / 16248702 : ℚ)) *
    ((19424 / 19423 : ℚ) * (155384 / 155383 : ℚ) * (69300818 / 69300816 : ℚ)) *
    ((936600 : ℚ) / 936598) *
    (1 * ((131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)) * ((524288 : ℚ) / 524286) *
      ((3 * (2 ^ 30 : ℚ)) / (3 * (2 ^ 30 : ℚ) - 4))) *
    (1000002 / 1000000 : ℚ)) * ((3 * 65537 : ℚ) / (3 * 65537 - 2)) *
    (39000 / 38996 : ℚ) <
    (536977087 / 536870912 : ℚ) / (10000006 / 10000000 : ℚ) := by norm_num

private lemma num_H3_all :
    (((126944 / 126943 : ℚ) * (16248704 / 16248702 : ℚ)) *
    ((2549400 : ℚ) / 2549398) *
    ((936600 : ℚ) / 936598) *
    (((8192 / 8191 : ℚ) * (262112 / 262110 : ℚ)) *
      ((131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)) * ((524288 : ℚ) / 524286) *
      ((3 * (2 ^ 30 : ℚ)) / (3 * (2 ^ 30 : ℚ) - 4))) *
    (1000002 / 1000000 : ℚ)) * (1 + (42300 / 1000000000 : ℚ)) <
    (536977087 / 536870912 : ℚ) / (10000006 / 10000000 : ℚ) := by norm_num

private lemma num_H1_all :
    (((7934 / 7933 : ℚ) * (63464 / 63463 : ℚ) * (28304498 / 28304496 : ℚ)) *
    ((2549400 : ℚ) / 2549398) *
    ((936600 : ℚ) / 936598) *
    (1 * ((131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)) * ((524288 : ℚ) / 524286) *
      ((3 * (2 ^ 30 : ℚ)) / (3 * (2 ^ 30 : ℚ) - 4))) *
    (1000002 / 1000000 : ℚ)) * (1 + (38000 / 1000000000 : ℚ)) <
    (536977087 / 536870912 : ℚ) / (10000006 / 10000000 : ℚ) := by norm_num


/- ### 11. Uniform Fermat witness (`65537 ≤ z0`, and `114689 ≤ z0` for `64 ∣ a`) and R2.H1.R1.H1 bridge -/

private lemma r2h1_f6_sieve_ok :
    (List.range 150).all (fun j => 67280421310721 % (768 * j + 257) != 0) = true := by decide

private lemma r2h1_f7_sieve_ok :
    (List.range 75).all (fun j => (2 ^ 128 + 1) % (1536 * j + 1025) != 0) = true := by decide

private lemma fermat_eq6_mod3_2_ge_114689 {z k : ℕ}
    (hzp : z.Prime) (hzm3 : z % 3 = 2) (hzd : z ∣ Nat.fermatNumber 6) (hzk : z = k * 2 ^ (6 + 2) + 1) :
    114689 ≤ z := by
  have hF6 : Nat.fermatNumber 6 = 274177 * 67280421310721 := by
    change 2 ^ (2 ^ 6) + 1 = 274177 * 67280421310721; decide
  rw [hF6] at hzd
  have hp274 : Nat.Prime 274177 := by norm_num
  have hz_big : z ∣ 67280421310721 := by
    rcases hzp.dvd_mul.mp hzd with h1 | h2
    · have heq := (Nat.prime_dvd_prime_iff_eq hzp hp274).mp h1
      rw [heq] at hzm3
      exact absurd hzm3 (by decide)
    · exact h2
  have hk_m3 : k % 3 = 1 := by
    have : z = 256 * k + 1 := by rw [hzk]; ring
    omega
  obtain ⟨j, hzj⟩ : ∃ j : ℕ, z = 768 * j + 257 := ⟨k / 3, by
    have : z = 256 * k + 1 := by rw [hzk]; ring
    omega⟩
  by_contra hlt
  have hj150 : j < 150 := by omega
  have hmem : j ∈ List.range 150 := List.mem_range.mpr hj150
  have hne0 := List.all_eq_true.mp r2h1_f6_sieve_ok j hmem
  have hmod0 : 67280421310721 % (768 * j + 257) = 0 := Nat.mod_eq_zero_of_dvd (hzj ▸ hz_big)
  rw [hmod0] at hne0
  exact absurd hne0 (by decide)

private lemma fermat_eq7_mod3_2_ge_114689 {z k : ℕ}
    (hzm3 : z % 3 = 2) (hzd : z ∣ Nat.fermatNumber 7) (hzk : z = k * 2 ^ (7 + 2) + 1) :
    114689 ≤ z := by
  have hF7 : Nat.fermatNumber 7 = 2 ^ 128 + 1 := by
    change 2 ^ (2 ^ 7) + 1 = 2 ^ 128 + 1; rfl
  rw [hF7] at hzd
  have hk_m3 : k % 3 = 2 := by
    have : z = 512 * k + 1 := by rw [hzk]; ring
    omega
  obtain ⟨j, hzj⟩ : ∃ j : ℕ, z = 1536 * j + 1025 := ⟨k / 3, by
    have : z = 512 * k + 1 := by rw [hzk]; ring
    omega⟩
  by_contra hlt
  have hj75 : j < 75 := by omega
  have hmem : j ∈ List.range 75 := List.mem_range.mpr hj75
  have hne0 := List.all_eq_true.mp r2h1_f7_sieve_ok j hmem
  have hmod0 : (2 ^ 128 + 1) % (1536 * j + 1025) = 0 := Nat.mod_eq_zero_of_dvd (hzj ▸ hzd)
  rw [hmod0] at hne0
  exact absurd hne0 (by decide)

private lemma fermat_ge6_mod3_2_ge_114689 {t z k : ℕ}
    (ht6 : 6 ≤ t) (hzp : z.Prime) (hzm3 : z % 3 = 2)
    (hzd : z ∣ Nat.fermatNumber t) (hzk : z = k * 2 ^ (t + 2) + 1) :
    114689 ≤ z := by
  rcases (show t = 6 ∨ t = 7 ∨ 8 ≤ t by omega) with rfl | rfl | ht8
  · exact fermat_eq6_mod3_2_ge_114689 hzp hzm3 hzd hzk
  · exact fermat_eq7_mod3_2_ge_114689 hzm3 hzd hzk
  · exact fermat_ge8_mod3_2_ge_114689 ht8 hzp hzm3 hzd hzk

private lemma r2h1_exists_prime_mod3 : ∀ m : ℕ, m % 3 = 2 → ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p % 3 = 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    have hm1 : 1 < m := by omega
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    rcases (show p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 by omega) with h0 | h1 | h2
    · exfalso
      have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      have h3m : 3 ∣ m := h3p.trans hpm
      omega
    · obtain ⟨q, hq⟩ := hpm
      have hqlt : q < m := by
        have hp2 : 2 ≤ p := hp.two_le
        have hqpos : 0 < q := by nlinarith
        nlinarith
      have hqm : q % 3 = 2 := by
        have : m % 3 = (p * q) % 3 := by rw [hq]
        rw [Nat.mul_mod, h1] at this
        omega
      obtain ⟨r, hr, hrq, hr2⟩ := ih q hqlt hqm
      exact ⟨r, hr, hrq.trans ⟨p, by linarith⟩, hr2⟩
    · exact ⟨p, hp, hpm, h2⟩

private lemma r2h1_residue_split {a : ℕ} (h16 : 16 ∣ a) (ha64ne : a % 64 ≠ 32) :
    (a % 32 = 16 ∧ ∃ m : ℕ, a = 16 * m ∧ Odd m) ∨ 64 ∣ a := by
  obtain ⟨k, hk⟩ := h16
  rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with h0 | h1 | h2 | h3
  · right; exact ⟨k / 4, by omega⟩
  · left; exact ⟨by omega, k, hk, ⟨k / 2, by omega⟩⟩
  · exfalso; omega
  · left; exact ⟨by omega, k, hk, ⟨k / 2, by omega⟩⟩

private lemma r2h1_simple_lt_2100 {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm : ∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n) (hlt : p < 2100) :
    n.factorization p = 1 := by
  have hpos := hp.factorization_pos_of_dvd hn.2.ne' hpn
  by_contra hne
  have hge2 : 2 ≤ n.factorization p := by omega
  have hpS : p ∈ S := (hS p).mpr ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr hge2⟩
  exact absurd (hadm p hpS).1 (not_le_of_gt hlt)

private lemma r2h1_cut5057 {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm : ∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z)
    (h3n : 3 ∣ n) (h5n : 5 ∣ n) (h7n : 7 ∣ n) (h19n : 19 ∣ n)
    (h31n : 31 ∣ n) (h223n : 223 ∣ n) (h607n : 607 ∣ n) (h3967n : 3967 ∣ n)
    (hf3967 : n.factorization 3967 = 1) :
    ∀ q : ℕ, q.Prime → n.factorization q = 1 →
      q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ) → 5057 ≤ q := by
  have hv3 := r2h1_simple_lt_2100 hn hS hadm prime_3 (by decide) h3n (by decide)
  have hv5 := r2h1_simple_lt_2100 hn hS hadm prime_5 (by decide) h5n (by decide)
  have hv7 := r2h1_simple_lt_2100 hn hS hadm prime_7 (by decide) h7n (by decide)
  have hv19 := r2h1_simple_lt_2100 hn hS hadm prime_19 (by decide) h19n (by decide)
  have hv31 := r2h1_simple_lt_2100 hn hS hadm prime_31 (by decide) h31n (by decide)
  have hv223 := r2h1_simple_lt_2100 hn hS hadm prime_223 (by decide) h223n (by decide)
  have hv607 := r2h1_simple_lt_2100 hn hS hadm prime_607 (by decide) h607n (by decide)
  intro q hqp hqv1 hqnot
  let E : Finset ℕ := {3, 5, 7, 19, 31, 223, 607, 3967}
  have hqn : q ∣ n := by
    have hmem : q ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, hqv1]; decide
    exact (Nat.mem_primeFactors.mp hmem).2.1
  have hsub : insert q E ⊆ n.primeFactors := by
    intro r hr
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨hqp, hqn, hn.2.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨prime_3, h3n, hn.2.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨prime_5, h5n, hn.2.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨prime_7, h7n, hn.2.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨prime_19, h19n, hn.2.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨prime_31, h31n, hn.2.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨prime_223, h223n, hn.2.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨prime_607, h607n, hn.2.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨prime_3967, h3967n, hn.2.ne'⟩
  have hge1 : ∀ r ∈ n.primeFactors,
      (1 : ℚ) ≤ (1 + (r : ℚ) ^ n.factorization r) / (r : ℚ) ^ n.factorization r := by
    intro r hr
    have hrp : (0 : ℚ) < (r : ℚ) ^ n.factorization r :=
      pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors hr).pos) _
    rw [le_div_iff₀ hrp]
    linarith only [hrp]
  have hle2 : ∏ r ∈ insert q E, (1 + (r : ℚ) ^ n.factorization r) / (r : ℚ) ^ n.factorization r ≤ 2 := by
    rw [← up_prod_rat hn]
    exact Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun r hr => zero_le_one.trans (hge1 r (hsub hr))) (fun r hr _ => hge1 r hr)
  rw [Finset.prod_insert hqnot] at hle2
  have hEeq : ∏ r ∈ E, (1 + (r : ℚ) ^ n.factorization r) / (r : ℚ) ^ n.factorization r =
      (1073741824 / 536977087 : ℚ) := by
    simp only [E]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton,
        hv3, hv5, hv7, hv19, hv31, hv223, hv607, hf3967]
    norm_num
  rw [hEeq, hqv1, pow_one] at hle2
  have hqpos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hqp.pos
  have hmul : (1 + (q : ℚ)) / (q : ℚ) ≤ 2 / (1073741824 / 536977087 : ℚ) :=
    (le_div_iff₀ (by norm_num : (0 : ℚ) < 1073741824 / 536977087)).mpr hle2
  have hqgt : (5056 : ℚ) < (q : ℚ) := by
    have h1 := (div_le_iff₀ hqpos).mp hmul
    norm_num at h1
    linarith only [h1]
  exact Nat.succ_le_of_lt (by exact_mod_cast hqgt)

private lemma r2h1_hall2100 {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm : ∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z)
    (hcut : ∀ q : ℕ, q.Prime → n.factorization q = 1 →
      q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ) → 5057 ≤ q) :
    ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 := by
  intro q hqp hqn hqlt
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hq2, hq3, hq5, hq7, hq19, hq31, hq223, hq607⟩
  have hqv1 := r2h1_simple_lt_2100 hn hS hadm hqp hq2 hqn hqlt
  have hqnot : q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h | h | h | h | h | h)
    · exact hq3 h
    · exact hq5 h
    · exact hq7 h
    · exact hq19 h
    · exact hq31 h
    · exact hq223 h
    · exact hq607 h
    · rw [h] at hqlt; norm_num at hqlt
  have h5057 := hcut q hqp hqv1 hqnot
  exact absurd (le_trans h5057 (le_of_lt hqlt)) (by norm_num)

private lemma r2h1_dvd3_of_mod3_eq2_odd {q e : ℕ} (hm : q % 3 = 2) (hodd : e % 2 = 1) :
    3 ∣ 1 + q ^ e := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  have hq : (q : ZMod 3) = -1 := by
    rw [← ZMod.natCast_mod q 3, hm]
    decide
  rw [hq, Odd.neg_one_pow (Nat.odd_iff.mpr hodd)]
  norm_num

private lemma r2h1_hmod2 {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm : ∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z)
    (h3n : 3 ∣ n) (h5n : 5 ∣ n) :
    ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n →
      q ∈ S ∧ Even (n.factorization q) := by
  have hv3 := r2h1_simple_lt_2100 hn hS hadm prime_3 (by decide) h3n (by decide)
  have hv5 := r2h1_simple_lt_2100 hn hS hadm prime_5 (by decide) h5n (by decide)
  intro q hqp hq2 hq5 hqm3 hqn
  have hnotodd : n.factorization q % 2 ≠ 1 := by
    intro hodd
    have h3dq := r2h1_dvd3_of_mod3_eq2_odd hqm3 hodd
    have hsub : ({q, 5} : Finset ℕ) ⊆ n.primeFactors := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact Nat.mem_primeFactors.mpr ⟨hqp, hqn, hn.2.ne'⟩
      · exact Nat.mem_primeFactors.mpr ⟨prime_5, h5n, hn.2.ne'⟩
    have H := Finset.prod_dvd_prod_of_subset _ _ (fun r => 1 + r ^ n.factorization r) hsub
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,
        Finset.prod_insert (by simpa using hq5), Finset.prod_singleton, hv5] at H
    have h9 : 9 ∣ 2 * n := (Nat.mul_dvd_mul h3dq (by decide : 3 ∣ 1 + 5 ^ 1)).trans H
    have hn9 : 3 ^ 2 ∣ n := (by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left h9
    have hle := (prime_3.pow_dvd_iff_le_factorization hn.2.ne').mp hn9
    rw [hv3] at hle
    exact absurd hle (by decide)
  have hev : Even (n.factorization q) := ⟨n.factorization q / 2, by omega⟩
  have hpos := hqp.factorization_pos_of_dvd hn.2.ne' hqn
  have hge2 : 2 ≤ n.factorization q := by omega
  exact ⟨(hS q).mpr ⟨hqp, hq2, (hqp.pow_dvd_iff_le_factorization hn.2.ne').mpr hge2⟩, hev⟩

private lemma r2h1_not_even_of_dvd_mod4_eq3 {q p e : ℕ}
    (hq : q.Prime) (hq4 : q % 4 = 3) (hd : q ∣ 1 + p ^ e) : ¬ Even e := by
  rintro ⟨k, rfl⟩
  have : Fact q.Prime := ⟨hq⟩
  have h0 : ((1 + p ^ (k + k) : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h0
  have hsq : ((p : ZMod q) ^ k) ^ 2 = -1 := by
    have hp : (p : ZMod q) ^ (k + k) = ((p : ZMod q) ^ k) ^ 2 := by rw [pow_add, sq]
    rw [hp] at h0
    exact eq_neg_of_add_eq_zero_right h0
  exact (ZMod.exists_sq_eq_neg_one_iff.mp ⟨(p : ZMod q) ^ k, by simpa [sq] using hsq.symm⟩) hq4

private lemma r2h1_hsup {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm : ∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z)
    (h16 : 16 ∣ padicValNat 2 n)
    (h3n : 3 ∣ n) (h5n : 5 ∣ n) (h223n : 223 ∣ n) (h607n : 607 ∣ n) (h3967n : 3967 ∣ n)
    (hmod2 : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n →
      q ∈ S ∧ Even (n.factorization q)) :
    ∀ q ∈ ({223, 607, 3967} : Finset ℕ),
      ∃ p ∈ n.primeFactors, Odd (n.factorization p) ∧ p % 3 = 1 ∧ q ∣ 1 + p ^ n.factorization p := by
  have hv3 := r2h1_simple_lt_2100 hn hS hadm prime_3 (by decide) h3n (by decide)
  have hv5 := r2h1_simple_lt_2100 hn hS hadm prime_5 (by decide) h5n (by decide)
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hev2 : Even (padicValNat 2 n) := by
    obtain ⟨k, hk⟩ := h16
    exact ⟨8 * k, by omega⟩
  intro q hqmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hqmem
  have hqdata : q.Prime ∧ q % 4 = 3 ∧ q ∣ n ∧ ¬ q ∣ 4 ∧ ¬ q ∣ 6 := by
    rcases hqmem with rfl | rfl | rfl
    · exact ⟨prime_223, by norm_num, h223n, by norm_num, by norm_num⟩
    · exact ⟨prime_607, by norm_num, h607n, by norm_num, by norm_num⟩
    · exact ⟨prime_3967, by norm_num, h3967n, by norm_num, by norm_num⟩
  obtain ⟨hqp, hq4, hqn, hqn4, hqn6⟩ := hqdata
  have hq_prod : q ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact hqn.mul_left 2
  obtain ⟨p, hpmem, hdp⟩ := (hqp.prime.dvd_finsetProd_iff _).mp hq_prod
  obtain ⟨hp, hpn, -⟩ := Nat.mem_primeFactors.mp hpmem
  have hnoteven : ¬ Even (n.factorization p) := r2h1_not_even_of_dvd_mod4_eq3 hqp hq4 hdp
  have hodd : Odd (n.factorization p) := Nat.not_even_iff_odd.mp hnoteven
  have hp2 : p ≠ 2 := by rintro rfl; rw [hfac2] at hnoteven; exact hnoteven hev2
  have hp3 : p ≠ 3 := by rintro rfl; rw [hv3] at hdp; exact hqn4 hdp
  have hp5 : p ≠ 5 := by rintro rfl; rw [hv5] at hdp; exact hqn6 hdp
  have hpnot2 : p % 3 ≠ 2 := fun hm2 => hnoteven (hmod2 p hp hp2 hp5 hm2 hpn).2
  exact ⟨p, hpmem, hodd, mod3_eq_one_of_ne hp3 hp hpnot2, hdp⟩

private lemma r2h1_z0_witness {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (h16 : 16 ∣ padicValNat 2 n) (ha64ne : padicValNat 2 n % 64 ≠ 32)
    (h3n : 3 ∣ n) (h5n : 5 ∣ n)
    (hmod2 : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n →
      q ∈ S ∧ Even (n.factorization q)) :
    ∃ z0 ∈ S, 65537 ≤ z0 ∧ z0 % 3 = 2 ∧ Even (n.factorization z0) ∧ z0 ∣ 2 ^ padicValNat 2 n + 1 ∧
      ((padicValNat 2 n % 32 = 16 ∧ z0 = 65537) ∨ (64 ∣ padicValNat 2 n ∧ 114689 ≤ z0)) := by
  have h2n : 2 ∣ n := two_dvd_of_3_5 hn h3n h5n
  have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn.2.ne'⟩
  have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2a_dvd_2n : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
    have hd := Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) h2pf
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, hf2, add_comm] at hd
    exact hd
  rcases r2h1_residue_split h16 ha64ne with ⟨ha16, m, hm, hodd⟩ | h64
  · have h65d : 65537 ∣ 2 ^ padicValNat 2 n + 1 := by
      have h1 : 2 ^ 16 + 1 ∣ (2 ^ 16) ^ m + 1 := by
        have h0 := hodd.nat_add_dvd_pow_add_pow (2 ^ 16) 1
        rwa [one_pow] at h0
      rw [hm, pow_mul]
      exact (show (65537 : ℕ) = 2 ^ 16 + 1 by norm_num) ▸ h1
    have h65n : 65537 ∣ n :=
      (prime_65537.dvd_mul.mp (h65d.trans h2a_dvd_2n)).resolve_left (by decide)
    obtain ⟨h65S, h65ev⟩ := hmod2 65537 prime_65537 (by decide) (by decide) (by decide) h65n
    exact ⟨65537, h65S, le_rfl, by decide, h65ev, h65d, Or.inl ⟨ha16, rfl⟩⟩
  · have ha0 : padicValNat 2 n ≠ 0 := by
      rw [← hf2]; exact (Nat.prime_two.factorization_pos_of_dvd hn.2.ne' h2n).ne'
    obtain ⟨t, u, hu, htu⟩ := Nat.exists_eq_two_pow_mul_odd ha0
    have ht6 : 6 ≤ t := by
      by_contra hlt
      obtain ⟨v, hv⟩ := hu
      rw [htu, hv] at h64
      have hlt' : t < 6 := by omega
      interval_cases t <;> omega
    have hFmod : Nat.fermatNumber t % 3 = 2 := by
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
      have h4 : (4 : ℕ) ≡ 1 [MOD 3] := by decide
      have hpow := h4.pow (2 ^ s)
      change (2 ^ (2 ^ (s + 1)) + 1) % 3 = 2
      rw [pow_succ', pow_mul]
      change 4 ^ (2 ^ s) + 1 ≡ 2 [MOD 3]
      simpa using hpow.add_right 1
    obtain ⟨z0, hz0p, hz0f, hz0m3⟩ := r2h1_exists_prime_mod3 _ hFmod
    obtain ⟨k, hzk⟩ := Nat.fermat_primeFactors_one_lt t z0 (by omega) hz0p hz0f
    have hz0_114 : 114689 ≤ z0 := fermat_ge6_mod3_2_ge_114689 ht6 hz0p hz0m3 hz0f hzk
    have hz0d : z0 ∣ 2 ^ padicValNat 2 n + 1 := hz0f.trans (by
      simpa [Nat.fermatNumber, htu, pow_mul] using hu.nat_add_dvd_pow_add_pow (2 ^ 2 ^ t) 1)
    have hz0n : z0 ∣ n := (hz0p.dvd_mul.mp (hz0d.trans h2a_dvd_2n)).resolve_left (fun h2 => by
      have heq := (Nat.prime_dvd_prime_iff_eq hz0p Nat.prime_two).mp h2
      rw [heq] at hz0_114; norm_num at hz0_114)
    obtain ⟨hz0S, hz0ev⟩ := hmod2 z0 hz0p (by omega) (by omega) hz0m3 hz0n
    exact ⟨z0, hz0S, le_trans (by norm_num) hz0_114, hz0m3, hz0ev, hz0d, Or.inr ⟨h64, hz0_114⟩⟩

end Erdos1052R2H1R1H1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1_H1_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n →
    n.factorization 3967 = 1 →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → n.factorization q = 1 →
      q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ) → 5057 ≤ q) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n → q ∈ S ∧ Even (n.factorization q)) →
    (∃ z0 ∈ S, 65537 ≤ z0 ∧ z0 % 3 = 2 ∧ Even (n.factorization z0) ∧ z0 ∣ 2 ^ padicValNat 2 n + 1 ∧
      ((padicValNat 2 n % 32 = 16 ∧ z0 = 65537) ∨ (64 ∣ padicValNat 2 n ∧ 114689 ≤ z0))) →
    (∀ q ∈ ({223, 607, 3967} : Finset ℕ),
      ∃ p ∈ n.primeFactors, Odd (n.factorization p) ∧ p % 3 = 1 ∧ q ∣ 1 + p ^ n.factorization p) →
    7933 ∣ n → n.factorization 7933 = 1 →
    (∀ q : ℕ, q.Prime → n.factorization q = 1 →
      q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967, 7933} : Finset ℕ) → 13947 ≤ q) →
    ((19423 ∣ n ∧ n.factorization 19423 = 1 ∧
        (∀ q : ℕ, q.Prime → n.factorization q = 1 →
          q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967, 7933, 19423} : Finset ℕ) → 49468 ≤ q) ∧
        ¬ (63463 ∣ n ∧ n.factorization 63463 = 1 ∧ 155383 ∣ n ∧ n.factorization 155383 = 1)) ∨
      (¬ (19423 ∣ n ∧ n.factorization 19423 = 1) ∧ 2 ≤ S.card ∧ S.card ≤ 64 ∧ ∀ w ∈ S, 2626 ≤ w)) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n →
    n.factorization 3967 = 1 →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → n.factorization q = 1 →
      q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ) → 5057 ≤ q) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n → q ∈ S ∧ Even (n.factorization q)) →
    (∃ z0 ∈ S, 65537 ≤ z0 ∧ z0 % 3 = 2 ∧ Even (n.factorization z0) ∧ z0 ∣ 2 ^ padicValNat 2 n + 1 ∧
      ((padicValNat 2 n % 32 = 16 ∧ z0 = 65537) ∨ (64 ∣ padicValNat 2 n ∧ 114689 ≤ z0))) →
    (∀ q ∈ ({223, 607, 3967} : Finset ℕ),
      ∃ p ∈ n.primeFactors, Odd (n.factorization p) ∧ p % 3 = 1 ∧ q ∣ 1 + p ^ n.factorization p) →
    8191 ∣ n → n.factorization 8191 = 1 → 16381 ∣ n → n.factorization 16381 = 1 →
    (∀ q : ℕ, q.Prime → n.factorization q = 1 →
      q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381} : Finset ℕ) → 68378 ≤ q) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n →
    n.factorization 3967 = 1 →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → n.factorization q = 1 →
      q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ) → 5057 ≤ q) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n → q ∈ S ∧ Even (n.factorization q)) →
    (∃ z0 ∈ S, 65537 ≤ z0 ∧ z0 % 3 = 2 ∧ Even (n.factorization z0) ∧ z0 ∣ 2 ^ padicValNat 2 n + 1 ∧
      ((padicValNat 2 n % 32 = 16 ∧ z0 = 65537) ∨ (64 ∣ padicValNat 2 n ∧ 114689 ≤ z0))) →
    (∀ q ∈ ({223, 607, 3967} : Finset ℕ),
      ∃ p ∈ n.primeFactors, Odd (n.factorization p) ∧ p % 3 = 1 ∧ q ∣ 1 + p ^ n.factorization p) →
    8191 ∣ n → n.factorization 8191 = 1 → ¬ (16381 ∣ n ∧ n.factorization 16381 = 1) →
    (∀ q : ℕ, q.Prime → n.factorization q = 1 →
      q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967, 8191} : Finset ℕ) → 13215 ≤ q) →
    ((19423 ∣ n ∧ n.factorization 19423 = 1 ∧
        (∀ q : ℕ, q.Prime → n.factorization q = 1 →
          q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423} : Finset ℕ) → 41348 ≤ q)) ∨
      (¬ (19423 ∣ n ∧ n.factorization 19423 = 1) ∧ 2 ≤ S.card ∧ S.card ≤ 57 ∧ ∀ w ∈ S, 2626 ≤ w)) →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n →
    n.factorization 3967 = 1 →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → n.factorization q = 1 →
      q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ) → 5057 ≤ q) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n → q ∈ S ∧ Even (n.factorization q)) →
    (∃ z0 ∈ S, 65537 ≤ z0 ∧ z0 % 3 = 2 ∧ Even (n.factorization z0) ∧ z0 ∣ 2 ^ padicValNat 2 n + 1 ∧
      ((padicValNat 2 n % 32 = 16 ∧ z0 = 65537) ∨ (64 ∣ padicValNat 2 n ∧ 114689 ≤ z0)) ∧
      ∃ w ∈ S, w ≠ z0 ∧ w ≤ 13000 * (S.card - 1)) →
    (∀ q ∈ ({223, 607, 3967} : Finset ℕ),
      ∃ p ∈ n.primeFactors, Odd (n.factorization p) ∧ p % 3 = 1 ∧ q ∣ 1 + p ^ n.factorization p) →
    ¬ (7933 ∣ n ∧ n.factorization 7933 = 1) → ¬ (8191 ∣ n ∧ n.factorization 8191 = 1) →
    2 ≤ S.card → S.card ≤ 19 → (∀ w ∈ S, 2626 ≤ w) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max (max (max A1 A2) (max A3 A4)) 64,
    fun n hn hsq S hS hA hprod _ h3n h5n h7n h19n _ h16 ha64ne h31n _
      h607n h223n _ _ _ _ h3967n _ _ _ _ hf3967 => ?_⟩
  rcases le_or_gt (padicValNat 2 n) 64 with hle64 | hgt64
  · exact hle64.trans (le_max_right _ _)
  have h65_le : 65 ≤ padicValNat 2 n := Nat.succ_le_of_lt hgt64
  have hadm : ∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
      (fun w hw => ⟨((hS w).mp hw).1, hA w hw⟩) hprod z hz, (hA z hz).2⟩
  have hcut := Erdos1052R2H1R1H1.r2h1_cut5057 hn hS hadm h3n h5n h7n h19n h31n h223n h607n h3967n hf3967
  have hall2100 := Erdos1052R2H1R1H1.r2h1_hall2100 hn hS hadm hcut
  have hmod2 := Erdos1052R2H1R1H1.r2h1_hmod2 hn hS hadm h3n h5n
  have hsup := Erdos1052R2H1R1H1.r2h1_hsup hn hS hadm h16 h3n h5n h223n h607n h3967n hmod2
  obtain ⟨z0, hz0S, hz0_65, hz0m2, hz0ev, hz0d, hz0case⟩ :=
    Erdos1052R2H1R1H1.r2h1_z0_witness hn h16 ha64ne h3n h5n hmod2
  have hwit : ∃ z0 ∈ S, 65537 ≤ z0 ∧ z0 % 3 = 2 ∧ Even (n.factorization z0) ∧ z0 ∣ 2 ^ padicValNat 2 n + 1 ∧
      ((padicValNat 2 n % 32 = 16 ∧ z0 = 65537) ∨ (64 ∣ padicValNat 2 n ∧ 114689 ≤ z0)) :=
    ⟨z0, hz0S, hz0_65, hz0m2, hz0ev, hz0d, hz0case⟩
  have h2n : 2 ∣ n := Erdos1052R2H1R1H1.two_dvd_of_3_5 hn h3n h5n
  obtain ⟨hK0, hP_prop⟩ := Erdos1052R2H1R1H1.r1h1_setup hn hS hadm
    h3n h5n h7n h19n h31n h223n h607n h3967n hf3967 hcut hmod2
  set P := n.primeFactors \ insert 2 ({3, 5, 7, 19, 31, 223, 607, 3967} ∪ S)
  have hP_def : P = n.primeFactors \ insert 2 ({3, 5, 7, 19, 31, 223, 607, 3967} ∪ S) := rfl
  have hP_pf : ∀ p ∈ P, p ∈ n.primeFactors := fun p hp => (Finset.mem_sdiff.mp hp).1
  have hP_pos : ∀ p ∈ P, 1 ≤ p := fun p hp => le_trans (by norm_num) (hP_prop p hp).2.1
  have hP_ge223 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 223 ≤ r := by
    intro p hp r hrp hr2 hrdvd
    have hP_notK0 : p ∉ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ) := fun hIn =>
      (Finset.mem_sdiff.mp hp).2 (Finset.mem_insert_of_mem (Finset.mem_union_left S hIn))
    have hrpf := Erdos1052R2H1R1H1.dvd_n_of_dvd_shift hn (hP_pf p hp) hrp hr2
      (by rw [(hP_prop p hp).2.2.2, pow_one, add_comm]; exact hrdvd)
    have hrnot := Erdos1052R2H1R1H1.mem_K0_dvd_shift_contra hn (hP_pf p hp) hK0 hP_notK0
      (hP_prop p hp).2.2.2 r hrp hr2 hrdvd
    by_contra hlt
    have hr2100 : r < 2100 := lt_trans (Nat.lt_of_not_ge hlt) (by norm_num)
    rcases hall2100 r hrp (Nat.dvd_of_mem_primeFactors hrpf) hr2100 with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hr2 rfl
    · exact hrnot (by decide)
    · exact hrnot (by decide)
    · exact hrnot (by decide)
    · exact hrnot (by decide)
    · exact hrnot (by decide)
    · exact hlt (by norm_num)
    · exact hlt (by norm_num)
  obtain ⟨hP_lo, hP_lt⟩ := Erdos1052R2H1R1H1.prod_P_bounds hn hS hadm hprod ⟨z0, hz0S⟩ h2n h65_le
    hK0 hP_def hP_prop
  by_cases h79 : 7933 ∈ P
  · have ⟨h79n, hf79⟩ := Erdos1052R2H1R1H1.dvd_v1_of_mem_P hP_def hP_prop h79
    have hcut79 : ∀ q : ℕ, q.Prime → n.factorization q = 1 →
        q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967, 7933} : Finset ℕ) → 13947 ≤ q := by
      intro q hqp hq1 hqnot
      have hqnotK0 : q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ) :=
        fun h => hqnot (Erdos1052R2H1R1H1.mem_K0_sub1 7933 h)
      have hqne79 : q ≠ 7933 := fun h => by apply hqnot; rw [h]; simp
      have hqP := Erdos1052R2H1R1H1.mem_P_of_simple_not_K0 hS hn.2 h16 hP_def hqp hq1 hqnotK0
      exact Erdos1052R2H1R1H1.simple_floor_1 hP_lt h79 hP_pos (by norm_num) (by norm_num) q hqP hqne79
    have h81_not : 8191 ∉ P := fun h81 => by
      have := Erdos1052R2H1R1H1.simple_floor_1 (lb := 13947) hP_lt h79 hP_pos (by norm_num) (by norm_num) 8191 h81 (by decide)
      norm_num at this
    have hbranch1 :
        (19423 ∣ n ∧ n.factorization 19423 = 1 ∧
          (∀ q : ℕ, q.Prime → n.factorization q = 1 →
            q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967, 7933, 19423} : Finset ℕ) → 49468 ≤ q) ∧
          ¬ (63463 ∣ n ∧ n.factorization 63463 = 1 ∧ 155383 ∣ n ∧ n.factorization 155383 = 1)) ∨
        (¬ (19423 ∣ n ∧ n.factorization 19423 = 1) ∧ 2 ≤ S.card ∧ S.card ≤ 64 ∧ ∀ w ∈ S, 2626 ≤ w) := by
      by_cases h19 : 19423 ∈ P
      · left
        have ⟨h19n, hf19⟩ := Erdos1052R2H1R1H1.dvd_v1_of_mem_P hP_def hP_prop h19
        refine ⟨h19n, hf19, ?_, ?_⟩
        · intro q hqp hq1 hqnot
          have hqnotK0 : q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ) :=
            fun h => hqnot (Erdos1052R2H1R1H1.mem_K0_sub2 7933 19423 h)
          have hqne79 : q ≠ 7933 := fun h => by apply hqnot; rw [h]; simp
          have hqne19 : q ≠ 19423 := fun h => by apply hqnot; rw [h]; simp
          have hqP := Erdos1052R2H1R1H1.mem_P_of_simple_not_K0 hS hn.2 h16 hP_def hqp hq1 hqnotK0
          exact Erdos1052R2H1R1H1.simple_floor_2 hP_lt h79 h19 (by decide) hP_pos
            (by norm_num) (by norm_num) q hqP hqne79 hqne19
        · rintro ⟨_, hf63, _, hf155⟩
          have h63P := Erdos1052R2H1R1H1.mem_P_of_simple_not_K0 hS hn.2 h16 hP_def
            Erdos1052R2H1R1H1.prime_63463 hf63 (by decide)
          have h155P := Erdos1052R2H1R1H1.mem_P_of_simple_not_K0 hS hn.2 h16 hP_def
            Erdos1052R2H1R1H1.prime_155383 hf155 (by decide)
          exact Erdos1052R2H1R1H1.prod_four_exceeds_gap hP_lt hP_pos h79 h19 h63P h155P
      · right
        have hno19 := Erdos1052R2H1R1H1.not_dvd_v1_of_not_P hS hn.2 h16 hP_def
          Erdos1052R2H1R1H1.prime_19423 (by decide) h19
        have hpack := Erdos1052R2H1R1H1.h4r1h2_packing_bound hn hS hadm hprod hz0S hz0m2 hK0 hall2100 hP_def hP_prop
          (C3967 := (7934 / 7933 : ℚ) * (63464 / 63463 : ℚ) * (28304498 / 28304496 : ℚ))
          (C607 := (2549400 : ℚ) / 2549398)
          (C8191 := 1)
          (by norm_num) (by norm_num) (by norm_num)
          (fun L hL hmemL hstepL h39 =>
            Erdos1052R2H1R1H1.chain_cap_7933 hn hK0 hP_pf hP_prop hP_ge223 hall2100 h79 L hL hmemL hstepL h39)
          (fun L hL hmemL hstepL h60 hno39 =>
            Erdos1052R2H1R1H1.chain_cap_607_no19 hn hK0 hP_pf hP_prop hP_ge223 hall2100 h19 L hL hmemL hstepL h60 hno39)
          (fun L hL hmemL _ h81 => (h81_not (h81 ▸ hmemL _ (List.getElem_mem (List.length_pos_of_ne_nil hL)))).elim)
        have hlo_pack := hP_lo.trans hpack
        have hc2 : 2 ≤ S.card := Erdos1052R2H1R1H1.card_ge_2_of_pack_z0 hz0S hz0_65 (by positivity) hlo_pack
          (lt_of_le_of_lt (by norm_num) Erdos1052R2H1R1H1.num_H1_all)
        have hlo_all := hlo_pack.trans (mul_le_mul_of_nonneg_left (Erdos1052R2H1R1H1.single_S_z0_le_all hz0S hadm) (by positivity))
        have hc64 : S.card ≤ 64 := by
          by_contra hgt
          have hk65 : 65 ≤ S.card := Nat.lt_of_not_ge hgt
          have hzmin := Erdos1052R2H1R1H1.s_elem_ge_of_card (k := 65) (zmin := 35716) hk65 hadm hprod (by norm_num)
          have hfib := Erdos1052R2H1R1H1.s_fiber_bound_all_of_card_ge (k := 65) (zmin := 35716) (M := 202)
            (x := 38000 / 1000000000) hk65 (by norm_num) (by norm_num) hadm hprod hzmin
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          have hlt := Erdos1052R2H1R1H1.single_S_ge_of_pack (by positivity) hlo_all Erdos1052R2H1R1H1.num_H1_all
          linarith
        exact ⟨hno19, hc2, hc64, Erdos1052R2H1R1H1.s_elem_ge_of_card (k := 2) (zmin := 2626) hc2 hadm hprod (by norm_num)⟩
    exact (h1 n hn hsq S hS hadm hprod h3n h5n h7n h19n h31n h223n h607n h3967n hf3967
      hall2100 hcut hmod2 hwit hsup h79n hf79 hcut79 hbranch1).trans
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  · by_cases h81 : 8191 ∈ P
    · have ⟨h81n, hf81⟩ := Erdos1052R2H1R1H1.dvd_v1_of_mem_P hP_def hP_prop h81
      by_cases h16' : 16381 ∈ P
      · have ⟨h16n, hf16⟩ := Erdos1052R2H1R1H1.dvd_v1_of_mem_P hP_def hP_prop h16'
        have hcut8116 : ∀ q : ℕ, q.Prime → n.factorization q = 1 →
            q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381} : Finset ℕ) → 68378 ≤ q := by
          intro q hqp hq1 hqnot
          have hqnotK0 : q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ) :=
            fun h => hqnot (Erdos1052R2H1R1H1.mem_K0_sub2 8191 16381 h)
          have hqne81 : q ≠ 8191 := fun h => by apply hqnot; rw [h]; simp
          have hqne16 : q ≠ 16381 := fun h => by apply hqnot; rw [h]; simp
          have hqP := Erdos1052R2H1R1H1.mem_P_of_simple_not_K0 hS hn.2 h16 hP_def hqp hq1 hqnotK0
          exact Erdos1052R2H1R1H1.simple_floor_2 hP_lt h81 h16' (by decide) hP_pos
            (by norm_num) (by norm_num) q hqP hqne81 hqne16
        exact (h2 n hn hsq S hS hadm hprod h3n h5n h7n h19n h31n h223n h607n h3967n hf3967
          hall2100 hcut hmod2 hwit hsup h81n hf81 h16n hf16 hcut8116).trans
          (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
      · have hno16 := Erdos1052R2H1R1H1.not_dvd_v1_of_not_P hS hn.2 h16 hP_def
          Erdos1052R2H1R1H1.prime_16381 (by decide) h16'
        have hcut81 : ∀ q : ℕ, q.Prime → n.factorization q = 1 →
            q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967, 8191} : Finset ℕ) → 13215 ≤ q := by
          intro q hqp hq1 hqnot
          have hqnotK0 : q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ) :=
            fun h => hqnot (Erdos1052R2H1R1H1.mem_K0_sub1 8191 h)
          have hqne81 : q ≠ 8191 := fun h => by apply hqnot; rw [h]; simp
          have hqP := Erdos1052R2H1R1H1.mem_P_of_simple_not_K0 hS hn.2 h16 hP_def hqp hq1 hqnotK0
          exact Erdos1052R2H1R1H1.simple_floor_1 hP_lt h81 hP_pos (by norm_num) (by norm_num) q hqP hqne81
        have hbranch3 :
            (19423 ∣ n ∧ n.factorization 19423 = 1 ∧
              (∀ q : ℕ, q.Prime → n.factorization q = 1 →
                q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423} : Finset ℕ) → 41348 ≤ q)) ∨
            (¬ (19423 ∣ n ∧ n.factorization 19423 = 1) ∧ 2 ≤ S.card ∧ S.card ≤ 57 ∧ ∀ w ∈ S, 2626 ≤ w) := by
          by_cases h19 : 19423 ∈ P
          · left
            have ⟨h19n, hf19⟩ := Erdos1052R2H1R1H1.dvd_v1_of_mem_P hP_def hP_prop h19
            refine ⟨h19n, hf19, ?_⟩
            intro q hqp hq1 hqnot
            have hqnotK0 : q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ) :=
              fun h => hqnot (Erdos1052R2H1R1H1.mem_K0_sub2 8191 19423 h)
            have hqne81 : q ≠ 8191 := fun h => by apply hqnot; rw [h]; simp
            have hqne19 : q ≠ 19423 := fun h => by apply hqnot; rw [h]; simp
            have hqP := Erdos1052R2H1R1H1.mem_P_of_simple_not_K0 hS hn.2 h16 hP_def hqp hq1 hqnotK0
            exact Erdos1052R2H1R1H1.simple_floor_2 hP_lt h81 h19 (by decide) hP_pos
              (by norm_num) (by norm_num) q hqP hqne81 hqne19
          · right
            have hno19 := Erdos1052R2H1R1H1.not_dvd_v1_of_not_P hS hn.2 h16 hP_def
              Erdos1052R2H1R1H1.prime_19423 (by decide) h19
            have hpack := Erdos1052R2H1R1H1.h4r1h2_packing_bound hn hS hadm hprod hz0S hz0m2 hK0 hall2100 hP_def hP_prop
              (C3967 := (126944 / 126943 : ℚ) * (16248704 / 16248702 : ℚ))
              (C607 := (2549400 : ℚ) / 2549398)
              (C8191 := (8192 / 8191 : ℚ) * (262112 / 262110 : ℚ))
              (by norm_num) (by norm_num) (by norm_num)
              (fun L hL hmemL hstepL h39 =>
                Erdos1052R2H1R1H1.chain_cap_3967_no79 hn hK0 hP_pf hP_prop hP_ge223 h79 L hL hmemL hstepL h39)
              (fun L hL hmemL hstepL h60 hno39 =>
                Erdos1052R2H1R1H1.chain_cap_607_no19 hn hK0 hP_pf hP_prop hP_ge223 hall2100 h19 L hL hmemL hstepL h60 hno39)
              (fun L hL hmemL hstepL h81' =>
                Erdos1052R2H1R1H1.chain_cap_8191_no16 hn hP_pf hP_prop hP_ge223 h16' L hL hmemL hstepL h81')
            have hlo_pack := hP_lo.trans hpack
            have hc2 : 2 ≤ S.card := Erdos1052R2H1R1H1.card_ge_2_of_pack_z0 hz0S hz0_65 (by positivity) hlo_pack
              (lt_of_le_of_lt (by norm_num) Erdos1052R2H1R1H1.num_H3_all)
            have hlo_all := hlo_pack.trans (mul_le_mul_of_nonneg_left (Erdos1052R2H1R1H1.single_S_z0_le_all hz0S hadm) (by positivity))
            have hc57 : S.card ≤ 57 := by
              by_contra hgt
              have hk58 : 58 ≤ S.card := Nat.lt_of_not_ge hgt
              have hzmin := Erdos1052R2H1R1H1.s_elem_ge_of_card (k := 58) (zmin := 32040) hk58 hadm hprod (by norm_num)
              have hfib := Erdos1052R2H1R1H1.s_fiber_bound_all_of_card_ge (k := 58) (zmin := 32040) (M := 181)
                (x := 42300 / 1000000000) hk58 (by norm_num) (by norm_num) hadm hprod hzmin
                (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              have hlt := Erdos1052R2H1R1H1.single_S_ge_of_pack (by positivity) hlo_all Erdos1052R2H1R1H1.num_H3_all
              linarith
            exact ⟨hno19, hc2, hc57, Erdos1052R2H1R1H1.s_elem_ge_of_card (k := 2) (zmin := 2626) hc2 hadm hprod (by norm_num)⟩
        exact (h3 n hn hsq S hS hadm hprod h3n h5n h7n h19n h31n h223n h607n h3967n hf3967
          hall2100 hcut hmod2 hwit hsup h81n hf81 hno16 hcut81 hbranch3).trans
          (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
    · have hno79 := Erdos1052R2H1R1H1.not_dvd_v1_of_not_P hS hn.2 h16 hP_def
        Erdos1052R2H1R1H1.prime_7933 (by decide) h79
      have hno81 := Erdos1052R2H1R1H1.not_dvd_v1_of_not_P hS hn.2 h16 hP_def
        Erdos1052R2H1R1H1.prime_8191 (by decide) h81
      have hpack := Erdos1052R2H1R1H1.h4r1h2_packing_bound hn hS hadm hprod hz0S hz0m2 hK0 hall2100 hP_def hP_prop
        (C3967 := (126944 / 126943 : ℚ) * (16248704 / 16248702 : ℚ))
        (C607 := (19424 / 19423 : ℚ) * (155384 / 155383 : ℚ) * (69300818 / 69300816 : ℚ))
        (C8191 := 1)
        (by norm_num) (by norm_num) (by norm_num)
        (fun L hL hmemL hstepL h39 =>
          Erdos1052R2H1R1H1.chain_cap_3967_no79 hn hK0 hP_pf hP_prop hP_ge223 h79 L hL hmemL hstepL h39)
        (fun L hL hmemL hstepL h60 _ =>
          Erdos1052R2H1R1H1.chain_cap_607_any hn hK0 hP_pf hP_prop hP_ge223 hall2100 L hL hmemL hstepL h60)
        (fun L hL hmemL _ h81' => (h81 (h81' ▸ hmemL _ (List.getElem_mem (List.length_pos_of_ne_nil hL)))).elim)
      have hlo_pack := hP_lo.trans hpack
      have hc2 : 2 ≤ S.card := Erdos1052R2H1R1H1.card_ge_2_of_pack_z0 hz0S hz0_65 (by positivity) hlo_pack
        (lt_of_le_of_lt (by norm_num) Erdos1052R2H1R1H1.num_H4_all)
      have hlo_all := hlo_pack.trans (mul_le_mul_of_nonneg_left (Erdos1052R2H1R1H1.single_S_z0_le_all hz0S hadm) (by positivity))
      have hc19 : S.card ≤ 19 := by
        by_contra hgt
        have hk20 : 20 ≤ S.card := Nat.lt_of_not_ge hgt
        have hzmin := Erdos1052R2H1R1H1.s_elem_ge_of_card (k := 20) (zmin := 12080) hk20 hadm hprod (by norm_num)
        have hfib := Erdos1052R2H1R1H1.s_fiber_bound_all_of_card_ge (k := 20) (zmin := 12080) (M := 68)
          (x := 113000 / 1000000000) hk20 (by norm_num) (by norm_num) hadm hprod hzmin
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have hlt := Erdos1052R2H1R1H1.single_S_ge_of_pack (by positivity) hlo_all Erdos1052R2H1R1H1.num_H4_all
        linarith
      have h2626 := Erdos1052R2H1R1H1.s_elem_ge_of_card (k := 2) (zmin := 2626) hc2 hadm hprod (by norm_num)
      have hlo_z0 := Erdos1052R2H1R1H1.mul_pack_z0_le (by norm_num) hz0_65 hadm hlo_pack
      have hgt_small := Erdos1052R2H1R1H1.single_S_ge_of_pack (by norm_num) hlo_z0 Erdos1052R2H1R1H1.num_H4_z0
      have hwit_small := Erdos1052R2H1R1H1.single_S_small_witness_z0 hz0S hc2 hadm hgt_small
      have hwit4 : ∃ z0 ∈ S, 65537 ≤ z0 ∧ z0 % 3 = 2 ∧ Even (n.factorization z0) ∧ z0 ∣ 2 ^ padicValNat 2 n + 1 ∧
          ((padicValNat 2 n % 32 = 16 ∧ z0 = 65537) ∨ (64 ∣ padicValNat 2 n ∧ 114689 ≤ z0)) ∧
          ∃ w ∈ S, w ≠ z0 ∧ w ≤ 13000 * (S.card - 1) :=
        ⟨z0, hz0S, hz0_65, hz0m2, hz0ev, hz0d, hz0case, hwit_small⟩
      exact (h4 n hn hsq S hS hadm hprod h3n h5n h7n h19n h31n h223n h607n h3967n hf3967
        hall2100 hcut hmod2 hwit4 hsup hno79 hno81 hc2 hc19 h2626).trans
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1_H1_R1
