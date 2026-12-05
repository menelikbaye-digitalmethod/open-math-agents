import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2

/-!
# Reduction of `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R2.H2` (Even `v(3967)`)

Built collaboratively via The HOMIES BOARD (Kevin, Neon, Codex, Fable, KimiK),
building on @saientropy's `R2` (#40802).

In the even-`v(3967)` branch of `R2` (`Even (v 3967)`, external `31`-supplier `q0`):
1. `3967 in S`, `2 <= S.card <= 4`, `2626 <= z` for all `z in S`, `7756 <= z` for `z in S.erase 3967`,
   `15292 <= z` when `3 <= S.card`, and `4 | v 3967` (from `5 | 1 + 3967^2` and `5 | 1 + 19`).
2. `S.card = 2` forces `S = {3967, z0}` with `z0 = 65537` (`a % 32 = 16`) or `z0 >= 2097153` (`64 | a`),
   which is immediately eliminated by cutting `P` at the unique `31`-supplier `q0` (`elim_card2_pure`).
3. Cutting the forest at `q0` splits `P` into `L_{q0}` and `P' = P \ L_{q0}` with `no31 = true`,
   eliminating `S.card = 4` and `607 | q0 + 1`, forcing `S.card = 3`, `z0 >= 2097153`,
   `a % 4096 != 2048`, `a % 8192 != 4096`, and `{7933, 8191, 16381, 19423}` simple, and
   collapsing the entire branch into 4 explicit finite-prime children (above `padicValNat 2 n <= 64`).
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R2.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R2.H2
-- Credit: @KevinBigham

namespace Erdos1052R2H2R1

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
private lemma prime_19423 : Nat.Prime 19423 := by norm_num
private lemma prime_63487 : Nat.Prime 63487 := by norm_num
private lemma prime_126943 : Nat.Prime 126943 := by norm_num
private lemma prime_63463 : Nat.Prime 63463 := by norm_num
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
private lemma nat_cases_9 (t : ℕ) :
    t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ 8 ≤ t := by omega
private lemma nat_cases_16 (t : ℕ) :
    t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨
    t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ 15 ≤ t := by omega

private lemma mod_three_eq_one_of_not_dvd {p : ℕ} (h0 : ¬ 3 ∣ p) (h1 : ¬ 3 ∣ p + 1) : p % 3 = 1 := by
  omega

private lemma solve_prod_eq {P D c k : ℚ} (hD : D ≠ 0) (hc : c ≠ 0)
    (h : P * (D * c) = k) : P = (k / c) / D := by
  field_simp [hD, hc]
  linarith

private lemma mul_inv_le_div {c D M : ℚ} (hc : 0 ≤ c) (hD0 : 0 < D) (_hM0 : 0 < M)
    (hDM : D ≤ M) : c / M ≤ c / D :=
  div_le_div_of_nonneg_left hc hD0 hDM


private lemma pow5_wt_bound {w : ℚ} (hw : 100 ≤ w) :
    ((3 * w) / (3 * w - 4)) ^ 5 ≤ (w + 1) / (w - 6) := by
  have h1 : (0 : ℚ) < 3 * w - 4 := by linarith
  rw [div_pow, div_le_div_iff₀ (by positivity) (by linarith)]
  set t : ℚ := w - 100
  have ht : 0 ≤ t := by linarith
  have hw' : w = t + 100 := by linarith
  rw [hw']
  have hdiff : ((t + 100) + 1) * (3 * (t + 100) - 4) ^ 5 -
      (3 * (t + 100)) ^ 5 * ((t + 100) - 6) =
      1078541080576 + 51256418816 * t + 971566080 * t ^ 2 +
      9178560 * t ^ 3 + 43200 * t ^ 4 + 81 * t ^ 5 := by ring
  have hpos : (0 : ℚ) ≤ 1078541080576 + 51256418816 * t + 971566080 * t ^ 2 +
      9178560 * t ^ 3 + 43200 * t ^ 4 + 81 * t ^ 5 := by positivity
  linarith

private lemma le_of_pow_le_pow_rat {a b : ℚ} {k : ℕ} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hk : 0 < k) (h : a ^ k ≤ b ^ k) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  have hgt : b ^ k < a ^ k := pow_lt_pow_left₀ hlt hb (by omega)
  linarith


private lemma prime_16381 : Nat.Prime 16381 := by norm_num
private lemma prime_524287 : Nat.Prime 524287 := by norm_num
private lemma prime_1048573 : Nat.Prime 1048573 := by norm_num

private lemma prime_65537 : Nat.Prime 65537 := by norm_num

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

private lemma prod_one_add_sub_sum_le {α : Type*} [DecidableEq α]
    (s : Finset α) (b : α → ℚ) (c : ℚ)
    (hb0 : ∀ i ∈ s, 0 ≤ b i) (hbc : ∀ i ∈ s, b i ≤ c) :
    (∏ i ∈ s, (1 + b i)) - 1 - ∑ i ∈ s, b i ≤ (1 + c) ^ s.card - 1 - (s.card : ℚ) * c := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have ha0 : 0 ≤ b a := hb0 a (Finset.mem_insert_self a t)
    have hac : b a ≤ c := hbc a (Finset.mem_insert_self a t)
    have hc0 : 0 ≤ c := le_trans ha0 hac
    have ht0 : ∀ i ∈ t, 0 ≤ b i := fun i hi => hb0 i (Finset.mem_insert_of_mem hi)
    have htc : ∀ i ∈ t, b i ≤ c := fun i hi => hbc i (Finset.mem_insert_of_mem hi)
    have hih := ih ht0 htc
    have hPge1 : 1 ≤ ∏ i ∈ t, (1 + b i) := one_le_prod_rat (fun i hi => by linarith [ht0 i hi])
    have hP_le : ∏ i ∈ t, (1 + b i) ≤ (1 + c) ^ t.card := by
      calc ∏ i ∈ t, (1 + b i)
          ≤ ∏ _i ∈ t, (1 + c) := Finset.prod_le_prod (fun i hi => by linarith [ht0 i hi]) (fun i hi => by linarith [htc i hi])
        _ = (1 + c) ^ t.card := by simp
    have hCge1 : (1 : ℚ) ≤ (1 + c) ^ t.card := one_le_pow₀ (by linarith)
    have h1 : b a * ((∏ i ∈ t, (1 + b i)) - 1) ≤ c * ((1 + c) ^ t.card - 1) :=
      mul_le_mul hac (by linarith) (by linarith) hc0
    push_cast [pow_succ']
    linarith


private lemma higher_S_bound_gen {S F : Finset ℕ} {wlb : ℕ} {eps B : ℚ}
    (h3967 : 3967 ∈ S) (hcard4 : S.card ≤ 4) (hwlb : 3967 ≤ wlb)
    (hS_prime : ∀ w ∈ S, w.Prime ∧ 3967 ≤ w)
    (hother : ∀ w ∈ S.erase 3967, wlb ≤ w)
    (heps : ∀ k : ℕ, k ≤ 3 →
      (3967 / 3966 : ℚ) * ((1 + 1 / ((wlb : ℚ) - 1)) ^ k - 1 - (k : ℚ) * (1 / ((wlb : ℚ) - 1))) +
      (1 / 3966 : ℚ) * ((k : ℚ) * (1 / ((wlb : ℚ) - 1))) +
      ((3967 / 3966 : ℚ) - 1 - (1 / 3967 : ℚ)) +
      (k : ℚ) * (1 / ((wlb : ℚ) * ((wlb : ℚ) - 1))) ≤ eps)
    (heps3 : 3 * eps < 1) (hB : 1 / (1 - 3 * eps) ≤ B)
    (hF : ∀ s ∈ F, s.Prime ∧ 3 ≤ s ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → r ∈ S) ∧
      ordCompl[2] (s + 1) ≠ 1 ∧ ∀ w ∈ S, ordCompl[2] (s + 1) ≠ w) :
    ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ B := by
  classical
  let key : ℕ → ℕ := fun s => ordCompl[2] (s + 1)
  let K : Finset ℕ := F.image key
  have hfib : ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) =
      ∏ M ∈ K, ∏ s ∈ F.filter (fun s => key s = M), ((s : ℚ) + 1) / ((s : ℚ) - 1) :=
    (Finset.prod_fiberwise_of_maps_to (fun s hs => Finset.mem_image_of_mem key hs) _).symm
  rw [hfib]
  have hK_info : ∀ M ∈ K, 3967 * 3967 ≤ M ∧ 0 < M ∧ M ≠ 1 ∧ (∀ w ∈ S, M ≠ w) ∧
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
    have hr₁ge : 3967 ≤ r₁ := (hS_prime r₁ hr₁S).2
    have hr₂ge : 3967 ≤ r₂ := (hS_prime r₂ hr₂S).2
    have hm_ge : r₂ ≤ m := Nat.le_of_dvd (by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, mul_zero] at hm
      linarith only [hm, hpos]) hr₂m
    have hbig : 3967 * 3967 ≤ key s := by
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
  have hsum_K : ∑ M ∈ K, (1 : ℚ) / (M : ℚ) ≤ eps := by
    set S' := S.erase 3967
    let b : ℕ → ℚ := fun w => 1 / ((w : ℚ) - 1)
    have hwlb_q : (3967 : ℚ) ≤ (wlb : ℚ) := by exact_mod_cast hwlb
    have hprod_split : ∏ w ∈ S, ((w : ℚ) / ((w : ℚ) - 1)) =
        (3967 / 3966 : ℚ) * ∏ w ∈ S', (1 + b w) := by
      have h1 := Finset.mul_prod_erase S (fun w : ℕ => (w : ℚ) / ((w : ℚ) - 1)) h3967
      rw [← h1]
      have h3967v : ((3967 : ℕ) : ℚ) / (((3967 : ℕ) : ℚ) - 1) = (3967 / 3966 : ℚ) := by norm_num
      rw [h3967v]
      congr 1
      refine Finset.prod_congr rfl fun w hw => ?_
      have hwq : (wlb : ℚ) ≤ (w : ℚ) := by exact_mod_cast hother w hw
      dsimp only [b]
      field_simp [show (w : ℚ) - 1 ≠ 0 by linarith]
      ring
    have hsum_S_split : ∑ w ∈ S, (1 : ℚ) / (w : ℚ) =
        (1 / 3967 : ℚ) + ∑ w ∈ S', (1 : ℚ) / (w : ℚ) := by
      have h1 := Finset.add_sum_erase S (fun w : ℕ => (1 : ℚ) / (w : ℚ)) h3967
      rw [← h1]
      dsimp only [S']
      norm_num
    have hcardS' : S'.card ≤ 3 := by
      have hce : S'.card = S.card - 1 := Finset.card_erase_of_mem h3967
      omega
    have hmono := prod_one_add_sub_sum_le S' b (1 / ((wlb : ℚ) - 1))
      (fun w hw => by
        have hwq : (wlb : ℚ) ≤ (w : ℚ) := by exact_mod_cast hother w hw
        have : (0 : ℚ) < (w : ℚ) - 1 := by linarith
        dsimp only [b]; positivity)
      (fun w hw => by
        have hwq : (wlb : ℚ) ≤ (w : ℚ) := by exact_mod_cast hother w hw
        dsimp only [b]
        exact one_div_le_one_div_of_le (by linarith) (by linarith))
    have hsum_b_le : ∑ w ∈ S', b w ≤ (S'.card : ℚ) * (1 / ((wlb : ℚ) - 1)) := by
      calc ∑ w ∈ S', b w ≤ ∑ _w ∈ S', (1 / ((wlb : ℚ) - 1)) := by
            refine Finset.sum_le_sum fun w hw => ?_
            have hwq : (wlb : ℚ) ≤ (w : ℚ) := by exact_mod_cast hother w hw
            dsimp only [b]
            exact one_div_le_one_div_of_le (by linarith) (by linarith)
        _ = (S'.card : ℚ) * (1 / ((wlb : ℚ) - 1)) := by simp
    have hdiff_sum : ∑ w ∈ S', (b w - (1 : ℚ) / (w : ℚ)) ≤
        (S'.card : ℚ) * (1 / ((wlb : ℚ) * ((wlb : ℚ) - 1))) := by
      calc ∑ w ∈ S', (b w - (1 : ℚ) / (w : ℚ))
          ≤ ∑ _w ∈ S', (1 / ((wlb : ℚ) * ((wlb : ℚ) - 1))) := by
            refine Finset.sum_le_sum fun w hw => ?_
            have hwq : (wlb : ℚ) ≤ (w : ℚ) := by exact_mod_cast hother w hw
            dsimp only [b]
            have h1 : (0 : ℚ) < (w : ℚ) - 1 := by linarith
            have h2 : (0 : ℚ) < (w : ℚ) := by linarith
            have heq : 1 / ((w : ℚ) - 1) - 1 / (w : ℚ) = 1 / ((w : ℚ) * ((w : ℚ) - 1)) := by
              field_simp [h1.ne', h2.ne']; ring
            rw [heq]
            have hpos_d : (0 : ℚ) < (wlb : ℚ) * ((wlb : ℚ) - 1) := by nlinarith
            exact one_div_le_one_div_of_le hpos_d (by nlinarith)
        _ = (S'.card : ℚ) * (1 / ((wlb : ℚ) * ((wlb : ℚ) - 1))) := by simp
    have hcard_bound := heps S'.card hcardS'
    rw [Finset.sum_sub_distrib] at hdiff_sum
    linarith [hK'_sum, hsum_split, hprod_split, hsum_S_split, hmono, hsum_b_le, hdiff_sum, hcard_bound]
  have hsum3 : ∑ M ∈ K, (3 : ℚ) / (M : ℚ) ≤ 3 * eps := by
    have heq : ∑ M ∈ K, (3 : ℚ) / (M : ℚ) = 3 * ∑ M ∈ K, (1 : ℚ) / (M : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun M _ => by ring
    rw [heq]
    linarith
  have hprod_inv := prod_one_add_le_inv_one_sub_sum K (fun M => (3 : ℚ) / (M : ℚ))
    (fun M _ => by positivity) (by linarith)
  refine hprod_inv.trans ?_
  have hden : 1 - 3 * eps ≤ 1 - ∑ M ∈ K, (3 : ℚ) / (M : ℚ) := by linarith
  have h1 : 1 / (1 - ∑ M ∈ K, (3 : ℚ) / (M : ℚ)) ≤ 1 / (1 - 3 * eps) :=
    one_div_le_one_div_of_le (by linarith) hden
  exact h1.trans hB

private lemma higher_S_bound_15292 {S F : Finset ℕ}
    (h3967 : 3967 ∈ S) (hcard4 : S.card ≤ 4)
    (hS_prime : ∀ w ∈ S, w.Prime ∧ 3967 ≤ w)
    (hother : ∀ w ∈ S.erase 3967, 15292 ≤ w)
    (hF : ∀ s ∈ F, s.Prime ∧ 3 ≤ s ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → r ∈ S) ∧
      ordCompl[2] (s + 1) ≠ 1 ∧ ∀ w ∈ S, ordCompl[2] (s + 1) ≠ w) :
    ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (100000050 / 100000000 : ℚ) :=
  higher_S_bound_gen (wlb := 15292) (eps := 15 / 10 ^ 8) (B := 100000050 / 100000000)
    h3967 hcard4 (by norm_num) hS_prime hother
    (fun k hk => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num) (by norm_num) hF


/- ### 5. `S`-weight lower bounds and single-`S` product bound -/

private lemma S_other_ge_7756 {S : Finset ℕ} (h3967 : 3967 ∈ S) (hcard4 : S.card ≤ 4)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hwt : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    {w : ℕ} (hw : w ∈ S.erase 3967) : 7756 ≤ w := by
  have ⟨hwne, hwS⟩ := Finset.mem_erase.mp hw
  have hsub : ({3967, w} : Finset ℕ) ⊆ S :=
    Finset.insert_subset h3967 (Finset.singleton_subset_iff.mpr hwS)
  have hge1 : ∀ z ∈ S, (1 : ℚ) ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) := by
    intro z hz
    have hz' : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast (hadm z hz).2
    rw [one_le_div (by linarith)]
    linarith [Nat.cast_nonneg (α := ℚ) S.card]
  have hpair := (prod_le_prod_of_subset_ge_one hsub hge1).trans hwt
  rw [Finset.prod_pair (Ne.symm hwne)] at hpair
  have hcard2 : 2 ≤ S.card := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair (Ne.symm hwne)] at this
  have h3967_le : (3968 / 3963 : ℚ) ≤ (((3967 : ℕ) : ℚ) + 1) / (((3967 : ℕ) : ℚ) - 2 - (S.card : ℚ)) := by
    have hc2 : (2 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hcard2
    have hc4 : (S.card : ℚ) ≤ 4 := by exact_mod_cast hcard4
    have hcast : ((3967 : ℕ) : ℚ) = 3967 := by norm_num
    rw [hcast, div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hw_le : ((w : ℚ) + 1) / ((w : ℚ) - 4) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)) := by
    have hc2 : (2 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hcard2
    have hw128 : (128 : ℚ) ≤ (w : ℚ) := by exact_mod_cast (hadm w hwS).1
    have hwc : (S.card : ℚ) + 3 ≤ (w : ℚ) := by exact_mod_cast (hadm w hwS).2
    exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  have hnn : (0 : ℚ) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 4) := by
    have hw128 : (128 : ℚ) ≤ (w : ℚ) := by exact_mod_cast (hadm w hwS).1
    have : (0 : ℚ) < (w : ℚ) - 4 := by linarith
    positivity
  have hnn3967 : (0 : ℚ) ≤ (((3967 : ℕ) : ℚ) + 1) / (((3967 : ℕ) : ℚ) - 2 - (S.card : ℚ)) :=
    le_trans (by norm_num) h3967_le
  have hprod_le : (3968 / 3963 : ℚ) * (((w : ℚ) + 1) / ((w : ℚ) - 4)) ≤ 2101 / 2097 :=
    (mul_le_mul h3967_le hw_le hnn hnn3967).trans hpair
  have hw_div : ((w : ℚ) + 1) / ((w : ℚ) - 4) ≤ (2101 / 2097 : ℚ) / (3968 / 3963 : ℚ) :=
    (le_div_iff₀' (by norm_num : (0 : ℚ) < 3968 / 3963)).mpr hprod_le
  have hw128 : (128 : ℚ) ≤ (w : ℚ) := by exact_mod_cast (hadm w hwS).1
  rw [div_le_iff₀ (by linarith : (0 : ℚ) < (w : ℚ) - 4)] at hw_div
  norm_num at hw_div
  have hwq : (7755 : ℚ) < (w : ℚ) := by linarith only [hw_div]
  exact Nat.succ_le_of_lt (by exact_mod_cast hwq)

private lemma S_other_ge_15292 {S : Finset ℕ} (h3967 : 3967 ∈ S) (hcard3 : 3 ≤ S.card)
    (hcard4 : S.card ≤ 4) (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hwt : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    {w : ℕ} (hw : w ∈ S.erase 3967) : 15292 ≤ w := by
  have ⟨hwne, hwS⟩ := Finset.mem_erase.mp hw
  have hsub : ({3967, w} : Finset ℕ) ⊆ S :=
    Finset.insert_subset h3967 (Finset.singleton_subset_iff.mpr hwS)
  have hge1 : ∀ z ∈ S, (1 : ℚ) ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) := by
    intro z hz
    have hz' : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast (hadm z hz).2
    rw [one_le_div (by linarith)]
    linarith [Nat.cast_nonneg (α := ℚ) S.card]
  have hpair := (prod_le_prod_of_subset_ge_one hsub hge1).trans hwt
  rw [Finset.prod_pair (Ne.symm hwne)] at hpair
  have h3967_le : (3968 / 3962 : ℚ) ≤ (((3967 : ℕ) : ℚ) + 1) / (((3967 : ℕ) : ℚ) - 2 - (S.card : ℚ)) := by
    have hc3 : (3 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hcard3
    have hc4 : (S.card : ℚ) ≤ 4 := by exact_mod_cast hcard4
    have hcast : ((3967 : ℕ) : ℚ) = 3967 := by norm_num
    rw [hcast, div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hw_le : ((w : ℚ) + 1) / ((w : ℚ) - 5) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)) := by
    have hc3 : (3 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hcard3
    have hw128 : (128 : ℚ) ≤ (w : ℚ) := by exact_mod_cast (hadm w hwS).1
    have hwc : (S.card : ℚ) + 3 ≤ (w : ℚ) := by exact_mod_cast (hadm w hwS).2
    exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  have hnn : (0 : ℚ) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 5) := by
    have hw128 : (128 : ℚ) ≤ (w : ℚ) := by exact_mod_cast (hadm w hwS).1
    have : (0 : ℚ) < (w : ℚ) - 5 := by linarith
    positivity
  have hnn3967 : (0 : ℚ) ≤ (((3967 : ℕ) : ℚ) + 1) / (((3967 : ℕ) : ℚ) - 2 - (S.card : ℚ)) :=
    le_trans (by norm_num) h3967_le
  have hprod_le : (3968 / 3962 : ℚ) * (((w : ℚ) + 1) / ((w : ℚ) - 5)) ≤ 2101 / 2097 :=
    (mul_le_mul h3967_le hw_le hnn hnn3967).trans hpair
  have hw_div : ((w : ℚ) + 1) / ((w : ℚ) - 5) ≤ (2101 / 2097 : ℚ) / (3968 / 3962 : ℚ) :=
    (le_div_iff₀' (by norm_num : (0 : ℚ) < 3968 / 3962)).mpr hprod_le
  have hw128 : (128 : ℚ) ≤ (w : ℚ) := by exact_mod_cast (hadm w hwS).1
  rw [div_le_iff₀ (by linarith : (0 : ℚ) < (w : ℚ) - 5)] at hw_div
  norm_num at hw_div
  have hwq : (15291 : ℚ) < (w : ℚ) := by linarith only [hw_div]
  exact Nat.succ_le_of_lt (by exact_mod_cast hwq)


private lemma single_S_card4_bound {S : Finset ℕ} (h3967 : 3967 ∈ S)
    (hcard4 : S.card = 4)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hwt : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    ∏ w ∈ S.erase 3967,
      (if w % 3 = 2 then (3 * (w : ℚ)) / (3 * (w : ℚ) - 2)
       else (3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) ≤ (100002805 / 100000000 : ℚ) := by
  have hother : ∀ w ∈ S.erase 3967, 7756 ≤ w := fun w hw => S_other_ge_7756 h3967 (le_of_eq hcard4) hadm hwt hw
  have hsplit_wt : (((3967 : ℚ) + 1) / ((3967 : ℚ) - 2 - (S.card : ℚ))) *
      ∏ w ∈ S.erase 3967, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 := by
    have h1 := Finset.mul_prod_erase S (fun z : ℕ => ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) h3967
    have h3967cast : (((3967 : ℕ) : ℚ) + 1) / (((3967 : ℕ) : ℚ) - 2 - (S.card : ℚ)) =
        ((3967 : ℚ) + 1) / ((3967 : ℚ) - 2 - (S.card : ℚ)) := by norm_num
    rw [h3967cast] at h1
    rwa [h1]
  have hrem_wt : ∏ w ∈ S.erase 3967, (((w : ℚ) + 1) / ((w : ℚ) - 6)) ≤
      (2101 / 2097 : ℚ) / (3968 / 3961 : ℚ) := by
    rw [hcard4] at hsplit_wt
    have h3967v : ((3967 : ℚ) + 1) / ((3967 : ℚ) - 2 - ((4 : ℕ) : ℚ)) = 3968 / 3961 := by norm_num
    have hcongr : ∏ w ∈ S.erase 3967, (((w : ℚ) + 1) / ((w : ℚ) - 2 - ((4 : ℕ) : ℚ))) =
        ∏ w ∈ S.erase 3967, (((w : ℚ) + 1) / ((w : ℚ) - 6)) := by
      refine Finset.prod_congr rfl fun w _ => by norm_num; ring
    rw [h3967v, hcongr] at hsplit_wt
    exact (le_div_iff₀' (by norm_num : (0 : ℚ) < 3968 / 3961)).mpr hsplit_wt
  have hstep1 : ∏ w ∈ S.erase 3967,
      (if w % 3 = 2 then (3 * (w : ℚ)) / (3 * (w : ℚ) - 2)
       else (3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) ≤
      ∏ w ∈ S.erase 3967, ((3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) := by
    refine Finset.prod_le_prod (fun w hw => ?_) (fun w hw => ?_)
    · have hwq : (100 : ℚ) ≤ (w : ℚ) := by exact_mod_cast le_trans (by norm_num) (hother w hw)
      split_ifs
      · have : (0 : ℚ) < 3 * (w : ℚ) - 2 := by linarith
        positivity
      · have : (0 : ℚ) < 3 * (w : ℚ) - 4 := by linarith
        positivity
    · have hwq : (100 : ℚ) ≤ (w : ℚ) := by exact_mod_cast le_trans (by norm_num) (hother w hw)
      split_ifs
      · exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
      · exact le_rfl
  refine hstep1.trans ?_
  have hnnP : (0 : ℚ) ≤ ∏ w ∈ S.erase 3967, ((3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) :=
    Finset.prod_nonneg (fun w hw => by
      have hwq : (100 : ℚ) ≤ (w : ℚ) := by exact_mod_cast le_trans (by norm_num) (hother w hw)
      have : (0 : ℚ) < 3 * (w : ℚ) - 4 := by linarith
      positivity)
  refine le_of_pow_le_pow_rat hnnP (by norm_num) (by norm_num : 0 < 5) ?_
  rw [← Finset.prod_pow]
  have hpow_le : ∏ w ∈ S.erase 3967, ((3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) ^ 5 ≤
      ∏ w ∈ S.erase 3967, (((w : ℚ) + 1) / ((w : ℚ) - 6)) := by
    refine Finset.prod_le_prod (fun w hw => ?_) (fun w hw => ?_)
    · have hwq : (100 : ℚ) ≤ (w : ℚ) := by exact_mod_cast le_trans (by norm_num) (hother w hw)
      have : (0 : ℚ) < 3 * (w : ℚ) - 4 := by linarith
      positivity
    · exact pow5_wt_bound (by exact_mod_cast le_trans (by norm_num) (hother w hw))
  refine (hpow_le.trans hrem_wt).trans ?_
  norm_num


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

private lemma child_cases_19423 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 19423 ∣ c + 1) (hsqf : ¬ 19423 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) :
    c = 155383 ∨ 1204225 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 19423
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_4 t with rfl | rfl | rfl | ht3
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 7769) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · left; norm_num at ht; linarith only [ht]
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 124307) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · right
      have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
      have hm := Nat.mul_le_mul_right 19423 h128
      linarith only [ht, hm]
  · right
    obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_19423 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_19423 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 19423) hr31
    linarith only [h2qr, hm]


private lemma child_lb_16381 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 16381 ∣ c + 1) (hsqf : ¬ 16381 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) : 1015621 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 16381
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_4 t with rfl | rfl | rfl | ht3
    · norm_num at ht
      exact (not_prime_of_mul (a := 181) (b := 181) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 18721) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 19) (b := 27589) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
      have hm := Nat.mul_le_mul_right 16381 h128
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_16381 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_16381 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 16381) hr31
    linarith only [h2qr, hm]

private lemma child_lb_16381_no31 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 16381 ∣ c + 1) (hsqf : ¬ 16381 ^ 2 ∣ c + 1)
    (hodd_ge223 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r) : 7305925 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 16381
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_6 t with rfl | rfl | rfl | rfl | rfl | ht5
    · norm_num at ht
      exact (not_prime_of_mul (a := 181) (b := 181) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 18721) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 19) (b := 27589) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 233) (b := 8999) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 1198153) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h2048 : 2048 ≤ 2 ^ (2 * t + 1) := by
        calc 2048 = 2 ^ 11 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht5])
      have hm := Nat.mul_le_mul_right 16381 h2048
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_16381 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_16381 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr223 := hodd_ge223 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 16381) hr223
    linarith only [h2qr, hm]

private lemma child_lb_155383 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 155383 ∣ c + 1) (hsqf : ¬ 155383 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) : 9633745 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 155383
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_4 t with rfl | rfl | rfl | ht3
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 62153) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 89) (b := 13967) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 994451) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
      have hm := Nat.mul_le_mul_right 155383 h128
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_155383 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_155383 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 155383) hr31
    linarith only [h2qr, hm]

private lemma child_lb_155383_no31 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 155383 ∣ c + 1) (hsqf : ¬ 155383 ^ 2 ∣ c + 1)
    (hodd_ge223 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r) : 69300817 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 155383
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_5 t with rfl | rfl | rfl | rfl | ht4
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 62153) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 89) (b := 13967) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 994451) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 2841289) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h512 : 512 ≤ 2 ^ (2 * t + 1) := by
        calc 512 = 2 ^ 9 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht4])
      have hm := Nat.mul_le_mul_right 155383 h512
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_155383 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_155383 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr223 := hodd_ge223 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 155383) hr223
    linarith only [h2qr, hm]

private lemma child_lb_63487 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 63487 ∣ c + 1) (hsqf : ¬ 63487 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) : 3936193 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 63487
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_4 t with rfl | rfl | rfl | ht3
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 18139) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 101579) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 1051) (b := 1933) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
      have hm := Nat.mul_le_mul_right 63487 h128
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_63487 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_63487 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 63487) hr31
    linarith only [h2qr, hm]

private lemma child_lb_63487_no31 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 63487 ∣ c + 1) (hsqf : ¬ 63487 ^ 2 ∣ c + 1)
    (hodd_ge223 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r) : 28315201 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 63487
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_5 t with rfl | rfl | rfl | rfl | ht4
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 18139) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 101579) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 1051) (b := 1933) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 1625267) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h512 : 512 ≤ 2 ^ (2 * t + 1) := by
        calc 512 = 2 ^ 9 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht4])
      have hm := Nat.mul_le_mul_right 63487 h512
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_63487 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_63487 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr223 := hodd_ge223 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 63487) hr223
    linarith only [h2qr, hm]

private lemma child_lb_126943 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 126943 ∣ c + 1) (hsqf : ¬ 126943 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) : 7870465 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 126943
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_4 t with rfl | rfl | rfl | ht3
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 50777) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 211) (b := 4813) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 812435) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
      have hm := Nat.mul_le_mul_right 126943 h128
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_126943 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_126943 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 126943) hr31
    linarith only [h2qr, hm]

private lemma child_lb_126943_no31 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 126943 ∣ c + 1) (hsqf : ¬ 126943 ^ 2 ∣ c + 1)
    (hodd_ge223 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r) : 16248703 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 126943
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_4 t with rfl | rfl | rfl | ht3
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 50777) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 211) (b := 4813) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 812435) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
      have hm := Nat.mul_le_mul_right 126943 h128
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_126943 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_126943 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr223 := hodd_ge223 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 126943) hr223
    linarith only [h2qr, hm]

private lemma child_lb_131071 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 131071 ∣ c + 1) (hsqf : ¬ 131071 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) : 4194271 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 131071
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_3 t with rfl | rfl | ht2
    · norm_num at ht
      exact (not_prime_of_mul (a := 11) (b := 23831) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 13) (b := 80659) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h32 : 32 ≤ 2 ^ (2 * t + 1) := by
        calc 32 = 2 ^ 5 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht2])
      have hm := Nat.mul_le_mul_right 131071 h32
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_131071 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_131071 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 131071) hr31
    linarith only [h2qr, hm]

private lemma child_cases_524287 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 524287 ∣ c + 1) (hsqf : ¬ 524287 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) :
    c = 1048573 ∨ 16777183 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 524287
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_3 t with rfl | rfl | ht2
    · left; norm_num at ht; linarith only [ht]
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 838859) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · right
      have h32 : 32 ≤ 2 ^ (2 * t + 1) := by
        calc 32 = 2 ^ 5 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht2])
      have hm := Nat.mul_le_mul_right 524287 h32
      linarith only [ht, hm]
  · right
    obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_524287 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_524287 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 524287) hr31
    linarith only [h2qr, hm]

private lemma child_lb_1048573 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 1048573 ∣ c + 1) (hsqf : ¬ 1048573 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) : 65011525 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 1048573
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_4 t with rfl | rfl | rfl | ht3
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 419429) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 1198369) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 6710867) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
      have hm := Nat.mul_le_mul_right 1048573 h128
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_1048573 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_1048573 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 1048573) hr31
    linarith only [h2qr, hm]



private lemma child_cases_8191 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 8191 ∣ c + 1) (hsqf : ¬ 8191 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) :
    c = 16381 ∨ 262111 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 8191
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_3 t with rfl | rfl | ht2
    · left; norm_num at ht; linarith only [ht]
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 9361) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · right
      have h32 : 32 ≤ 2 ^ (2 * t + 1) := by
        calc 32 = 2 ^ 5 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht2])
      have hm := Nat.mul_le_mul_right 8191 h32
      linarith only [ht, hm]
  · right
    obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_8191 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_8191 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 8191) hr31
    linarith only [h2qr, hm]

private lemma child_cases_7933 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 7933 ∣ c + 1) (hsqf : ¬ 7933 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) :
    c = 63463 ∨ 491845 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 7933
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_4 t with rfl | rfl | rfl | ht3
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 3173) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · left; norm_num at ht; linarith only [ht]
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 50771) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · right
      have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
      have hm := Nat.mul_le_mul_right 7933 h128
      linarith only [ht, hm]
  · right
    obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_7933 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_7933 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 7933) hr31
    linarith only [h2qr, hm]

private lemma child_lb_63463 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 63463 ∣ c + 1) (hsqf : ¬ 63463 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) : 3934705 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 63463
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_4 t with rfl | rfl | rfl | ht3
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 25385) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 72529) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 406163) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
      have hm := Nat.mul_le_mul_right 63463 h128
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_63463 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_63463 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 63463) hr31
    linarith only [h2qr, hm]

private lemma child_lb_63463_no31 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 63463 ∣ c + 1) (hsqf : ¬ 63463 ^ 2 ∣ c + 1)
    (hodd_ge223 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r) : 28304497 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 63463
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_6 t with rfl | rfl | rfl | rfl | rfl | ht5
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 25385) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 72529) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 406163) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 17) (b := 477839) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 6498611) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h2048 : 2048 ≤ 2 ^ (2 * t + 1) := by
        calc 2048 = 2 ^ 11 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht5])
      have hm := Nat.mul_le_mul_right 63463 h2048
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_63463 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_63463 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr223 := hodd_ge223 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 63463) hr223
    linarith only [h2qr, hm]

private def capFn (no31 : Bool) (s : ℕ) : ℚ :=
  if s = 7933 then
    if no31 then (7934 / 7933 : ℚ) * (63464 / 63463 : ℚ) * (28304498 / 28304496 : ℚ)
    else (7934 / 7933 : ℚ) * (63464 / 63463 : ℚ) * (3934706 / 3934704 : ℚ)
  else if s = 8191 then
    if no31 then (8192 / 8191 : ℚ) * (16382 / 16381 : ℚ) * (7305926 / 7305924 : ℚ)
    else (8192 / 8191 : ℚ) * (16382 / 16381 : ℚ) * (1015622 / 1015620 : ℚ)
  else if s = 19423 then
    if no31 then (19424 / 19423 : ℚ) * (155384 / 155383 : ℚ) * (69300818 / 69300816 : ℚ)
    else (19424 / 19423 : ℚ) * (155384 / 155383 : ℚ) * (9633746 / 9633744 : ℚ)
  else if s = 63487 then
    if no31 then (63488 / 63487 : ℚ) * (28315202 / 28315200 : ℚ)
    else (63488 / 63487 : ℚ) * (3936194 / 3936192 : ℚ)
  else if s = 126943 then
    if no31 then (126944 / 126943 : ℚ) * (16248704 / 16248702 : ℚ)
    else (126944 / 126943 : ℚ) * (7870466 / 7870464 : ℚ)
  else if s = 131071 then (131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)
  else if s = 524287 then (524288 / 524287 : ℚ) * (1048574 / 1048573 : ℚ) * (65011526 / 65011524 : ℚ)
  else ((s : ℚ) + 1) / ((s : ℚ) - 1)

private lemma capFn_ge_one (no31 : Bool) {s : ℕ} (hs3 : 3 ≤ s) : (1 : ℚ) ≤ capFn no31 s := by
  dsimp only [capFn]
  split_ifs <;> try norm_num
  have hsq : (3 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs3
  rw [one_le_div (by linarith)]; linarith

private lemma capFn_eq_std (no31 : Bool) {s : ℕ}
    (h0a : s ≠ 7933) (h0b : s ≠ 8191) (h1 : s ≠ 19423) (h2 : s ≠ 63487)
    (h3 : s ≠ 126943) (h4 : s ≠ 131071) (h5 : s ≠ 524287) :
    capFn no31 s = ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
  simp [capFn, h0a, h0b, h1, h2, h3, h4, h5]

private lemma capFn_le_of_ge (no31 : Bool) {s B : ℕ} (hB : 524288 ≤ B) (hsB : B ≤ s) :
    capFn no31 s ≤ ((B : ℚ) + 1) / ((B : ℚ) - 1) := by
  rw [capFn_eq_std no31 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  have hBq : (524288 : ℚ) ≤ (B : ℚ) := by exact_mod_cast hB
  have hsq : (B : ℚ) ≤ (s : ℚ) := by exact_mod_cast hsB
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma start_607_cap (no31 : Bool) {s : ℕ} (hs_p : s.Prime) (hs_lo : 2224 ≤ s) (hs_mod3 : s % 3 = 1)
    (hdvd : 607 ∣ s + 1) (hsqf : ¬ 607 ^ 2 ∣ s + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → 31 ≤ r) :
    capFn no31 s ≤ capFn no31 19423 := by
  have hs3 : 3 ≤ s := le_trans (by norm_num) hs_lo
  by_cases h19 : s = 19423
  · rw [h19]
  · have h37633 : 37633 ≤ s := by
      by_cases hoc : ordCompl[2] (s + 1) = 607
      · obtain ⟨t, ht⟩ := odd_pow_mul_ge hs_mod3 (by norm_num) hoc
        rcases nat_cases_5 t with rfl | rfl | rfl | rfl | ht4
        · norm_num at ht; linarith only [ht, hs_lo]
        · norm_num at ht
          exact (not_prime_of_mul (a := 5) (b := 971) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
        · norm_num at ht; exact (h19 (by linarith only [ht])).elim
        · norm_num at ht
          exact (not_prime_of_mul (a := 5) (b := 15539) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
        · have h512 : 512 ≤ 2 ^ (2 * t + 1) := by
            calc 512 = 2 ^ 9 := by norm_num
              _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht4])
          have hm := Nat.mul_le_mul_right 607 h512
          linarith only [ht, hm]
      · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_607 (by norm_num) hdvd hsqf hoc
        have h2qr := two_mul_three_primes_le hs_p hs3 prime_607 (by norm_num) hrp hr2 hrne hdvd hrdvd
        have hr31 := hodd_ge31 r hrp hr2 hrdvd
        have hm := Nat.mul_le_mul_left (2 * 607) hr31
        linarith only [h2qr, hm]
    have hne79 : s ≠ 7933 := by omega
    have hne81 : s ≠ 8191 := by omega
    by_cases h63 : s = 63487
    · rw [h63]; cases no31 <;> (simp [capFn]; norm_num)
    · by_cases h126 : s = 126943
      · rw [h126]; cases no31 <;> (simp [capFn]; norm_num)
      · by_cases h131 : s = 131071
        · rw [h131]; cases no31 <;> (simp [capFn]; norm_num)
        · by_cases h524 : s = 524287
          · rw [h524]; cases no31 <;> (simp [capFn]; norm_num)
          · rw [capFn_eq_std no31 hne79 hne81 h19 h63 h126 h131 h524]
            have hsq : (37633 : ℚ) ≤ (s : ℚ) := by exact_mod_cast h37633
            have h1 : ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (37634 / 37632 : ℚ) := by
              rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith only [hsq]
            cases no31
            · have hcap19 : capFn false 19423 =
                  (19424 / 19423 : ℚ) * (155384 / 155383 : ℚ) * (9633746 / 9633744 : ℚ) := by simp [capFn]
              rw [hcap19]; exact h1.trans (by norm_num)
            · have hcap19 : capFn true 19423 =
                  (19424 / 19423 : ℚ) * (155384 / 155383 : ℚ) * (69300818 / 69300816 : ℚ) := by simp [capFn]
              rw [hcap19]; exact h1.trans (by norm_num)

private lemma start_31_cap (no31 : Bool) {s : ℕ} (hs_p : s.Prime) (hs_lo : 2224 ≤ s) (hs_mod3 : s % 3 = 1)
    (hs_ne3967 : s ≠ 3967)
    (hdvd : 31 ∣ s + 1) (hsqf : ¬ 31 ^ 2 ∣ s + 1) (hsqf223 : ¬ 223 ^ 2 ∣ s + 1)
    (_hno607 : ¬ 607 ∣ s + 1)
    (hdiv : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → r = 31 ∨ r = 223 ∨ 3967 ≤ r) :
    capFn no31 s ≤ capFn no31 63487 := by
  have hs3 : 3 ≤ s := le_trans (by norm_num) hs_lo
  by_cases h63 : s = 63487
  · rw [h63]
  · have h245 : 245953 ≤ s := by
      by_cases hoc : ordCompl[2] (s + 1) = 31
      · obtain ⟨t, ht⟩ := odd_pow_mul_ge hs_mod3 (by norm_num) hoc
        rcases nat_cases_7 t with rfl | rfl | rfl | rfl | rfl | rfl | ht6
        · norm_num at ht; linarith only [ht, hs_lo]
        · norm_num at ht; linarith only [ht, hs_lo]
        · norm_num at ht; linarith only [ht, hs_lo]
        · norm_num at ht; exact (hs_ne3967 (by linarith only [ht])).elim
        · norm_num at ht
          exact (not_prime_of_mul (a := 59) (b := 269) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
        · norm_num at ht; exact (h63 (by linarith only [ht])).elim
        · have h8192 : 8192 ≤ 2 ^ (2 * t + 1) := by
            calc 8192 = 2 ^ 13 := by norm_num
              _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht6])
          have hm := Nat.mul_le_mul_right 31 h8192
          linarith only [ht, hm]
      · obtain ⟨r, hrp, hr2, hr31, hrdvd⟩ := exists_other_odd_prime prime_31 (by norm_num) hdvd hsqf hoc
        have h2qr := two_mul_three_primes_le hs_p hs3 prime_31 (by norm_num) hrp hr2 hr31 hdvd hrdvd
        rcases hdiv r hrp hr2 hrdvd with rfl | rfl | hr3967
        · exact (hr31 rfl).elim
        · rcases two_prime_odd_pow_or_third hs_p hs3 hs_mod3
              prime_31 (by norm_num) (by norm_num) prime_223 (by norm_num) (by norm_num)
              (by norm_num : (223 : ℕ) ≠ 31) hdvd hrdvd hsqf hsqf223 with
            ⟨t, ht⟩ | ⟨w, hwp, hw2, hw31, hw223, hwdvd, hwle⟩
          · rcases nat_cases_4 t with rfl | rfl | rfl | ht3
            · norm_num at ht
              exact (not_prime_of_mul (a := 5) (b := 2765) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
            · norm_num at ht
              exact (not_prime_of_mul (a := 29) (b := 1907) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
            · norm_num at ht
              exact (not_prime_of_mul (a := 5) (b := 44243) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
            · have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
                calc 128 = 2 ^ 7 := by norm_num
                  _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
              have hm := Nat.mul_le_mul_right (31 * 223) h128
              linarith only [ht, hm]
          · have hw3967 : 3967 ≤ w := by
              rcases hdiv w hwp hw2 hwdvd with rfl | rfl | hge
              · exact (hw31 rfl).elim
              · exact (hw223 rfl).elim
              · exact hge
            have hm := Nat.mul_le_mul_left (2 * 31 * 223) hw3967
            linarith only [hwle, hm]
        · have hm := Nat.mul_le_mul_left (2 * 31) hr3967
          linarith only [h2qr, hm]
    have hne79 : s ≠ 7933 := by omega
    have hne81 : s ≠ 8191 := by omega
    have hne19 : s ≠ 19423 := by omega
    have hne126 : s ≠ 126943 := by omega
    have hne131 : s ≠ 131071 := by omega
    by_cases h524 : s = 524287
    · rw [h524]; cases no31 <;> (simp [capFn]; norm_num)
    · rw [capFn_eq_std no31 hne79 hne81 hne19 h63 hne126 hne131 h524]
      have hsq : (245953 : ℚ) ≤ (s : ℚ) := by exact_mod_cast h245
      have h1 : ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (245954 / 245952 : ℚ) := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith only [hsq]
      cases no31
      · have hcap63 : capFn false 63487 = (63488 / 63487 : ℚ) * (3936194 / 3936192 : ℚ) := by simp [capFn]
        rw [hcap63]; exact h1.trans (by norm_num)
      · have hcap63 : capFn true 63487 = (63488 / 63487 : ℚ) * (28315202 / 28315200 : ℚ) := by simp [capFn]
        rw [hcap63]; exact h1.trans (by norm_num)

private lemma start_223_cap (no31 : Bool) {s : ℕ} (hs_p : s.Prime) (hs_lo : 2224 ≤ s) (hs_mod3 : s % 3 = 1)
    (hdvd : 223 ∣ s + 1) (hsqf : ¬ 223 ^ 2 ∣ s + 1)
    (hdiv : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → r = 223 ∨ 3967 ≤ r) :
    capFn no31 s ≤ (1769282 / 1769280 : ℚ) := by
  have hs3 : 3 ≤ s := le_trans (by norm_num) hs_lo
  have h1769 : 1769281 ≤ s := by
    by_cases hoc : ordCompl[2] (s + 1) = 223
    · obtain ⟨t, ht⟩ := odd_pow_mul_ge hs_mod3 (by norm_num) hoc
      rcases nat_cases_7 t with rfl | rfl | rfl | rfl | rfl | rfl | ht6
      · norm_num at ht; linarith only [ht, hs_lo]
      · norm_num at ht; linarith only [ht, hs_lo]
      · norm_num at ht
        exact (not_prime_of_mul (a := 5) (b := 1427) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
      · norm_num at ht
        exact (not_prime_of_mul (a := 17) (b := 1679) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
      · norm_num at ht
        exact (not_prime_of_mul (a := 5) (b := 22835) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
      · norm_num at ht
        exact (not_prime_of_mul (a := 13) (b := 35131) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
      · have h8192 : 8192 ≤ 2 ^ (2 * t + 1) := by
          calc 8192 = 2 ^ 13 := by norm_num
            _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht6])
        have hm := Nat.mul_le_mul_right 223 h8192
        linarith only [ht, hm]
    · obtain ⟨r, hrp, hr2, hr223, hrdvd⟩ := exists_other_odd_prime prime_223 (by norm_num) hdvd hsqf hoc
      have h2qr := two_mul_three_primes_le hs_p hs3 prime_223 (by norm_num) hrp hr2 hr223 hdvd hrdvd
      rcases hdiv r hrp hr2 hrdvd with rfl | hr3967
      · exact (hr223 rfl).elim
      · have hm := Nat.mul_le_mul_left (2 * 223) hr3967
        linarith only [h2qr, hm]
  exact (capFn_le_of_ge no31 (by norm_num : 524288 ≤ 1769281) h1769).trans_eq (by norm_num)

private lemma mersenne_cases {s : ℕ} (hs_p : s.Prime) (hs_lo : 2224 ≤ s) (hs_mod3 : s % 3 = 1)
    (hs_ne8191 : s ≠ 8191) (hoc1 : ordCompl[2] (s + 1) = 1) :
    s = 131071 ∨ s = 524287 ∨ ∃ j : ℕ, s + 1 = 2 * 4 ^ j * (2 ^ 30) := by
  have hpow : s + 1 = 2 ^ (s + 1).factorization 2 := by
    have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
    rw [hoc1, mul_one] at this; exact this.symm
  obtain ⟨t, ht⟩ := odd_exp_of_mod_three (m := 1) hs_mod3 (by norm_num) (by rw [mul_one]; exact hpow)
  rcases nat_cases_16 t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ht15
  · norm_num [ht] at hpow; linarith only [hpow, hs_lo]
  · norm_num [ht] at hpow; linarith only [hpow, hs_lo]
  · norm_num [ht] at hpow; linarith only [hpow, hs_lo]
  · norm_num [ht] at hpow; linarith only [hpow, hs_lo]
  · norm_num [ht] at hpow; linarith only [hpow, hs_lo]
  · norm_num [ht] at hpow; linarith only [hpow, hs_lo]
  · norm_num [ht] at hpow; exact (hs_ne8191 (by linarith only [hpow])).elim
  · norm_num [ht] at hpow
    exact (not_prime_of_mul (a := 7) (b := 4681) (by norm_num) (by norm_num) (by linarith only [hpow]) hs_p).elim
  · left; norm_num [ht] at hpow; linarith only [hpow]
  · right; left; norm_num [ht] at hpow; linarith only [hpow]
  · norm_num [ht] at hpow
    exact (not_prime_of_mul (a := 7) (b := 299593) (by norm_num) (by norm_num) (by linarith only [hpow]) hs_p).elim
  · norm_num [ht] at hpow
    exact (not_prime_of_mul (a := 47) (b := 178481) (by norm_num) (by norm_num) (by linarith only [hpow]) hs_p).elim
  · norm_num [ht] at hpow
    exact (not_prime_of_mul (a := 31) (b := 1082401) (by norm_num) (by norm_num) (by linarith only [hpow]) hs_p).elim
  · norm_num [ht] at hpow
    exact (not_prime_of_mul (a := 7) (b := 19173961) (by norm_num) (by norm_num) (by linarith only [hpow]) hs_p).elim
  · norm_num [ht] at hpow
    exact (not_prime_of_mul (a := 233) (b := 2304167) (by norm_num) (by norm_num) (by linarith only [hpow]) hs_p).elim
  · right; right
    refine ⟨t - 15, ?_⟩
    rw [hpow, ht]
    have hexp : 2 * t + 1 = 1 + 2 * (t - 15) + 30 := by omega
    rw [hexp, pow_add, pow_add, pow_one, pow_mul]
    norm_num

private lemma pure_3967_cases {s : ℕ} (hs_p : s.Prime) (_hs_lo : 2224 ≤ s) (hs_mod3 : s % 3 = 1)
    (hs_ne7933 : s ≠ 7933) (hoc : ordCompl[2] (s + 1) = 3967) :
    s = 126943 ∨ s = 2031103 ∨ ∃ j : ℕ, s + 1 = 2 * 4 ^ j * (65536 * 3967) := by
  obtain ⟨t, ht⟩ := odd_pow_mul_ge hs_mod3 (by norm_num) hoc
  rcases nat_cases_9 t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ht8
  · norm_num at ht; exact (hs_ne7933 (by linarith only [ht])).elim
  · norm_num at ht
    exact (not_prime_of_mul (a := 5) (b := 6347) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
  · left; norm_num at ht; linarith only [ht]
  · norm_num at ht
    exact (not_prime_of_mul (a := 5) (b := 101555) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
  · right; left; norm_num at ht; linarith only [ht]
  · norm_num at ht
    exact (not_prime_of_mul (a := 5) (b := 1624883) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
  · norm_num at ht
    exact (not_prime_of_mul (a := 11) (b := 2954333) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
  · norm_num at ht
    exact (not_prime_of_mul (a := 5) (b := 25998131) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
  · right; right
    refine ⟨t - 8, ?_⟩
    rw [ht]
    have hexp : 2 * t + 1 = 1 + 2 * (t - 8) + 16 := by omega
    rw [hexp, pow_add, pow_add, pow_one, pow_mul]
    norm_num; ring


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

private lemma prod_singleton_cap_le (no31 : Bool) {F : Finset ℕ} {x : ℕ} {B : ℚ}
    (h1 : 1 ≤ B) (hF : ∀ s ∈ F, s = x ∧ capFn no31 s ≤ B) :
    ∏ s ∈ F, capFn no31 s ≤ B := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simpa using h1
  · have hEq : F = {x} := by
      ext s
      simp only [Finset.mem_singleton]
      constructor
      · intro hs; exact (hF s hs).1
      · rintro rfl; rw [← (hF y hy).1]; exact hy
    rw [hEq, Finset.prod_singleton]
    exact (hF x (hEq ▸ Finset.mem_singleton_self x)).2

private lemma denom_bound {a : ℕ} {S : Finset ℕ} {v : ℕ → ℕ}
    (ha64 : 64 ≤ a) (h3967 : 3967 ∈ S) (hcard4 : S.card ≤ 4)
    (hother : ∀ w ∈ S.erase 3967, 7756 ≤ w)
    (hv2 : ∀ w ∈ S, 2 ≤ v w) :
    ((1 + (2 : ℚ) ^ a) / (2 : ℚ) ^ a) *
      ∏ w ∈ S, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) ≤ (100000012 / 100000000 : ℚ) := by
  have h2le : (1 + (2 : ℚ) ^ a) / (2 : ℚ) ^ a ≤ 1 + 1 / (2 : ℚ) ^ 64 := by
    rw [add_div, div_self (by positivity), add_comm]
    have hpow : (2 : ℚ) ^ 64 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) ha64
    have := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < (2 : ℚ) ^ 64) hpow
    linarith
  have hw_bound : ∀ w ∈ S, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) ≤ 1 + 1 / (w : ℚ) ^ 2 := by
    intro w hw
    have hwpos : (1 : ℚ) ≤ (w : ℚ) := by
      by_cases h : w = 3967
      · rw [h]; norm_num
      · exact_mod_cast le_trans (by norm_num) (hother w (Finset.mem_erase.mpr ⟨h, hw⟩))
    have hpos : (0 : ℚ) < (w : ℚ) ^ v w := by positivity
    rw [add_div, div_self hpos.ne', add_comm]
    have hpow : (w : ℚ) ^ 2 ≤ (w : ℚ) ^ v w := pow_le_pow_right₀ hwpos (hv2 w hw)
    have := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < (w : ℚ) ^ 2) hpow
    linarith
  have hS_split : ∏ w ∈ S, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) =
      ((1 + (3967 : ℚ) ^ v 3967) / (3967 : ℚ) ^ v 3967) *
      ∏ w ∈ S.erase 3967, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) := by
    have h1 := Finset.mul_prod_erase S (fun w : ℕ => (1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) h3967
    simpa using h1.symm
  have h3967_le : (1 + (3967 : ℚ) ^ v 3967) / (3967 : ℚ) ^ v 3967 ≤ 1 + 1 / (3967 : ℚ) ^ 2 := by
    simpa using hw_bound 3967 h3967
  have hrest_le : ∏ w ∈ S.erase 3967, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) ≤
      (1 + 1 / (7756 : ℚ) ^ 2) ^ 3 := by
    have h1 : ∏ w ∈ S.erase 3967, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) ≤
        ∏ _w ∈ S.erase 3967, (1 + 1 / (7756 : ℚ) ^ 2) := by
      refine Finset.prod_le_prod (fun w hw => ?_) (fun w hw => ?_)
      · have : (0 : ℚ) < (w : ℚ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) (hother w hw)
        positivity
      · refine (hw_bound w (Finset.mem_erase.mp hw).2).trans ?_
        have hwq : (7756 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hother w hw
        have hsq : (7756 : ℚ) ^ 2 ≤ (w : ℚ) ^ 2 := by nlinarith
        have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < (7756 : ℚ) ^ 2) hsq
        linarith
    rw [Finset.prod_const] at h1
    refine h1.trans ?_
    have hcardE : (S.erase 3967).card ≤ 3 := by
      have := Finset.card_erase_of_mem h3967
      omega
    exact pow_le_pow_right₀ (by norm_num) hcardE
  have hnn_rest : (0 : ℚ) ≤ ∏ w ∈ S.erase 3967, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) :=
    Finset.prod_nonneg (fun w hw => by
      have : (0 : ℚ) < (w : ℚ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) (hother w hw)
      positivity)
  have hS_le : ∏ w ∈ S, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) ≤
      (1 + 1 / (3967 : ℚ) ^ 2) * (1 + 1 / (7756 : ℚ) ^ 2) ^ 3 := by
    rw [hS_split]
    exact mul_le_mul h3967_le hrest_le hnn_rest (by norm_num)
  have hnn_S : (0 : ℚ) ≤ ∏ w ∈ S, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) := by
    rw [hS_split]
    exact mul_nonneg (by positivity) hnn_rest
  have hmul := mul_le_mul h2le hS_le hnn_S (by positivity)
  refine hmul.trans ?_
  have h2_64 : 1 + 1 / (2 : ℚ) ^ 64 ≤ 1000000001 / 1000000000 := by
    have : (10 ^ 12 : ℚ) ≤ (2 : ℚ) ^ 64 := by norm_num
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 10 ^ 12) this
    linarith
  have h3967_num : 1 + 1 / (3967 : ℚ) ^ 2 ≤ 1000000064 / 1000000000 := by norm_num
  have h7756_one : 1 + 1 / (7756 : ℚ) ^ 2 ≤ 1000000017 / 1000000000 := by norm_num
  have h7756_num : (1 + 1 / (7756 : ℚ) ^ 2) ^ 3 ≤ (1000000017 / 1000000000 : ℚ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) h7756_one 3
  have hS_num : (1 + 1 / (3967 : ℚ) ^ 2) * (1 + 1 / (7756 : ℚ) ^ 2) ^ 3 ≤
      (1000000064 / 1000000000 : ℚ) * (1000000017 / 1000000000 : ℚ) ^ 3 :=
    mul_le_mul h3967_num h7756_num (by positivity) (by norm_num)
  have hS_num2 : (1000000064 / 1000000000 : ℚ) * (1000000017 / 1000000000 : ℚ) ^ 3 ≤
      1000000116 / 1000000000 := by norm_num
  have hmul2 := mul_le_mul h2_64 (hS_num.trans hS_num2) (by positivity) (by norm_num)
  refine hmul2.trans ?_
  norm_num


private lemma single_S_fiber_bound {S P Fsingle : Finset ℕ}
    (hS_prime : ∀ w ∈ S, w.Prime ∧ 3967 ≤ w)
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 2224 ≤ p ∧ p % 3 = 1 ∧ p ≠ 3967)
    (hFsin : ∀ s ∈ Fsingle, s ∈ P ∧ ∃ w ∈ S.erase 3967, ordCompl[2] (s + 1) = w)
    {fBound : ℕ → ℚ}
    (hf : ∀ w ∈ S.erase 3967,
      (w % 3 = 2 → (3 * (w : ℚ)) / (3 * (w : ℚ) - 2) ≤ fBound w ∨
        (¬ (4 * w - 1).Prime ∧ (6 * (w : ℚ)) / (6 * (w : ℚ) - 1) ≤ fBound w)) ∧
      (w % 3 = 1 → (3 * (w : ℚ)) / (3 * (w : ℚ) - 4) ≤ fBound w)) :
    ∏ s ∈ Fsingle, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ ∏ w ∈ S.erase 3967, fBound w := by
  classical
  have hmaps : ∀ s ∈ Fsingle, ordCompl[2] (s + 1) ∈ S.erase 3967 := fun s hs => by
    obtain ⟨w, hw, heq⟩ := (hFsin s hs).2
    rwa [heq]
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  refine Finset.prod_le_prod (fun w _ => Finset.prod_nonneg (fun s hs => ?_)) (fun w hw => ?_)
  · have hsP := (hFsin s (Finset.mem_filter.mp hs).1).1
    have hsq : (2224 : ℚ) ≤ (s : ℚ) := by exact_mod_cast (hP_prop s hsP).2.1
    have : (0 : ℚ) < (s : ℚ) - 1 := by linarith only [hsq]
    positivity
  · have hwS := (Finset.mem_erase.mp hw).2
    have hwI := hS_prime w hwS
    have hw3 : w % 3 ≠ 0 := fun h0 => by
      have := (Nat.prime_dvd_prime_iff_eq prime_3 hwI.1).mp (Nat.dvd_of_mod_eq_zero h0)
      omega
    by_cases hwm2 : w % 3 = 2
    · rcases (hf w hw).1 hwm2 with hstd | ⟨hcomp, hmiss⟩
      · have hfac := factor4_fiber_bound (F := Fsingle.filter (fun s => ordCompl[2] (s + 1) = w))
          (z0 := 2 * w) (by omega) (fun s hs => by
          have ⟨hsF, hoc⟩ := Finset.mem_filter.mp hs
          have hsI := hP_prop s (hFsin s hsF).1
          have hpow : s + 1 = 2 ^ (s + 1).factorization 2 * w := by
            have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
            rw [hoc] at this; exact this.symm
          have heven := even_exp_of_mod_three hsI.2.2.1 hwm2 hpow
          have h2s : 2 ∣ s + 1 := by
            obtain ⟨k, hk⟩ := hsI.1.odd_of_ne_two (by omega)
            exact ⟨k + 1, by omega⟩
          have he1 : 1 ≤ (s + 1).factorization 2 :=
            Nat.prime_two.factorization_pos_of_dvd (by omega) h2s
          obtain ⟨t, ht⟩ := heven
          refine ⟨t - 1, ?_⟩
          rw [hpow, ht]
          have hexp : t + t = 2 * (t - 1) + 2 := by omega
          rw [hexp, pow_add, pow_mul]; norm_num; ring)
        have heq : (3 * ((2 * w : ℕ) : ℚ)) / (3 * ((2 * w : ℕ) : ℚ) - 4) =
            (3 * (w : ℚ)) / (3 * (w : ℚ) - 2) := by
          push_cast
          have hpos : (0 : ℚ) < 3 * (w : ℚ) - 2 := by
            have hw3967 : (3967 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hwI.2
            linarith only [hw3967]
          rw [div_eq_div_iff (by linarith only [hpos]) hpos.ne']; ring
        exact (hfac.trans_eq heq).trans hstd
      · have hfac := factor4_fiber_bound (F := Fsingle.filter (fun s => ordCompl[2] (s + 1) = w))
          (z0 := 8 * w) (by omega) (fun s hs => by
          have ⟨hsF, hoc⟩ := Finset.mem_filter.mp hs
          have hsI := hP_prop s (hFsin s hsF).1
          have hpow : s + 1 = 2 ^ (s + 1).factorization 2 * w := by
            have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
            rw [hoc] at this; exact this.symm
          have heven := even_exp_of_mod_three hsI.2.2.1 hwm2 hpow
          have h2s : 2 ∣ s + 1 := by
            obtain ⟨k, hk⟩ := hsI.1.odd_of_ne_two (by omega)
            exact ⟨k + 1, by omega⟩
          have he1 : 1 ≤ (s + 1).factorization 2 :=
            Nat.prime_two.factorization_pos_of_dvd (by omega) h2s
          obtain ⟨t, ht⟩ := heven
          have ht2 : 2 ≤ t := by
            by_contra ht1
            have hteq : t = 1 := by omega
            rw [hteq] at ht
            rw [ht] at hpow
            norm_num at hpow
            have hs_eq : s = 4 * w - 1 := by omega
            exact hcomp (hs_eq ▸ hsI.1)
          refine ⟨t - 2, ?_⟩
          rw [hpow, ht]
          have hexp : t + t = 2 * (t - 2) + 4 := by omega
          rw [hexp, pow_add, pow_mul]; norm_num; ring)
        have heq : (3 * ((8 * w : ℕ) : ℚ)) / (3 * ((8 * w : ℕ) : ℚ) - 4) =
            (6 * (w : ℚ)) / (6 * (w : ℚ) - 1) := by
          push_cast
          have hpos : (0 : ℚ) < 6 * (w : ℚ) - 1 := by
            have hw3967 : (3967 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hwI.2
            linarith only [hw3967]
          rw [div_eq_div_iff (by linarith only [hpos]) hpos.ne']; ring
        exact (hfac.trans_eq heq).trans hmiss
    · have hwm1 : w % 3 = 1 := by omega
      have hfac := factor4_fiber_bound (F := Fsingle.filter (fun s => ordCompl[2] (s + 1) = w))
        (z0 := w) (by omega) (fun s hs => by
        have ⟨hsF, hoc⟩ := Finset.mem_filter.mp hs
        have hsI := hP_prop s (hFsin s hsF).1
        obtain ⟨t, ht⟩ := odd_pow_mul_ge hsI.2.2.1 hwm1 hoc
        refine ⟨t, ?_⟩
        rw [ht, pow_succ', pow_mul]; norm_num)
      exact hfac.trans ((hf w hw).2 hwm1)



/- ### 8. Fermat seed lower bound (`2097153 ≤ z0`) for unique `2 mod 3` member -/

private def bpowModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc, m => acc % m
  | fuel + 1, b, e, acc, m =>
    if e = 0 then acc % m
    else bpowModAux fuel ((b * b) % m) (e / 2) (if e % 2 = 0 then acc else (acc * b) % m) m

private lemma bpowModAux_eq : ∀ (fuel b e acc m : ℕ), e < 2 ^ fuel →
    bpowModAux fuel b e acc m = (acc * b ^ e) % m
  | 0, b, e, acc, m, hlt => by
    have he : e = 0 := by omega
    subst he; simp [bpowModAux]
  | fuel + 1, b, e, acc, m, hlt => by
    unfold bpowModAux
    split_ifs with h0 hev
    · subst h0; simp
    · have hlt' : e / 2 < 2 ^ fuel := by rw [pow_succ] at hlt; omega
      rw [bpowModAux_eq fuel ((b * b) % m) (e / 2) acc m hlt']
      have he : e = 2 * (e / 2) := by omega
      conv_rhs => rw [he, pow_mul, sq]
      rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
    · have hlt' : e / 2 < 2 ^ fuel := by rw [pow_succ] at hlt; omega
      rw [bpowModAux_eq fuel ((b * b) % m) (e / 2) ((acc * b) % m) m hlt']
      have he : e = 2 * (e / 2) + 1 := by omega
      conv_rhs => rw [he, pow_add, pow_one, pow_mul, sq]
      rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
      have hassoc : acc * b * (b * b) ^ (e / 2) = acc * ((b * b) ^ (e / 2) * b) := by ring
      rw [hassoc]

private def bpowMod (fuel a e m : ℕ) : ℕ := bpowModAux fuel (a % m) e 1 m

private lemma bpowMod_eq (fuel a e m : ℕ) (hlt : e < 2 ^ fuel) :
    bpowMod fuel a e m = a ^ e % m := by
  unfold bpowMod
  rw [bpowModAux_eq fuel (a % m) e 1 m hlt, one_mul, ← Nat.pow_mod]

private def pow2SqModAux : ℕ → ℕ → ℕ → ℕ
  | 0, cur, m => cur % m
  | k + 1, cur, m => pow2SqModAux k ((cur * cur) % m) m

private lemma pow2SqModAux_eq : ∀ (k cur m : ℕ),
    pow2SqModAux k cur m = cur ^ (2 ^ k) % m
  | 0, cur, m => by simp [pow2SqModAux]
  | k + 1, cur, m => by
    simp only [pow2SqModAux]
    rw [pow2SqModAux_eq k ((cur * cur) % m) m, ← Nat.pow_mod, ← sq, ← pow_mul, ← pow_succ']

private def pow2SqMod (s m : ℕ) : ℕ := pow2SqModAux s 2 m

private lemma pow2SqMod_eq (s m : ℕ) : pow2SqMod s m = 2 ^ (2 ^ s) % m :=
  pow2SqModAux_eq s 2 m

private lemma dvd_fermat_of_pow2SqMod {s p : ℕ} (hp : 1 < p) (h : pow2SqMod s p = p - 1) :
    p ∣ Nat.fermatNumber s := by
  rw [Nat.fermatNumber]
  have hmod : 2 ^ (2 ^ s) % p = p - 1 := by rw [← pow2SqMod_eq, h]
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hmod]
  have : p - 1 + 1 % p = p := by
    rw [Nat.mod_eq_of_lt hp]; omega
  rw [this, Nat.mod_self]

private lemma zmod_pow_eq_one_of_bpowMod {fuel a e p : ℕ} (hp : 1 < p) (hlt : e < 2 ^ fuel)
    (h : bpowMod fuel a e p = 1) : (a : ZMod p) ^ e = 1 := by
  have hm : a ^ e % p = 1 % p := by
    rw [← bpowMod_eq fuel a e p hlt, h, Nat.mod_eq_of_lt hp]
  have hcast : ((a ^ e : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hm
  simpa using hcast

private lemma zmod_pow_ne_one_of_bpowMod {fuel a e p : ℕ} (hp : 1 < p) (hlt : e < 2 ^ fuel)
    (h : bpowMod fuel a e p ≠ 1) : (a : ZMod p) ^ e ≠ 1 := by
  intro heq
  apply h
  have hcast : ((a ^ e : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using heq
  have hm := (ZMod.natCast_eq_natCast_iff' (a ^ e) 1 p).mp hcast
  rw [bpowMod_eq fuel a e p hlt, hm, Nat.mod_eq_of_lt hp]

private lemma prime_67280421310721 : Nat.Prime 67280421310721 := by
  refine lucas_primality 67280421310721 (3 : ZMod 67280421310721) ?_ (fun q hq hd => ?_)
  · exact zmod_pow_eq_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)
  · have e : 67280421310721 - 1 = [2 ^ 8, 5 ^ 1, 47 ^ 1, 373 ^ 1, 2998279 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact zmod_pow_ne_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact zmod_pow_ne_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact zmod_pow_ne_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact zmod_pow_ne_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact zmod_pow_ne_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)

private lemma prime_18533742247 : Nat.Prime 18533742247 := by
  refine lucas_primality 18533742247 (6 : ZMod 18533742247) ?_ (fun q hq hd => ?_)
  · exact zmod_pow_eq_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)
  · have e : 18533742247 - 1 = [2 ^ 1, 3 ^ 3, 181 ^ 1, 1896229 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact zmod_pow_ne_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact zmod_pow_ne_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact zmod_pow_ne_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact zmod_pow_ne_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)

private lemma prime_116503103764643 : Nat.Prime 116503103764643 := by
  refine lucas_primality 116503103764643 (2 : ZMod 116503103764643) ?_ (fun q hq hd => ?_)
  · exact zmod_pow_eq_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)
  · have e : 116503103764643 - 1 = [2 ^ 1, 7 ^ 1, 449 ^ 1, 18533742247 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact zmod_pow_ne_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact zmod_pow_ne_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact zmod_pow_ne_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_18533742247).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact zmod_pow_ne_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)

private lemma prime_59649589127497217 : Nat.Prime 59649589127497217 := by
  refine lucas_primality 59649589127497217 (3 : ZMod 59649589127497217) ?_ (fun q hq hd => ?_)
  · exact zmod_pow_eq_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)
  · have e : 59649589127497217 - 1 = [2 ^ 9, 116503103764643 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact zmod_pow_ne_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_116503103764643).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact zmod_pow_ne_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)

private lemma prime_3853149761 : Nat.Prime 3853149761 := by
  refine lucas_primality 3853149761 (6 : ZMod 3853149761) ?_ (fun q hq hd => ?_)
  · exact zmod_pow_eq_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)
  · have e : 3853149761 - 1 = [2 ^ 6, 5 ^ 1, 719 ^ 1, 16747 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact zmod_pow_ne_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact zmod_pow_ne_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact zmod_pow_ne_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact zmod_pow_ne_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)

private lemma prime_1238926361552897 : Nat.Prime 1238926361552897 := by
  refine lucas_primality 1238926361552897 (3 : ZMod 1238926361552897) ?_ (fun q hq hd => ?_)
  · exact zmod_pow_eq_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)
  · have e : 1238926361552897 - 1 = [2 ^ 11, 157 ^ 1, 3853149761 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact zmod_pow_ne_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact zmod_pow_ne_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_3853149761).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact zmod_pow_ne_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)

private lemma prime_91722533083549 : Nat.Prime 91722533083549 := by
  refine lucas_primality 91722533083549 (10 : ZMod 91722533083549) ?_ (fun q hq hd => ?_)
  · exact zmod_pow_eq_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)
  · have e : 91722533083549 - 1 = [2 ^ 2, 3 ^ 1, 2021081 ^ 1, 3781909 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact zmod_pow_ne_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact zmod_pow_ne_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact zmod_pow_ne_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact zmod_pow_ne_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)

private lemma prime_3560841906445833920513 : Nat.Prime 3560841906445833920513 := by
  refine lucas_primality 3560841906445833920513 (3 : ZMod 3560841906445833920513) ?_ (fun q hq hd => ?_)
  · exact zmod_pow_eq_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)
  · have e : 3560841906445833920513 - 1 = [2 ^ 13, 7 ^ 1, 677 ^ 1, 91722533083549 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact zmod_pow_ne_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact zmod_pow_ne_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact zmod_pow_ne_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_91722533083549).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact zmod_pow_ne_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)

private lemma prime_2710954639361 : Nat.Prime 2710954639361 := by
  refine lucas_primality 2710954639361 (3 : ZMod 2710954639361) ?_ (fun q hq hd => ?_)
  · exact zmod_pow_eq_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)
  · have e : 2710954639361 - 1 = [2 ^ 16, 5 ^ 1, 11 ^ 1, 752107 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact zmod_pow_ne_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact zmod_pow_ne_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact zmod_pow_ne_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact zmod_pow_ne_one_of_bpowMod (fuel := 80) (by decide) (by norm_num) (by decide +kernel)

private def noSmallFermatFactor (s : ℕ) : Bool :=
  (List.range 32).all fun k =>
    let r := (k + 1) * 2 ^ (s + 2) + 1
    !(r < 2097153 && r % 3 == 2 && pow2SqMod s r == r - 1)

private def noSmallFermat14to18 : Bool :=
  (List.range 5).all fun j => noSmallFermatFactor (14 + j)

private lemma noSmallFermat14to18_ok : noSmallFermat14to18 = true := by decide

private lemma noSmallFermat_of_range {s : ℕ} (h14 : 14 ≤ s) (h18 : s ≤ 18) :
    noSmallFermatFactor s = true := by
  have hall := List.all_eq_true.mp noSmallFermat14to18_ok (s - 14) (List.mem_range.mpr (by omega))
  simpa [show 14 + (s - 14) = s by omega] using hall

private lemma no_small_fermat_of_check {s r k : ℕ} (hchk : noSmallFermatFactor s = true)
    (hk : k < 32) (hr : r = (k + 1) * 2 ^ (s + 2) + 1)
    (hrlt : r < 2097153) (hrm3 : r % 3 = 2) (hdvd : r ∣ Nat.fermatNumber s) : False := by
  have hall := List.all_eq_true.mp hchk k (List.mem_range.mpr hk)
  have hrpos : 1 < r := by
    have : 0 < 2 ^ (s + 2) := Nat.pos_of_ne_zero (by positivity)
    omega
  have hmod : pow2SqMod s r = r - 1 := by
    rw [pow2SqMod_eq]
    have h0 : (2 ^ (2 ^ s) + 1) % r = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
    have hlt : 2 ^ (2 ^ s) % r < r := Nat.mod_lt _ (by omega)
    rw [Nat.add_mod, Nat.mod_eq_of_lt hrpos] at h0
    by_cases h1 : 2 ^ (2 ^ s) % r + 1 < r
    · rw [Nat.mod_eq_of_lt h1] at h0; omega
    · omega
  simp only [hr] at hrlt hrm3 hmod
  simp [hrlt, hrm3, hmod] at hall

private lemma exists_prime_mod3_dvd {m : ℕ} (hm : m % 3 = 2) :
    ∃ p : ℕ, p.Prime ∧ p % 3 = 2 ∧ p ∣ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hm2 : 2 ≤ m := by omega
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpd : p ∣ m := Nat.minFac_dvd m
    by_cases hpm : p % 3 = 2
    · exact ⟨p, hp, hpm, hpd⟩
    · have hp3 : p ≠ 3 := by intro h; rw [h] at hpd; omega
      have hpm1 : p % 3 = 1 := by
        have h0ne : p % 3 ≠ 0 := by
          intro h0
          exact hp3 ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
        omega
      obtain ⟨q, hq⟩ := hpd
      have hqlt : q < m := by
        have hp2 := hp.two_le
        have hqpos : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; omega)
        nlinarith
      have hqm : q % 3 = 2 := by
        have : (p * q) % 3 = 2 := hq ▸ hm
        rw [Nat.mul_mod, hpm1] at this; omega
      obtain ⟨r, hrp, hrm, hrd⟩ := ih q hqlt hqm
      exact ⟨r, hrp, hrm, dvd_trans hrd ⟨p, by rw [mul_comm]; exact hq⟩⟩

private lemma fermat_mod3 (s : ℕ) (hs : 1 ≤ s) : Nat.fermatNumber s % 3 = 2 := by
  rw [Nat.fermatNumber]
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  rw [pow_succ', pow_mul]
  have h4 : (2 ^ 2) ^ (2 ^ k) % 3 = 1 := by
    rw [Nat.pow_mod]; norm_num
  rw [Nat.add_mod, h4]

private lemma fermat_odd (s : ℕ) : Nat.fermatNumber s % 2 = 1 := by
  rw [Nat.fermatNumber]
  have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  have h2 : 2 ∣ 2 ^ (2 ^ s) := dvd_pow_self 2 (by omega)
  omega

private lemma fermat_mod5 (s : ℕ) (hs : 2 ≤ s) : Nat.fermatNumber s % 5 = 2 := by
  rw [Nat.fermatNumber]
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 2 := ⟨s - 2, by omega⟩
  rw [pow_add, mul_comm (2 ^ k), pow_mul]
  have h16 : (2 ^ 2 ^ 2) ^ (2 ^ k) % 5 = 1 := by
    rw [Nat.pow_mod]; norm_num
  rw [Nat.add_mod, h16]

private lemma fermat_dvd_two_pow_add_one {a s u : ℕ} (hu : Odd u) (ha : a = 2 ^ s * u) :
    Nat.fermatNumber s ∣ 2 ^ a + 1 := by
  rw [Nat.fermatNumber, ha, pow_mul]
  simpa using hu.nat_add_dvd_pow_add_pow (2 ^ (2 ^ s)) 1

private lemma unitary_two_pow_add_one_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < padicValNat 2 n) : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect h
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hpos.ne'] at hsum
  have h2dvd : 2 ∣ n := dvd_of_one_le_padicValNat ha
  have hv : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hpos.ne'⟩
  have hd : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← hsum]
    exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) h2mem
  simpa [hv, add_comm] using hd

private lemma fermat_ge_2M_of_check {s z0 : ℕ} (hs14 : 14 ≤ s) (hchk : noSmallFermatFactor s = true)
    (hz0p : z0.Prime) (hz0m3 : z0 % 3 = 2) (hz0_Fs : z0 ∣ Nat.fermatNumber s) :
    2097153 ≤ z0 := by
  have hs1 : 1 < s := lt_of_lt_of_le (by decide : 1 < 14) hs14
  have h16 : 16 ≤ s + 2 := Nat.add_le_add_right hs14 2
  have hpow : 65536 ≤ 2 ^ (s + 2) := le_trans (by decide : 65536 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by decide) h16)
  rcases lt_or_ge z0 2097153 with hlt | hge
  · obtain ⟨b, hb⟩ := Nat.fermat_primeFactors_one_lt s z0 hs1 hz0p hz0_Fs
    have hb1 : 1 ≤ b := by
      rcases Nat.eq_zero_or_pos b with rfl | hbp
      · have hz2 := hz0p.two_le; simp at hb; omega
      · exact hbp
    have hmul : b * 65536 ≤ b * 2 ^ (s + 2) := Nat.mul_le_mul_left b hpow
    have hbk : b - 1 < 32 := by clear hz0_Fs; omega
    exact (no_small_fermat_of_check hchk hbk (by rw [hb, Nat.sub_add_cancel hb1]) hlt hz0m3 hz0_Fs).elim
  · exact hge

private lemma w_ge_19944_of_65537 {w : ℕ} (hw7 : 7756 ≤ w)
    (hprod : (((3967 : ℚ) + 1) / ((3967 : ℚ) - 5)) *
      ((((65537 : ℚ) + 1) / ((65537 : ℚ) - 5)) * (((w : ℚ) + 1) / ((w : ℚ) - 5))) ≤ 2101 / 2097) :
    19944 ≤ w := by
  by_contra hlt
  have hw_le : (w : ℚ) ≤ 19943 := by exact_mod_cast (show w ≤ 19943 by omega)
  have hw_ge : (7756 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw7
  have hfrac : (19944 / 19938 : ℚ) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 5) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hlow : (((3967 : ℚ) + 1) / ((3967 : ℚ) - 5)) *
      ((((65537 : ℚ) + 1) / ((65537 : ℚ) - 5)) * (19944 / 19938 : ℚ)) ≤ 2101 / 2097 :=
    le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfrac (by norm_num)) (by norm_num)) hprod
  norm_num at hlow

/- ### 11. `TreeCert` / `WCert` recursive simple-prime chain bounds (`decide +kernel`) -/

private def isCompWit (m d : ℕ) : Bool :=
  1 < d && d < m && m % d == 0

private lemma not_prime_of_isCompWit {m d : ℕ} (h : isCompWit m d = true) : ¬ m.Prime := by
  simp only [isCompWit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hd1, hdm⟩, hmod⟩ := h
  intro hp
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega

private def hasDiv (ds : List ℕ) (m : ℕ) : Bool :=
  ds.any (fun d => isCompWit m d)

private lemma not_prime_of_hasDiv {ds : List ℕ} {m : ℕ} (h : hasDiv ds m = true) : ¬ m.Prime := by
  simp only [hasDiv, List.any_eq_true] at h
  obtain ⟨d, _, hd⟩ := h
  exact not_prime_of_isCompWit hd

private inductive TreeCert : Type
  | std : TreeCert
  | peel2 : TreeCert → TreeCert
  | peel8 : ℕ → TreeCert → TreeCert
  | peel32 : ℕ → ℕ → TreeCert
  | peel128 : ℕ → ℕ → ℕ → TreeCert

private def validTree (s : ℕ) : TreeCert → Bool
  | TreeCert.std => true
  | TreeCert.peel2 sub => validTree (2 * s - 1) sub
  | TreeCert.peel8 d2 sub => isCompWit (2 * s - 1) d2 && validTree (8 * s - 1) sub
  | TreeCert.peel32 d2 d8 => isCompWit (2 * s - 1) d2 && isCompWit (8 * s - 1) d8
  | TreeCert.peel128 d2 d8 d32 =>
      isCompWit (2 * s - 1) d2 && isCompWit (8 * s - 1) d8 && isCompWit (32 * s - 1) d32

private def evalTree (s : ℕ) : TreeCert → ℕ × ℕ
  | TreeCert.std => (s + 1, s - 1)
  | TreeCert.peel2 sub =>
      let r := evalTree (2 * s - 1) sub
      ((s + 1) * r.1, s * r.2)
  | TreeCert.peel8 _ sub =>
      let r := evalTree (8 * s - 1) sub
      ((s + 1) * r.1, s * r.2)
  | TreeCert.peel32 _ _ => ((s + 1) * (32 * s), s * (32 * s - 2))
  | TreeCert.peel128 _ _ _ => ((s + 1) * (128 * s), s * (128 * s - 2))

private lemma evalTree_pos_and_ge : ∀ (c : TreeCert) (s : ℕ), 3 ≤ s →
    0 < (evalTree s c).2 ∧ ((s : ℚ) + 1) / (s : ℚ) ≤ ((evalTree s c).1 : ℚ) / ((evalTree s c).2 : ℚ)
  | TreeCert.std, s, hs => by
    simp only [evalTree]
    refine ⟨by omega, ?_⟩
    have hsq : (3 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs
    rw [div_le_div_iff₀ (by linarith) (by exact_mod_cast (show 0 < s - 1 by omega))]
    have hsub : ((s - 1 : ℕ) : ℚ) = (s : ℚ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ s)
    rw [hsub]; push_cast; nlinarith
  | TreeCert.peel2 sub, s, hs => by
    simp only [evalTree]
    obtain ⟨hden, hge⟩ := evalTree_pos_and_ge sub (2 * s - 1) (by omega)
    refine ⟨Nat.mul_pos (by omega) hden, ?_⟩
    have h1 : (1 : ℚ) ≤ ((evalTree (2 * s - 1) sub).1 : ℚ) / ((evalTree (2 * s - 1) sub).2 : ℚ) := by
      refine le_trans ?_ hge
      have h2s : (0 : ℚ) < ((2 * s - 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < 2 * s - 1 by omega)
      rw [one_le_div h2s]; linarith
    push_cast
    rw [mul_div_mul_comm]
    exact le_mul_of_one_le_right (by positivity) h1
  | TreeCert.peel8 _ sub, s, hs => by
    simp only [evalTree]
    obtain ⟨hden, hge⟩ := evalTree_pos_and_ge sub (8 * s - 1) (by omega)
    refine ⟨Nat.mul_pos (by omega) hden, ?_⟩
    have h1 : (1 : ℚ) ≤ ((evalTree (8 * s - 1) sub).1 : ℚ) / ((evalTree (8 * s - 1) sub).2 : ℚ) := by
      refine le_trans ?_ hge
      have h8s : (0 : ℚ) < ((8 * s - 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < 8 * s - 1 by omega)
      rw [one_le_div h8s]; linarith
    push_cast
    rw [mul_div_mul_comm]
    exact le_mul_of_one_le_right (by positivity) h1
  | TreeCert.peel32 _ _, s, hs => by
    simp only [evalTree]
    refine ⟨Nat.mul_pos (by omega) (by omega), ?_⟩
    have hsq : (3 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs
    have hsub : ((32 * s - 2 : ℕ) : ℚ) = 32 * (s : ℚ) - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    push_cast; rw [hsub, mul_div_mul_comm]
    refine le_mul_of_one_le_right (by positivity) ?_
    rw [one_le_div (by linarith)]; linarith
  | TreeCert.peel128 _ _ _, s, hs => by
    simp only [evalTree]
    refine ⟨Nat.mul_pos (by omega) (by omega), ?_⟩
    have hsq : (3 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs
    have hsub : ((128 * s - 2 : ℕ) : ℚ) = 128 * (s : ℚ) - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    push_cast; rw [hsub, mul_div_mul_comm]
    refine le_mul_of_one_le_right (by positivity) ?_
    rw [one_le_div (by linarith)]; linarith

private lemma evalTree_ge_one (c : TreeCert) {s : ℕ} (hs : 3 ≤ s) :
    (1 : ℚ) ≤ ((evalTree s c).1 : ℚ) / ((evalTree s c).2 : ℚ) := by
  obtain ⟨_, hge⟩ := evalTree_pos_and_ge c s hs
  refine le_trans ?_ hge
  have hs0 : (0 : ℚ) < (s : ℚ) := by exact_mod_cast (show 0 < s by omega)
  rw [one_le_div hs0]; linarith

private lemma child_next_cases_no31 {a y : ℕ} (ha_p : a.Prime) (ha3 : 3 ≤ a) (ha_m3 : a % 3 = 1)
    (hy_p : y.Prime) (hy3 : 3 ≤ y) (hy_m3 : y % 3 = 1)
    (hdvd : a ∣ y + 1) (hsqf : ¬ a ^ 2 ∣ y + 1)
    (hodd223 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ y + 1 → 223 ≤ r) :
    y = 2 * a - 1 ∨ y = 8 * a - 1 ∨ y = 32 * a - 1 ∨ 128 * a - 1 ≤ y := by
  by_cases hoc : ordCompl[2] (y + 1) = a
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hy_m3 ha_m3 hoc
    rcases lt_or_ge t 3 with hlt | hge
    · interval_cases t
      · left; norm_num at ht; omega
      · right; left; norm_num at ht; omega
      · right; right; left; norm_num at ht; omega
    · right; right; right
      have hpow : 128 ≤ 2 ^ (2 * t + 1) := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 7 ≤ 2 * t + 1 by omega)
        norm_num at this; exact this
      have hmul := Nat.mul_le_mul_right a hpow
      omega
  · right; right; right
    obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime ha_p (by omega) hdvd hsqf hoc
    have hr223 := hodd223 r hrp hr2 hrdvd
    have h2ar := two_mul_three_primes_le hy_p hy3 ha_p (by omega) hrp hr2 hrne hdvd hrdvd
    have hmul : 446 * a ≤ 2 * a * r := by nlinarith
    omega

private lemma chain_prod_le_treeCert {P : Finset ℕ}
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 2224 ≤ p ∧ p % 3 = 1 ∧ p ≠ 3967)
    (hP_no31 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 223 ≤ r)
    (hP_sqf : ∀ q ∈ P, ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1) :
    ∀ (c : TreeCert) (L : List ℕ) (hL : L ≠ []),
      (∀ u ∈ L, u ∈ P) →
      (∀ i (hi : i + 1 < L.length), L[i] ∣ L[i + 1] + 1 ∧ 2 * L[i] ≤ L[i + 1] + 1) →
      validTree (L[0]'(List.length_pos_of_ne_nil hL)) c = true →
      ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤
        ((evalTree (L[0]'(List.length_pos_of_ne_nil hL)) c).1 : ℚ) /
        ((evalTree (L[0]'(List.length_pos_of_ne_nil hL)) c).2 : ℚ)
  | TreeCert.std, L, hL, hmemL, hstepL, _ => by
    have hge3 : ∀ y ∈ L, 3 ≤ y := fun y hy => le_trans (by norm_num) (hP_prop y (hmemL y hy)).2.1
    have hcp := chain_prod_le hL hge3 (fun i hi => (hstepL i hi).2)
    set s := L[0]'(List.length_pos_of_ne_nil hL)
    have hs3 : 3 ≤ s := hge3 s (List.getElem_mem (List.length_pos_of_ne_nil hL))
    have hsub : ((s - 1 : ℕ) : ℚ) = (s : ℚ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ s)
    simpa [evalTree, hsub] using hcp
  | TreeCert.peel2 sub, L, hL, hmemL, hstepL, hval => by
    cases L with
    | nil => exact (hL rfl).elim
    | cons a rest =>
      have haP : a ∈ P := hmemL a (by simp)
      have haI := hP_prop a haP
      have ha3 : 3 ≤ a := le_trans (by norm_num) haI.2.1
      cases rest with
      | nil =>
        simp only [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (Finset.notMem_empty _),
          Finset.prod_empty, mul_one, List.getElem_cons_zero]
        exact (evalTree_pos_and_ge (TreeCert.peel2 sub) a ha3).2
      | cons y rest' =>
        have hyP : y ∈ P := hmemL y (by simp)
        have hyI := hP_prop y hyP
        have hadvd : a ∣ y + 1 := by simpa using (hstepL 0 (by simp)).1
        have hge3 : ∀ u ∈ (a :: y :: rest'), 3 ≤ u := fun u hu => le_trans (by norm_num) (hP_prop u (hmemL u hu)).2.1
        have hdbl : ∀ i, (hi : i + 1 < (a :: y :: rest').length) → 2 * (a :: y :: rest')[i] ≤ (a :: y :: rest')[i + 1] + 1 :=
          fun i hi => (hstepL i hi).2
        have ha_not_R : a ∉ (y :: rest').toFinset := by
          intro haR
          obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp haR)
          have hj' : j + 1 < (a :: y :: rest').length := by simp only [List.length_cons] at hj ⊢; omega
          have hlt := chain_strictMono hge3 hdbl 0 (j + 1) (by simp) hj' (by omega)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
          exact ne_of_lt hlt hj_eq.symm
        rw [List.toFinset_cons, Finset.prod_insert ha_not_R]
        simp only [List.getElem_cons_zero, validTree, evalTree] at hval ⊢
        push_cast
        rw [mul_div_mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hcases := child_next_cases_no31 haI.1 ha3 haI.2.2.1 hyI.1 (le_trans (by norm_num) hyI.2.1)
          hyI.2.2.1 hadvd (hP_sqf a haP y hyP) (hP_no31 y hyP)
        have hstepR : ∀ i (hi : i + 1 < (y :: rest').length),
            (y :: rest')[i] ∣ (y :: rest')[i + 1] + 1 ∧ 2 * (y :: rest')[i] ≤ (y :: rest')[i + 1] + 1 := fun i hi => by
          have := hstepL (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
          simpa using this
        rcases hcases with hy2 | hy_ge8
        · have hih := chain_prod_le_treeCert hP_prop hP_no31 hP_sqf sub (y :: rest') (List.cons_ne_nil _ _)
            (fun u hu => hmemL u (List.mem_cons_of_mem a hu)) hstepR (by simpa [hy2] using hval)
          simpa [hy2] using hih
        · have hyge : 8 * a - 1 ≤ y := by rcases hy_ge8 with h8 | h32 | h128 <;> omega
          have hcp := chain_prod_le (L := y :: rest') (List.cons_ne_nil _ _)
            (fun u hu => hge3 u (List.mem_cons_of_mem a hu)) (fun i hi => (hstepR i hi).2)
          simp only [List.getElem_cons_zero] at hcp
          push_cast at hcp
          have hge_sub := (evalTree_pos_and_ge sub (2 * a - 1) (by omega)).2
          refine hcp.trans (le_trans ?_ hge_sub)
          have haq : (3 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha3
          have hyq : 8 * (a : ℚ) - 1 ≤ (y : ℚ) := by
            have h1 : ((8 * a - 1 : ℕ) : ℚ) ≤ (y : ℚ) := by exact_mod_cast hyge
            rw [Nat.cast_sub (by omega)] at h1; push_cast at h1; exact h1
          have h2a : ((2 * a - 1 : ℕ) : ℚ) = 2 * (a : ℚ) - 1 := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [h2a, div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith
  | TreeCert.peel8 d2 sub, L, hL, hmemL, hstepL, hval => by
    cases L with
    | nil => exact (hL rfl).elim
    | cons a rest =>
      have haP : a ∈ P := hmemL a (by simp)
      have haI := hP_prop a haP
      have ha3 : 3 ≤ a := le_trans (by norm_num) haI.2.1
      cases rest with
      | nil =>
        simp only [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (Finset.notMem_empty _),
          Finset.prod_empty, mul_one, List.getElem_cons_zero]
        exact (evalTree_pos_and_ge (TreeCert.peel8 d2 sub) a ha3).2
      | cons y rest' =>
        have hyP : y ∈ P := hmemL y (by simp)
        have hyI := hP_prop y hyP
        have hadvd : a ∣ y + 1 := by simpa using (hstepL 0 (by simp)).1
        have hge3 : ∀ u ∈ (a :: y :: rest'), 3 ≤ u := fun u hu => le_trans (by norm_num) (hP_prop u (hmemL u hu)).2.1
        have hdbl : ∀ i, (hi : i + 1 < (a :: y :: rest').length) → 2 * (a :: y :: rest')[i] ≤ (a :: y :: rest')[i + 1] + 1 :=
          fun i hi => (hstepL i hi).2
        have ha_not_R : a ∉ (y :: rest').toFinset := by
          intro haR
          obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp haR)
          have hj' : j + 1 < (a :: y :: rest').length := by simp only [List.length_cons] at hj ⊢; omega
          have hlt := chain_strictMono hge3 hdbl 0 (j + 1) (by simp) hj' (by omega)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
          exact ne_of_lt hlt hj_eq.symm
        rw [List.toFinset_cons, Finset.prod_insert ha_not_R]
        simp only [List.getElem_cons_zero, validTree, Bool.and_eq_true, evalTree] at hval ⊢
        obtain ⟨hd2, hsub⟩ := hval
        push_cast
        rw [mul_div_mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hcases := child_next_cases_no31 haI.1 ha3 haI.2.2.1 hyI.1 (le_trans (by norm_num) hyI.2.1)
          hyI.2.2.1 hadvd (hP_sqf a haP y hyP) (hP_no31 y hyP)
        have hstepR : ∀ i (hi : i + 1 < (y :: rest').length),
            (y :: rest')[i] ∣ (y :: rest')[i + 1] + 1 ∧ 2 * (y :: rest')[i] ≤ (y :: rest')[i + 1] + 1 := fun i hi => by
          have := hstepL (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
          simpa using this
        rcases hcases with hy2 | hy8 | hy_ge32
        · exact (not_prime_of_isCompWit hd2 (hy2 ▸ hyI.1)).elim
        · have hih := chain_prod_le_treeCert hP_prop hP_no31 hP_sqf sub (y :: rest') (List.cons_ne_nil _ _)
            (fun u hu => hmemL u (List.mem_cons_of_mem a hu)) hstepR (by simpa [hy8] using hsub)
          simpa [hy8] using hih
        · have hyge : 32 * a - 1 ≤ y := by rcases hy_ge32 with h32 | h128 <;> omega
          have hcp := chain_prod_le (L := y :: rest') (List.cons_ne_nil _ _)
            (fun u hu => hge3 u (List.mem_cons_of_mem a hu)) (fun i hi => (hstepR i hi).2)
          simp only [List.getElem_cons_zero] at hcp
          push_cast at hcp
          have hge_sub := (evalTree_pos_and_ge sub (8 * a - 1) (by omega)).2
          refine hcp.trans (le_trans ?_ hge_sub)
          have haq : (3 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha3
          have hyq : 32 * (a : ℚ) - 1 ≤ (y : ℚ) := by
            have h1 : ((32 * a - 1 : ℕ) : ℚ) ≤ (y : ℚ) := by exact_mod_cast hyge
            rw [Nat.cast_sub (by omega)] at h1; push_cast at h1; exact h1
          have h8a : ((8 * a - 1 : ℕ) : ℚ) = 8 * (a : ℚ) - 1 := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [h8a, div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith
  | TreeCert.peel32 d2 d8, L, hL, hmemL, hstepL, hval => by
    cases L with
    | nil => exact (hL rfl).elim
    | cons a rest =>
      have haP : a ∈ P := hmemL a (by simp)
      have haI := hP_prop a haP
      have ha3 : 3 ≤ a := le_trans (by norm_num) haI.2.1
      cases rest with
      | nil =>
        simp only [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (Finset.notMem_empty _),
          Finset.prod_empty, mul_one, List.getElem_cons_zero]
        exact (evalTree_pos_and_ge (TreeCert.peel32 d2 d8) a ha3).2
      | cons y rest' =>
        have hyP : y ∈ P := hmemL y (by simp)
        have hyI := hP_prop y hyP
        have hadvd : a ∣ y + 1 := by simpa using (hstepL 0 (by simp)).1
        have hge3 : ∀ u ∈ (a :: y :: rest'), 3 ≤ u := fun u hu => le_trans (by norm_num) (hP_prop u (hmemL u hu)).2.1
        have hdbl : ∀ i, (hi : i + 1 < (a :: y :: rest').length) → 2 * (a :: y :: rest')[i] ≤ (a :: y :: rest')[i + 1] + 1 :=
          fun i hi => (hstepL i hi).2
        have ha_not_R : a ∉ (y :: rest').toFinset := by
          intro haR
          obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp haR)
          have hj' : j + 1 < (a :: y :: rest').length := by simp only [List.length_cons] at hj ⊢; omega
          have hlt := chain_strictMono hge3 hdbl 0 (j + 1) (by simp) hj' (by omega)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
          exact ne_of_lt hlt hj_eq.symm
        rw [List.toFinset_cons, Finset.prod_insert ha_not_R]
        simp only [List.getElem_cons_zero, validTree, Bool.and_eq_true, evalTree] at hval ⊢
        obtain ⟨hd2, hd8⟩ := hval
        have hsub : ((32 * a - 2 : ℕ) : ℚ) = 32 * (a : ℚ) - 2 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        push_cast; rw [hsub, mul_div_mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hcases := child_next_cases_no31 haI.1 ha3 haI.2.2.1 hyI.1 (le_trans (by norm_num) hyI.2.1)
          hyI.2.2.1 hadvd (hP_sqf a haP y hyP) (hP_no31 y hyP)
        have hyge : 32 * a - 1 ≤ y := by
          rcases hcases with hy2 | hy8 | hy32 | hy128
          · exact (not_prime_of_isCompWit hd2 (hy2 ▸ hyI.1)).elim
          · exact (not_prime_of_isCompWit hd8 (hy8 ▸ hyI.1)).elim
          · omega
          · omega
        have hcp := chain_prod_le (L := y :: rest') (List.cons_ne_nil _ _)
          (fun u hu => hge3 u (List.mem_cons_of_mem a hu))
          (fun i hi => by have := hdbl (i + 1) (by simp only [List.length_cons] at hi ⊢; omega); simpa using this)
        simp only [List.getElem_cons_zero] at hcp
        push_cast at hcp
        refine hcp.trans ?_
        have haq : (3 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha3
        have hyq : 32 * (a : ℚ) - 1 ≤ (y : ℚ) := by
          have h1 : ((32 * a - 1 : ℕ) : ℚ) ≤ (y : ℚ) := by exact_mod_cast hyge
          rw [Nat.cast_sub (by omega)] at h1; push_cast at h1; exact h1
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
  | TreeCert.peel128 d2 d8 d32, L, hL, hmemL, hstepL, hval => by
    cases L with
    | nil => exact (hL rfl).elim
    | cons a rest =>
      have haP : a ∈ P := hmemL a (by simp)
      have haI := hP_prop a haP
      have ha3 : 3 ≤ a := le_trans (by norm_num) haI.2.1
      cases rest with
      | nil =>
        simp only [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (Finset.notMem_empty _),
          Finset.prod_empty, mul_one, List.getElem_cons_zero]
        exact (evalTree_pos_and_ge (TreeCert.peel128 d2 d8 d32) a ha3).2
      | cons y rest' =>
        have hyP : y ∈ P := hmemL y (by simp)
        have hyI := hP_prop y hyP
        have hadvd : a ∣ y + 1 := by simpa using (hstepL 0 (by simp)).1
        have hge3 : ∀ u ∈ (a :: y :: rest'), 3 ≤ u := fun u hu => le_trans (by norm_num) (hP_prop u (hmemL u hu)).2.1
        have hdbl : ∀ i, (hi : i + 1 < (a :: y :: rest').length) → 2 * (a :: y :: rest')[i] ≤ (a :: y :: rest')[i + 1] + 1 :=
          fun i hi => (hstepL i hi).2
        have ha_not_R : a ∉ (y :: rest').toFinset := by
          intro haR
          obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp haR)
          have hj' : j + 1 < (a :: y :: rest').length := by simp only [List.length_cons] at hj ⊢; omega
          have hlt := chain_strictMono hge3 hdbl 0 (j + 1) (by simp) hj' (by omega)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
          exact ne_of_lt hlt hj_eq.symm
        rw [List.toFinset_cons, Finset.prod_insert ha_not_R]
        simp only [List.getElem_cons_zero, validTree, Bool.and_eq_true, evalTree] at hval ⊢
        obtain ⟨⟨hd2, hd8⟩, hd32⟩ := hval
        have hsub : ((128 * a - 2 : ℕ) : ℚ) = 128 * (a : ℚ) - 2 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        push_cast; rw [hsub, mul_div_mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hcases := child_next_cases_no31 haI.1 ha3 haI.2.2.1 hyI.1 (le_trans (by norm_num) hyI.2.1)
          hyI.2.2.1 hadvd (hP_sqf a haP y hyP) (hP_no31 y hyP)
        have hyge : 128 * a - 1 ≤ y := by
          rcases hcases with hy2 | hy8 | hy32 | hy128
          · exact (not_prime_of_isCompWit hd2 (hy2 ▸ hyI.1)).elim
          · exact (not_prime_of_isCompWit hd8 (hy8 ▸ hyI.1)).elim
          · exact (not_prime_of_isCompWit hd32 (hy32 ▸ hyI.1)).elim
          · exact hy128
        have hcp := chain_prod_le (L := y :: rest') (List.cons_ne_nil _ _)
          (fun u hu => hge3 u (List.mem_cons_of_mem a hu))
          (fun i hi => by have := hdbl (i + 1) (by simp only [List.length_cons] at hi ⊢; omega); simpa using this)
        simp only [List.getElem_cons_zero] at hcp
        push_cast at hcp
        refine hcp.trans ?_
        have haq : (3 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha3
        have hyq : 128 * (a : ℚ) - 1 ≤ (y : ℚ) := by
          have h1 : ((128 * a - 1 : ℕ) : ℚ) ≤ (y : ℚ) := by exact_mod_cast hyge
          rw [Nat.cast_sub (by omega)] at h1; push_cast at h1; exact h1
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith

private structure WCert where
  w : ℕ
  c2 : TreeCert
  d8 : ℕ
  c8 : TreeCert
  d32 : ℕ

private def validW (wc : WCert) : Bool :=
  validTree (2 * wc.w - 1) wc.c2 &&
  (if wc.d8 == 0 then validTree (8 * wc.w - 1) wc.c8 else isCompWit (8 * wc.w - 1) wc.d8) &&
  (if wc.d32 == 0 then true else isCompWit (32 * wc.w - 1) wc.d32)

private def mulPair (a b : ℕ × ℕ) : ℕ × ℕ := (a.1 * b.1, a.2 * b.2)

private def evalW (wc : WCert) : ℕ × ℕ :=
  let r2 := evalTree (2 * wc.w - 1) wc.c2
  let r8 := if wc.d8 == 0 then evalTree (8 * wc.w - 1) wc.c8 else (1, 1)
  let r32 := if wc.d32 == 0 then (32 * wc.w, 32 * wc.w - 2) else (1, 1)
  let rt := (192 * wc.w, 192 * wc.w - 4)
  mulPair (mulPair (mulPair r2 r8) r32) rt

private def ltFrac (r : ℕ × ℕ) (num den : ℕ) : Bool :=
  r.1 * den < num * r.2

private lemma evalW_den_pos (wc : WCert) (hw : 3 ≤ wc.w) : 0 < (evalW wc).2 := by
  simp only [evalW, mulPair]
  have h2 := (evalTree_pos_and_ge wc.c2 (2 * wc.w - 1) (by omega)).1
  have h8 : 0 < (if wc.d8 == 0 then evalTree (8 * wc.w - 1) wc.c8 else (1, 1)).2 := by
    split_ifs
    · exact (evalTree_pos_and_ge wc.c8 (8 * wc.w - 1) (by omega)).1
    · decide
  have h32 : 0 < (if wc.d32 == 0 then (32 * wc.w, 32 * wc.w - 2) else (1, 1)).2 := by
    split_ifs <;> omega
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h2 h8) h32) (by omega)

private lemma ltFrac_sound {r : ℕ × ℕ} {num den : ℕ} (hr : 0 < r.2) (hd : 0 < den)
    (h : ltFrac r num den = true) : ((r.1 : ℚ) / (r.2 : ℚ)) ≤ (num : ℚ) / (den : ℚ) := by
  simp only [ltFrac, decide_eq_true_eq] at h
  have hrq : (0 : ℚ) < (r.2 : ℚ) := by exact_mod_cast hr
  have hdq : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hd
  rw [div_le_div_iff₀ hrq hdq]
  exact_mod_cast le_of_lt h


/- ### 11b. Unified `WCert` (`w % 3 = 1`) and `WCert2` (`w % 3 = 2`) certificate tables -/

private structure WCert2 where
  w : ℕ
  c4 : TreeCert
  d16 : ℕ
  c16 : TreeCert
  d64 : ℕ

private def validW2 (wc : WCert2) : Bool :=
  validTree (4 * wc.w - 1) wc.c4 &&
  (if wc.d16 == 0 then validTree (16 * wc.w - 1) wc.c16 else isCompWit (16 * wc.w - 1) wc.d16) &&
  (if wc.d64 == 0 then true else isCompWit (64 * wc.w - 1) wc.d64)

private def evalW2 (wc : WCert2) : ℕ × ℕ :=
  let r4 := evalTree (4 * wc.w - 1) wc.c4
  let r16 := if wc.d16 == 0 then evalTree (16 * wc.w - 1) wc.c16 else (1, 1)
  let r64 := if wc.d64 == 0 then (64 * wc.w, 64 * wc.w - 2) else (1, 1)
  let rt := (384 * wc.w, 384 * wc.w - 4)
  mulPair (mulPair (mulPair r4 r16) r64) rt

private lemma evalW2_den_pos (wc : WCert2) (hw : 3 ≤ wc.w) : 0 < (evalW2 wc).2 := by
  simp only [evalW2, mulPair]
  have h4 := (evalTree_pos_and_ge wc.c4 (4 * wc.w - 1) (by omega)).1
  have h16 : 0 < (if wc.d16 == 0 then evalTree (16 * wc.w - 1) wc.c16 else (1, 1)).2 := by
    split_ifs
    · exact (evalTree_pos_and_ge wc.c16 (16 * wc.w - 1) (by omega)).1
    · decide
  have h64 : 0 < (if wc.d64 == 0 then (64 * wc.w, 64 * wc.w - 2) else (1, 1)).2 := by
    split_ifs <;> omega
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h4 h16) h64) (by omega)

private def primes239 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239]
private def primes331 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331]
private def primes449 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449]

private def survNo31A : List ℕ := [20809, 21031, 22531, 23011, 24391]
private def survNo31B : List ℕ := [15391, 15619, 16519, 16651, 17029, 17839, 18121, 21031, 22531]
private def survNe63A : List ℕ := [20089, 20509, 20641, 20809, 21031, 21169, 21589, 21601, 21859, 22129, 22531, 23011, 23509, 23581, 23929, 24391, 25609, 26029, 27361, 29671, 30781, 35311]
private def survNe63B : List ℕ := [15319, 15331, 15349, 15391, 15619, 15661, 15667, 15739, 15787, 15991, 16087, 16189, 16519, 16651, 16729, 17029, 17191, 17449, 17839, 18121, 18451, 18679, 18979, 19141, 20641, 20809, 21031, 21169, 21859, 22531, 23011, 23509, 24391, 25609, 26029]
private def surv63A : List ℕ := [20047, 20089, 20107, 20347, 20407, 20509, 20611, 20641, 20707, 20809, 20947, 21031, 21169, 21187, 21397, 21481, 21589, 21601, 21661, 21787, 21859, 22027, 22051, 22111, 22129, 22147, 22447, 22531, 22717, 22741, 22777, 22921, 23011, 23071, 23131, 23431, 23509, 23581, 23929, 24391, 24517, 24799, 24979, 25189, 25411, 25609, 25621, 25819, 26029, 26041, 26119, 26479, 26701, 27361, 27751, 28549, 28729, 29209, 29221, 29671, 30319, 30781, 30859, 31771, 32191, 32779, 33301, 34939, 35149, 35311]
private def surv63Bm1 : List ℕ := [15319, 15331, 15349, 15391, 15427, 15541, 15619, 15661, 15667, 15679, 15739, 15787, 15937, 15991, 16087, 16189, 16249, 16267, 16417, 16519, 16651, 16729, 16747, 16879, 16981, 17029, 17107, 17137, 17191, 17257, 17449, 17491, 17659, 17761, 17839, 17989, 18049, 18121, 18217, 18229, 18397, 18451, 18661, 18679, 18787, 18859, 18979, 19141, 19231, 19417, 19477, 19687, 20089, 20347, 20509, 20641, 20809, 21031, 21169, 21589, 21601, 21859, 22027, 22111, 22129, 22447, 22531, 22741, 23011, 23071, 23509, 23581, 23929, 24391, 25411, 25609, 25621, 26029, 26041, 26119, 26479, 26701, 27361, 29671, 30781, 33301, 35311]
private def surv63B : List ℕ := [15319, 15331, 15349, 15391, 15427, 15541, 15619, 15661, 15667, 15679, 15739, 15787, 15937, 15991, 16087, 16189, 16249, 16253, 16267, 16417, 16519, 16651, 16729, 16747, 16879, 16981, 17029, 17107, 17137, 17191, 17257, 17449, 17491, 17659, 17761, 17839, 17989, 18049, 18121, 18217, 18229, 18233, 18397, 18451, 18661, 18679, 18787, 18859, 18979, 19141, 19231, 19417, 19477, 19687, 20089, 20347, 20509, 20641, 20809, 21031, 21169, 21589, 21601, 21859, 22027, 22111, 22129, 22447, 22531, 22741, 23011, 23071, 23509, 23581, 23929, 24391, 25411, 25609, 25621, 26029, 26041, 26119, 26479, 26701, 27361, 29671, 30781, 33301, 35311]

private lemma surv63Bm1_sub_B : surv63Bm1.all (fun x => surv63B.contains x) = true := by
  decide +kernel

open TreeCert in
private def certsW : List WCert := [
  ⟨15319, (peel128 71 5 179), 11, std, 0⟩,
  ⟨15331, (peel32 13 7), 7, std, 0⟩,
  ⟨15349, (peel128 29 5 7), 17, std, 0⟩,
  ⟨15391, (peel2 (peel2 (peel2 (peel128 11 23 7)))), 0, (peel32 7 5), 0⟩,
  ⟨15427, (peel128 5 17 5), 5, std, 17⟩,
  ⟨15541, (peel128 11 7 13), 7, std, 59⟩,
  ⟨15619, (peel2 (peel128 5 17 5)), 0, (peel128 269 7 47), 7⟩,
  ⟨15661, (peel128 37 331 23), 0, (peel128 31 5 89), 7⟩,
  ⟨15667, (peel128 5 7 5), 5, std, 0⟩,
  ⟨15679, (peel128 7 5 797), 43, std, 109⟩,
  ⟨15739, (peel128 11 5 251), 37, std, 0⟩,
  ⟨15787, (peel8 5 (peel8 5 (peel128 5 7 5))), 5, std, 7⟩,
  ⟨15937, (peel128 5 17 5), 5, std, 17⟩,
  ⟨15991, (peel8 167 (peel128 7 5 23)), 19, std, 0⟩,
  ⟨16087, (peel128 5 7 5), 5, std, 0⟩,
  ⟨16189, (peel128 13 5 7), 67, std, 0⟩,
  ⟨16249, (peel128 103 5 173), 61, std, 7⟩,
  ⟨16267, (peel8 5 (peel128 5 41 5)), 5, std, 19⟩,
  ⟨16417, (peel128 5 31 5), 5, std, 7⟩,
  ⟨16519, (peel32 7 5), 0, (peel2 (peel8 569 std)), 331⟩,
  ⟨16651, (peel2 (peel2 (peel2 (peel2 std)))), 31, std, 13⟩,
  ⟨16729, (peel128 7 5 223), 0, (peel2 (peel128 107 59 7)), 13⟩,
  ⟨16747, (peel128 5 13 5), 5, std, 167⟩,
  ⟨16879, (peel32 181 5), 13, std, 7⟩,
  ⟨16981, (peel128 7 13 73), 17, std, 43⟩,
  ⟨17029, (peel2 (peel8 5 (peel128 5 11 5))), 59, std, 0⟩,
  ⟨17107, (peel128 5 191 5), 5, std, 23⟩,
  ⟨17137, (peel128 5 7 5), 5, std, 11⟩,
  ⟨17191, (peel8 7 (peel128 151 5 19)), 13, std, 0⟩,
  ⟨17257, (peel128 5 43 5), 5, std, 7⟩,
  ⟨17449, (peel128 71 5 7), 0, (peel32 7 61), 37⟩,
  ⟨17491, (peel8 43 (peel32 71 5)), 17, std, 347⟩,
  ⟨17659, (peel128 23 5 7), 13, std, 23⟩,
  ⟨17761, (peel128 19 13 17), 11, std, 7⟩,
  ⟨17839, (peel2 (peel128 5 11 5)), 0, (peel2 (peel2 std)), 599⟩,
  ⟨17989, (peel128 7 5 239), 23, std, 0⟩,
  ⟨18049, (peel128 11 5 37), 13, std, 41⟩,
  ⟨18121, (peel2 (peel2 (peel128 19 281 13))), 0, (peel128 7 5 17), 491⟩,
  ⟨18217, (peel128 5 383 5), 5, std, 479⟩,
  ⟨18229, (peel128 17 5 31), 7, std, 31⟩,
  ⟨18397, (peel128 5 7 5), 5, std, 0⟩,
  ⟨18439, (peel128 131 5 421), 7, std, 83⟩,
  ⟨18451, (peel128 7 11 19), 0, (peel32 31 5), 0⟩,
  ⟨18457, (peel128 5 197 5), 5, std, 11⟩,
  ⟨18637, (peel128 5 37 5), 5, std, 47⟩,
  ⟨18661, (peel128 7 293 13), 0, (peel32 11 5), 19⟩,
  ⟨18679, (peel2 (peel128 5 17 5)), 23, std, 13⟩,
  ⟨18787, (peel8 5 (peel128 5 53 5)), 5, std, 11⟩,
  ⟨18859, (peel128 241 5 151), 7, std, 0⟩,
  ⟨18979, (peel2 (peel8 5 (peel8 5 (peel8 5 std)))), 149, std, 7⟩,
  ⟨19141, (peel2 (peel128 19 79 7)), 13, std, 0⟩,
  ⟨19231, (peel8 13 (peel128 11 5 7)), 23, std, 7⟩,
  ⟨19417, (peel8 5 (peel8 5 (peel128 5 11 5))), 5, std, 0⟩,
  ⟨19477, (peel128 5 13 5), 5, std, 0⟩,
  ⟨19489, (peel32 137 5), 7, std, 113⟩,
  ⟨19609, (peel128 41 5 73), 11, std, 7⟩,
  ⟨19687, (peel8 5 (peel128 5 79 5)), 5, std, 19⟩,
  ⟨19699, (peel128 11 5 17), 7, std, 739⟩,
  ⟨19867, (peel128 5 7 5), 5, std, 23⟩,
  ⟨20047, (peel128 5 41 5), 5, std, 47⟩,
  ⟨20089, (peel128 7 5 31), 0, (peel32 293 13), 31⟩,
  ⟨20107, (peel128 5 389 5), 5, std, 11⟩,
  ⟨20347, (peel8 5 (peel128 5 7 5)), 5, std, 0⟩,
  ⟨20407, (peel8 5 (peel128 5 197 5)), 5, std, 7⟩,
  ⟨20509, (peel32 7 5), 0, (peel8 11 (peel32 7 5)), 41⟩,
  ⟨20611, (peel128 19 43 13), 23, std, 47⟩,
  ⟨20641, (peel2 (peel128 11 37 13)), 61, std, 107⟩,
  ⟨20707, (peel128 5 7 5), 5, std, 13⟩,
  ⟨20809, (peel2 (peel128 5 11 5)), 0, (peel128 7 19 31), 257⟩,
  ⟨20947, (peel128 5 73 5), 5, std, 0⟩,
  ⟨21031, (peel2 (peel8 83 (peel2 (peel128 5 7 5)))), 0, (peel128 97 5 7), 11⟩,
  ⟨21169, (peel2 (peel128 5 7 5)), 7, std, 19⟩,
  ⟨21187, (peel128 5 257 5), 5, std, 0⟩,
  ⟨21397, (peel8 5 (peel128 5 7 5)), 5, std, 19⟩,
  ⟨21481, (peel8 11 (peel128 307 5 67)), 13, std, 367⟩,
  ⟨21559, (peel128 7 5 71), 13, std, 11⟩,
  ⟨21589, (peel2 (peel128 5 7 5)), 7, std, 191⟩,
  ⟨21601, (peel8 7 (peel128 167 5 113)), 0, (peel128 53 5 13), 0⟩,
  ⟨21661, (peel32 23 13), 149, std, 23⟩,
  ⟨21787, (peel8 5 (peel128 5 17 5)), 5, std, 197⟩,
  ⟨21799, (peel128 17 5 29), 7, std, 13⟩,
  ⟨21817, (peel128 5 11 5), 5, std, 71⟩,
  ⟨21859, (peel2 (peel8 5 (peel128 5 17 5))), 31, std, 61⟩,
  ⟨22027, (peel8 5 (peel128 5 7 5)), 5, std, 0⟩,
  ⟨22051, (peel128 193 7 53), 7, std, 0⟩,
  ⟨22111, (peel8 59 (peel128 347 5 13)), 0, (peel128 7 5 31), 13⟩,
  ⟨22129, (peel2 (peel128 5 11 5)), 23, std, 7⟩,
  ⟨22147, (peel128 5 11 5), 5, std, 0⟩,
  ⟨22447, (peel8 5 (peel128 5 7 5)), 5, std, 0⟩,
  ⟨22531, (peel2 (peel2 (peel128 11 37 79))), 0, (peel32 7 5), 0⟩,
  ⟨22669, (peel128 11 5 19), 151, std, 17⟩,
  ⟨22717, (peel8 5 (peel128 5 19 5)), 5, std, 7⟩,
  ⟨22741, (peel128 13 11 7), 0, (peel128 7 5 29), 0⟩,
  ⟨22777, (peel8 5 (peel128 5 443 5)), 5, std, 37⟩,
  ⟨22807, (peel128 5 7 5), 5, std, 229⟩,
  ⟨22921, (peel8 17 (peel128 7 5 1567)), 29, std, 83⟩,
  ⟨23011, (peel2 (peel2 (peel128 23 11 7))), 0, (peel128 13 5 23), 7⟩,
  ⟨23071, (peel32 7 11), 0, (peel2 (peel8 5 std)), 239⟩,
  ⟨23131, (peel128 11 61 653), 211, std, 0⟩,
  ⟨23431, (peel8 17 (peel2 (peel128 5 239 5))), 13, std, 7⟩,
  ⟨23497, (peel128 5 61 5), 5, std, 829⟩,
  ⟨23509, (peel2 (peel8 5 (peel128 5 7 5))), 13, std, 0⟩,
  ⟨23581, (peel2 (peel128 41 11 163)), 71, std, 617⟩,
  ⟨23677, (peel8 5 (peel128 5 1151 5)), 5, std, 19⟩,
  ⟨23761, (peel128 101 23 79), 433, std, 29⟩,
  ⟨23767, (peel128 5 13 5), 5, std, 7⟩,
  ⟨23827, (peel8 5 (peel128 5 11 5)), 5, std, 13⟩,
  ⟨23857, (peel128 5 7 5), 5, std, 0⟩,
  ⟨23869, (peel32 7 5), 257, std, 11⟩,
  ⟨23899, (peel32 109 5), 7, std, 269⟩,
  ⟨23929, (peel2 (peel128 5 619 5)), 47, std, 0⟩,
  ⟨24061, (peel128 157 11 29), 23, std, 7⟩,
  ⟨24097, (peel128 5 17 5), 5, std, 17⟩,
  ⟨24169, (peel128 277 5 7), 239, std, 0⟩,
  ⟨24337, (peel128 5 29 5), 5, std, 103⟩,
  ⟨24379, (peel128 13 5 7), 101, std, 0⟩,
  ⟨24391, (peel2 (peel2 (peel8 19 (peel2 std)))), 0, (peel128 29 5 7), 59⟩,
  ⟨24517, (peel8 5 (peel8 5 (peel128 5 31 5))), 5, std, 0⟩,
  ⟨24631, (peel128 83 37 7), 17, std, 29⟩,
  ⟨24697, (peel128 5 7 5), 5, std, 23⟩,
  ⟨24709, (peel128 7 5 37), 43, std, 17⟩,
  ⟨24799, (peel128 281 5 7), 0, (peel128 7 19 13), 71⟩,
  ⟨24841, (peel128 67 53 7), 37, std, 13⟩,
  ⟨24979, (peel128 11 5 13), 0, (peel128 79 617 7), 29⟩,
  ⟨25111, (peel128 11 383 31), 19, std, 7⟩,
  ⟨25171, (peel128 7 13 109), 59, std, 0⟩,
  ⟨25189, (peel32 53 5), 0, (peel128 467 67 7), 11⟩,
  ⟨25411, (peel2 (peel128 13 7 401)), 7, std, 83⟩,
  ⟨25447, (peel128 5 11 5), 5, std, 7⟩,
  ⟨25579, (peel128 101 5 557), 7, std, 449⟩,
  ⟨25609, (peel2 (peel8 5 (peel128 5 7 5))), 0, (peel128 29 11 7), 0⟩,
  ⟨25621, (peel2 (peel32 97 7)), 7, std, 13⟩,
  ⟨25741, (peel128 19 37 73), 43, std, 7⟩,
  ⟨25759, (peel128 7 5 13), 251, std, 0⟩,
  ⟨25819, (peel128 61 5 17), 0, (peel8 13 (peel2 std)), 347⟩,
  ⟨26029, (peel2 (peel128 5 19 5)), 0, (peel128 19 17 7), 0⟩,
  ⟨26041, (peel2 (peel128 41 7 19)), 7, std, 31⟩,
  ⟨26119, (peel2 (peel128 5 13 5)), 223, std, 7⟩,
  ⟨26161, (peel32 269 89), 13, std, 7⟩,
  ⟨26227, (peel8 5 (peel128 5 7 5)), 5, std, 31⟩,
  ⟨26251, (peel128 13 7 137), 7, std, 47⟩,
  ⟨26407, (peel128 5 19 5), 5, std, 83⟩,
  ⟨26431, (peel128 7 53 17), 353, std, 271⟩,
  ⟨26479, (peel2 (peel128 5 547 5)), 19, std, 13⟩,
  ⟨26539, (peel128 19 5 13), 11, std, 7⟩,
  ⟨26557, (peel8 5 (peel128 5 641 5)), 5, std, 13⟩,
  ⟨26641, (peel32 7 73), 67, std, 11⟩,
  ⟨26701, (peel2 (peel8 23 (peel128 31 5 2381))), 227, std, 0⟩,
  ⟨26959, (peel32 11 5), 23, std, 7⟩,
  ⟨27061, (peel32 7 43), 37, std, 107⟩,
  ⟨27067, (peel128 5 53 5), 5, std, 29⟩,
  ⟨27091, (peel32 11 7), 7, std, 419⟩,
  ⟨27109, (peel128 13 5 7), 137, std, 0⟩,
  ⟨27211, (peel128 31 23 1019), 0, (peel128 163 5 79), 7⟩,
  ⟨27259, (peel32 107 5), 7, std, 13⟩,
  ⟨27271, (peel32 7 109), 29, std, 0⟩,
  ⟨27337, (peel128 5 277 5), 5, std, 7⟩,
  ⟨27361, (peel2 (peel128 13 263 47)), 0, (peel32 7 5), 17⟩,
  ⟨27487, (peel128 5 23 5), 5, std, 0⟩,
  ⟨27529, (peel128 29 5 7), 11, std, 31⟩,
  ⟨27691, (peel128 7 11 1187), 17, std, 349⟩,
  ⟨27751, (peel8 11 (peel32 7 5)), 0, (peel128 31 5 7), 151⟩,
  ⟨27817, (peel128 5 29 5), 5, std, 43⟩,
  ⟨27919, (peel128 17 5 151), 149, std, 0⟩,
  ⟨27961, (peel128 97 37 17), 19, std, 11⟩,
  ⟨27967, (peel8 5 (peel8 5 (peel128 5 7 5))), 5, std, 7⟩,
  ⟨28027, (peel128 5 269 5), 5, std, 11⟩,
  ⟨28051, (peel8 29 (peel128 41 5 7)), 349, std, 7⟩,
  ⟨28057, (peel128 5 7 5), 5, std, 271⟩,
  ⟨28099, (peel128 71 5 13), 7, std, 89⟩,
  ⟨28201, (peel8 13 (peel2 (peel128 5 7 5))), 17, std, 53⟩,
  ⟨28219, (peel128 41 5 23), 0, (peel128 29 7 17), 7⟩,
  ⟨28351, (peel32 151 7), 7, std, 13⟩,
  ⟨28387, (peel8 5 (peel128 5 977 5)), 5, std, 7⟩,
  ⟨28411, (peel128 11 41 7), 167, std, 0⟩,
  ⟨28429, (peel32 17 5), 0, (peel128 11 7 829), 7⟩,
  ⟨28447, (peel128 5 13 5), 5, std, 61⟩,
  ⟨28537, (peel128 5 83 5), 5, std, 0⟩,
  ⟨28549, (peel2 (peel128 5 457 5)), 353, std, 37⟩,
  ⟨28597, (peel128 5 67 5), 5, std, 7⟩,
  ⟨28621, (peel128 239 61 7), 101, std, 11⟩,
  ⟨28687, (peel128 5 7 5), 5, std, 11⟩,
  ⟨28729, (peel2 (peel128 5 7 5)), 7, std, 211⟩,
  ⟨28927, (peel128 5 131 5), 5, std, 0⟩,
  ⟨29077, (peel128 5 11 5), 5, std, 887⟩,
  ⟨29209, (peel2 (peel128 5 83 5)), 181, std, 13⟩,
  ⟨29221, (peel2 (peel128 11 19 7)), 17, std, 0⟩,
  ⟨29269, (peel128 11 5 13), 41, std, 7⟩,
  ⟨29287, (peel128 5 619 5), 5, std, 13⟩,
  ⟨29347, (peel8 5 (peel128 5 631 5)), 5, std, 11⟩,
  ⟨29527, (peel128 5 7 5), 5, std, 23⟩,
  ⟨29599, (peel128 11 5 23), 107, std, 13⟩,
  ⟨29611, (peel32 83 7), 7, std, 11⟩,
  ⟨29641, (peel32 53 41), 11, std, 353⟩,
  ⟨29671, (peel2 (peel2 (peel8 13 (peel128 7 5 83)))), 13, std, 0⟩,
  ⟨29917, (peel128 5 127 5), 5, std, 47⟩,
  ⟨30109, (peel128 83 5 223), 79, std, 7⟩,
  ⟨30169, (peel32 7 5), 11, std, 0⟩,
  ⟨30187, (peel128 5 311 5), 5, std, 0⟩,
  ⟨30319, (peel128 173 5 31), 0, (peel2 (peel2 std)), 7⟩,
  ⟨30367, (peel128 5 7 5), 5, std, 881⟩,
  ⟨30469, (peel128 17 5 7), 19, std, 11⟩,
  ⟨30529, (peel32 19 5), 13, std, 7⟩,
  ⟨30577, (peel128 5 7 5), 5, std, 0⟩,
  ⟨30631, (peel32 7 13), 11, std, 19⟩,
  ⟨30649, (peel128 43 5 19), 17, std, 97⟩,
  ⟨30781, (peel2 (peel2 (peel128 11 23 7))), 0, (peel128 587 5 1307), 7⟩,
  ⟨30829, (peel128 317 5 13), 7, std, 17⟩,
  ⟨30841, (peel8 7 (peel32 43 5)), 13, std, 41⟩,
  ⟨30859, (peel2 (peel8 5 (peel128 5 7 5))), 173, std, 19⟩,
  ⟨30931, (peel128 13 17 7), 97, std, 11⟩,
  ⟨31069, (peel128 151 5 421), 199, std, 29⟩,
  ⟨31237, (peel128 5 17 5), 5, std, 13⟩,
  ⟨31249, (peel128 11 5 31), 7, std, 31⟩,
  ⟨31267, (peel128 5 151 5), 5, std, 463⟩,
  ⟨31327, (peel8 5 (peel128 5 109 5)), 5, std, 7⟩,
  ⟨31387, (peel128 5 11 5), 5, std, 83⟩,
  ⟨31657, (peel128 5 691 5), 5, std, 11⟩,
  ⟨31699, (peel32 103 5), 13, std, 53⟩,
  ⟨31771, (peel2 (peel2 (peel8 11 (peel128 7 5 23)))), 17, std, 19⟩,
  ⟨31849, (peel128 7 5 1321), 0, (peel2 (peel8 11 std)), 17⟩,
  ⟨31891, (peel8 7 (peel32 17 5)), 0, (peel2 (peel128 5 11 5)), 47⟩,
  ⟨31957, (peel128 5 13 5), 5, std, 7⟩,
  ⟨32077, (peel128 5 317 5), 5, std, 101⟩,
  ⟨32119, (peel2 (peel8 5 (peel128 5 7 5))), 263, std, 11⟩,
  ⟨32191, (peel2 (peel128 11 641 757)), 43, std, 0⟩,
  ⟨32257, (peel128 5 7 5), 5, std, 17⟩,
  ⟨32359, (peel128 71 5 7), 0, (peel32 7 167), 17⟩,
  ⟨32587, (peel128 5 59 5), 5, std, 7⟩,
  ⟨32647, (peel128 5 61 5), 5, std, 11⟩,
  ⟨32707, (peel128 5 11 5), 5, std, 163⟩,
  ⟨32719, (peel2 (peel128 5 7 5)), 7, std, 13⟩,
  ⟨32749, (peel128 29 5 73), 19, std, 619⟩,
  ⟨32779, (peel2 (peel128 5 41 5)), 0, (peel128 7 19 599), 11⟩,
  ⟨32839, (peel128 23 5 1237), 29, std, 7⟩,
  ⟨32941, (peel128 7 59 1307), 11, std, 67⟩,
  ⟨33151, (peel32 7 191), 0, (peel32 13 5), 127⟩,
  ⟨33181, (peel2 (peel32 11 7)), 7, std, 157⟩,
  ⟨33301, (peel2 (peel2 (peel2 (peel2 std)))), 17, std, 7⟩,
  ⟨33349, (peel32 13 5), 7, std, 0⟩,
  ⟨33427, (peel128 5 53 5), 5, std, 7⟩,
  ⟨33487, (peel8 5 (peel128 5 41 5)), 5, std, 601⟩,
  ⟨33529, (peel32 7 5), 347, std, 23⟩,
  ⟨33577, (peel128 5 41 5), 5, std, 13⟩,
  ⟨33637, (peel128 5 89 5), 5, std, 7⟩,
  ⟨33739, (peel128 7 5 23), 43, std, 0⟩,
  ⟨33769, (peel128 293 5 701), 7, std, 11⟩,
  ⟨33871, (peel8 61 (peel128 31 5 149)), 0, (peel32 7 5), 0⟩,
  ⟨33889, (peel32 11 5), 19, std, 7⟩,
  ⟨33967, (peel8 5 (peel8 5 (peel128 5 157 5))), 5, std, 11⟩,
  ⟨33997, (peel128 5 103 5), 5, std, 0⟩,
  ⟨34057, (peel8 5 (peel128 5 11 5)), 5, std, 7⟩,
  ⟨34141, (peel32 17 13), 0, (peel2 (peel128 5 7 5)), 7⟩,
  ⟨34261, (peel128 43 401 13), 11, std, 0⟩,
  ⟨34369, (peel128 7 5 83), 0, (peel32 11 241), 0⟩,
  ⟨34501, (peel128 59 17 7), 0, (peel32 7 5), 17⟩,
  ⟨34537, (peel8 5 (peel128 5 13 5)), 5, std, 1013⟩,
  ⟨34729, (peel128 53 5 13), 17, std, 7⟩,
  ⟨34747, (peel128 5 167 5), 5, std, 13⟩,
  ⟨34849, (peel2 (peel128 5 37 5)), 79, std, 19⟩,
  ⟨34939, (peel2 (peel8 5 (peel128 5 151 5))), 0, (peel128 239 7 13), 7⟩,
  ⟨35059, (peel32 17 5), 131, std, 13⟩,
  ⟨35089, (peel128 19 5 7), 0, (peel8 7 (peel128 31 5 313)), 11⟩,
  ⟨35149, (peel2 (peel128 5 19 5)), 0, (peel128 19 7 239), 7⟩,
  ⟨35251, (peel32 7 127), 11, std, 0⟩,
  ⟨35311, (peel2 (peel2 (peel8 17 (peel128 839 5 7)))), 0, (peel2 (peel128 5 383 5)), 0⟩,
  ⟨35461, (peel8 7 (peel128 17 5 41)), 0, (peel128 113 5 17), 23⟩,
  ⟨35491, (peel2 (peel32 11 7)), 7, std, 0⟩,
  ⟨35617, (peel128 5 7 5), 5, std, 11⟩,
  ⟨35671, (peel128 7 173 23), 139, std, 79⟩,
  ⟨35677, (peel128 5 11 5), 5, std, 199⟩,
  ⟨35797, (peel128 5 151 5), 5, std, 491⟩,
  ⟨35911, (peel128 379 7 1021), 7, std, 0⟩,
  ⟨36037, (peel128 5 7 5), 5, std, 0⟩,
  ⟨36241, (peel2 (peel128 19 281 13)), 11, std, 7⟩,
  ⟨36307, (peel128 5 61 5), 5, std, 13⟩,
  ⟨36451, (peel8 211 (peel2 (peel128 5 97 5))), 163, std, 7⟩,
  ⟨36469, (peel128 7 5 71), 0, (peel2 (peel128 11 599 7)), 53⟩,
  ⟨36571, (peel128 19 137 67), 11, std, 0⟩,
  ⟨36709, (peel2 (peel128 5 7 5)), 7, std, 0⟩,
  ⟨36739, (peel2 (peel8 5 (peel128 5 7 5))), 19, std, 11⟩,
  ⟨36781, (peel32 13 19), 0, (peel2 (peel128 5 47 5)), 59⟩,
  ⟨36847, (peel128 5 17 5), 5, std, 17⟩,
  ⟨37039, (peel2 (peel128 5 13 5)), 199, std, 7⟩,
  ⟨37159, (peel2 (peel8 5 (peel128 5 7 5))), 13, std, 29⟩,
  ⟨37189, (peel128 11 5 7), 29, std, 0⟩,
  ⟨37357, (peel128 5 17 5), 5, std, 17⟩,
  ⟨37507, (peel128 5 7 5), 5, std, 29⟩,
  ⟨37567, (peel128 5 647 5), 5, std, 79⟩,
  ⟨37591, (peel32 53 7), 7, std, 211⟩,
  ⟨37861, (peel128 37 433 7), 13, std, 11⟩,
  ⟨37897, (peel128 5 43 5), 5, std, 0⟩,
  ⟨37957, (peel8 5 (peel8 5 (peel8 5 (peel128 5 43 5)))), 5, std, 0⟩,
  ⟨38167, (peel128 5 313 5), 5, std, 67⟩,
  ⟨38281, (peel128 19 79 7), 0, (peel32 7 5), 0⟩,
  ⟨38299, (peel128 307 5 41), 17, std, 7⟩,
  ⟨38377, (peel128 5 17 5), 5, std, 17⟩,
  ⟨38569, (peel128 7 5 17), 0, (peel32 19 311), 13⟩,
  ⟨38821, (peel128 7 13 977), 0, (peel2 (peel128 5 11 5)), 0⟩,
  ⟨39079, (peel128 19 5 7), 11, std, 0⟩,
  ⟨39097, (peel8 5 (peel128 5 223 5)), 5, std, 7⟩,
  ⟨39139, (peel128 17 5 37), 353, std, 7⟩,
  ⟨39439, (peel128 73 5 1019), 7, std, 271⟩,
  ⟨39451, (peel128 7 67 43), 29, std, 41⟩,
  ⟨39667, (peel128 5 31 5), 5, std, 0⟩,
  ⟨39679, (peel32 43 5), 0, (peel2 (peel32 53 11)), 541⟩,
  ⟨39769, (peel2 (peel128 5 13 5)), 71, std, 7⟩,
  ⟨39829, (peel128 7 5 181), 17, std, 113⟩,
  ⟨39847, (peel8 5 (peel8 5 (peel128 5 43 5))), 5, std, 89⟩,
  ⟨39901, (peel32 13 7), 7, std, 107⟩,
  ⟨39937, (peel128 5 139 5), 5, std, 7⟩,
  ⟨40039, (peel32 7 5), 59, std, 11⟩,
  ⟨40087, (peel128 5 19 5), 5, std, 0⟩,
  ⟨40111, (peel2 (peel128 11 7 683)), 7, std, 17⟩,
  ⟨40237, (peel128 5 7 5), 5, std, 11⟩,
  ⟨40351, (peel128 103 109 79), 0, (peel128 37 5 7), 47⟩,
  ⟨40357, (peel8 5 (peel128 5 31 5)), 5, std, 7⟩,
  ⟨40459, (peel32 7 5), 31, std, 43⟩,
  ⟨40507, (peel128 5 739 5), 5, std, 113⟩,
  ⟨40591, (peel128 229 227 7), 13, std, 0⟩,
  ⟨40759, (peel128 13 5 7), 23, std, 37⟩,
  ⟨40819, (peel32 11 5), 251, std, 7⟩,
  ⟨40927, (peel128 5 13 5), 5, std, 17⟩,
  ⟨41011, (peel128 41 23 7), 79, std, 0⟩,
  ⟨41077, (peel128 5 7 5), 5, std, 0⟩,
  ⟨41131, (peel128 7 17 53), 47, std, 17⟩,
  ⟨41281, (peel128 11 37 13), 0, (peel2 (peel128 5 7 5)), 7⟩,
  ⟨41491, (peel2 (peel2 (peel128 19 11 7))), 37, std, 7⟩,
  ⟨41539, (peel32 13 5), 7, std, 17⟩,
  ⟨41611, (peel128 11 71 113), 0, (peel2 (peel128 5 521 5)), 13⟩,
  ⟨41617, (peel128 5 11 5), 5, std, 7⟩,
  ⟨41719, (peel128 7 5 199), 11, std, 0⟩,
  ⟨41809, (peel128 11 5 7), 59, std, 23⟩,
  ⟨41851, (peel8 13 (peel128 131 5 53)), 11, std, 31⟩,
  ⟨41887, (peel128 5 271 5), 5, std, 11⟩,
  ⟨42061, (peel8 83 (peel2 (peel128 5 7 5))), 29, std, 0⟩,
  ⟨42157, (peel128 5 397 5), 5, std, 13⟩,
  ⟨42337, (peel128 5 7 5), 5, std, 331⟩,
  ⟨42349, (peel32 7 5), 0, (peel128 37 17 13), 11⟩,
  ⟨42397, (peel8 5 (peel128 5 7 5)), 5, std, 257⟩,
  ⟨42457, (peel128 5 17 5), 5, std, 7⟩,
  ⟨42649, (peel128 31 5 7), 0, (peel32 7 37), 41⟩,
  ⟨42667, (peel128 5 23 5), 5, std, 7⟩,
  ⟨42727, (peel128 5 107 5), 5, std, 29⟩,
  ⟨42859, (peel128 251 5 7), 0, (peel32 7 17), 13⟩,
  ⟨42967, (peel128 5 7 5), 5, std, 17⟩,
  ⟨43177, (peel128 5 7 5), 5, std, 863⟩,
  ⟨43207, (peel128 5 59 5), 5, std, 11⟩,
  ⟨43591, (peel8 11 (peel2 (peel128 5 163 5))), 241, std, 7⟩,
  ⟨43627, (peel128 5 61 5), 5, std, 19⟩,
  ⟨43669, (peel2 (peel128 5 13 5)), 47, std, 11⟩,
  ⟨43711, (peel8 29 (peel128 7 5 97)), 13, std, 31⟩,
  ⟨43717, (peel8 5 (peel128 5 17 5)), 5, std, 7⟩,
  ⟨43759, (peel128 101 5 19), 283, std, 7⟩,
  ⟨43777, (peel8 5 (peel8 5 (peel128 5 41 5))), 5, std, 0⟩,
  ⟨43987, (peel128 5 17 5), 5, std, 17⟩,
  ⟨44059, (peel32 29 5), 7, std, 151⟩,
  ⟨44089, (peel2 (peel8 5 (peel128 5 7 5))), 0, (peel2 (peel128 31 733 2083)), 17⟩,
  ⟨44119, (peel128 11 5 7), 0, (peel8 7 (peel128 11 5 5081)), 29⟩,
  ⟨44131, (peel2 (peel128 13 227 7)), 0, (peel128 107 5 7), 11⟩,
  ⟨44257, (peel128 5 11 5), 5, std, 0⟩,
  ⟨44371, (peel2 (peel2 (peel2 (peel128 223 23 7)))), 137, std, 41⟩,
  ⟨44449, (peel128 7 5 41), 0, (peel2 (peel128 47 41 7)), 0⟩,
  ⟨44497, (peel128 5 17 5), 5, std, 13⟩,
  ⟨44647, (peel128 5 7 5), 5, std, 0⟩,
  ⟨44917, (peel128 5 11 5), 5, std, 61⟩,
  ⟨44959, (peel2 (peel8 5 (peel128 5 13 5))), 13, std, 0⟩,
  ⟨45061, (peel2 (peel128 11 37 79)), 19, std, 7⟩,
  ⟨45541, (peel8 7 (peel2 (peel128 5 19 5))), 17, std, 373⟩,
  ⟨45691, (peel8 19 (peel128 29 5 7)), 0, (peel2 (peel128 5 7 5)), 7⟩,
  ⟨45697, (peel128 5 7 5), 5, std, 683⟩,
  ⟨45757, (peel128 5 191 5), 5, std, 31⟩,
  ⟨45979, (peel128 353 5 47), 0, (peel128 19 37 7), 11⟩,
  ⟨46021, (peel2 (peel128 23 11 7)), 347, std, 19⟩,
  ⟨46279, (peel32 17 5), 23, std, 7⟩,
  ⟨46381, (peel128 7 211 19), 43, std, 29⟩,
  ⟨46411, (peel2 (peel2 (peel128 67 7 523))), 7, std, 1163⟩,
  ⟨46447, (peel8 5 (peel128 5 773 5)), 5, std, 7⟩,
  ⟨46471, (peel128 151 19 7), 11, std, 0⟩,
  ⟨46549, (peel128 7 5 271), 307, std, 313⟩,
  ⟨46567, (peel128 5 11 5), 5, std, 281⟩,
  ⟨46747, (peel128 5 7 5), 5, std, 61⟩,
  ⟨46819, (peel2 (peel128 5 1129 5)), 37, std, 19⟩,
  ⟨46957, (peel128 5 7 5), 5, std, 479⟩,
  ⟨47017, (peel8 5 (peel128 5 7 5)), 5, std, 0⟩,
  ⟨47059, (peel128 19 5 7), 0, (peel128 7 11 41), 31⟩,
  ⟨47137, (peel8 5 (peel128 5 229 5)), 5, std, 0⟩,
  ⟨47161, (peel128 41 11 163), 0, (peel2 (peel128 5 7 5)), 7⟩,
  ⟨47221, (peel128 7 23 1229), 13, std, 877⟩,
  ⟨47287, (peel128 5 61 5), 5, std, 7⟩,
  ⟨47389, (peel128 7 5 47), 367, std, 19⟩,
  ⟨47419, (peel128 11 5 59), 7, std, 37⟩,
  ⟨47497, (peel128 5 19 5), 5, std, 7⟩,
  ⟨47629, (peel128 19 5 1163), 7, std, 11⟩,
  ⟨47659, (peel2 (peel8 5 (peel128 5 7 5))), 11, std, 17⟩,
  ⟨47701, (peel128 13 43 1321), 0, (peel128 11 5 7), 0⟩,
  ⟨47791, (peel2 (peel32 37 89)), 11, std, 7⟩,
  ⟨47809, (peel128 7 5 53), 97, std, 167⟩,
  ⟨47857, (peel128 5 619 5), 5, std, 89⟩,
  ⟨47869, (peel2 (peel128 5 11 5)), 293, std, 0⟩,
  ⟨48049, (peel2 (peel128 5 7 5)), 7, std, 233⟩,
  ⟨48079, (peel128 11 5 61), 13, std, 587⟩,
  ⟨48091, (peel128 13 7 19), 7, std, 11⟩,
  ⟨48247, (peel128 5 101 5), 5, std, 47⟩,
  ⟨48259, (peel128 137 5 17), 7, std, 1187⟩,
  ⟨48487, (peel128 5 751 5), 5, std, 11⟩,
  ⟨48541, (peel128 11 73 1451), 257, std, 0⟩,
  ⟨48589, (peel2 (peel128 5 23 5)), 0, (peel2 (peel2 std)), 7⟩,
  ⟨48751, (peel128 109 19 421), 67, std, 11⟩,
  ⟨48781, (peel2 (peel8 19 (peel2 (peel128 5 97 5)))), 11, std, 17⟩,
  ⟨48889, (peel128 283 5 19), 7, std, 107⟩,
  ⟨48907, (peel128 5 47 5), 5, std, 0⟩,
  ⟨49009, (peel2 (peel8 5 (peel128 5 31 5))), 17, std, 7⟩,
  ⟨49369, (peel128 59 5 7), 29, std, 0⟩,
  ⟨49477, (peel128 5 7 5), 5, std, 11⟩,
  ⟨49639, (peel2 (peel8 5 (peel128 5 13 5))), 11, std, 7⟩,
  ⟨49789, (peel2 (peel128 5 17 5)), 0, (peel32 7 113), 0⟩,
  ⟨49831, (peel2 (peel32 271 13)), 101, std, 479⟩,
  ⟨49939, (peel2 (peel128 5 7 5)), 7, std, 11⟩,
  ⟨50077, (peel128 5 347 5), 5, std, 0⟩,
  ⟨50119, (peel32 7 5), 547, std, 0⟩,
  ⟨50311, (peel128 53 17 359), 0, (peel128 13 5 53), 7⟩,
  ⟨50581, (peel128 7 61 101), 173, std, 13⟩,
  ⟨50587, (peel8 5 (peel128 5 7 5)), 5, std, 59⟩,
  ⟨50599, (peel2 (peel128 5 197 5)), 83, std, 11⟩,
  ⟨50647, (peel8 5 (peel128 5 19 5)), 5, std, 7⟩,
  ⟨50671, (peel128 29 23 7), 41, std, 0⟩,
  ⟨50767, (peel128 5 229 5), 5, std, 41⟩,
  ⟨50821, (peel128 13 7 401), 7, std, 17⟩,
  ⟨50989, (peel2 (peel128 5 7 5)), 7, std, 0⟩,
  ⟨51001, (peel128 7 359 601), 47, std, 0⟩,
  ⟨51031, (peel128 43 7 13), 7, std, 67⟩,
  ⟨51061, (peel128 167 149 43), 31, std, 11⟩,
  ⟨51109, (peel128 89 5 13), 23, std, 7⟩,
  ⟨51151, (peel2 (peel128 13 487 31)), 17, std, 7⟩,
  ⟨51169, (peel128 7 5 19), 0, (peel128 13 1103 17), 0⟩,
  ⟨51199, (peel2 (peel128 5 7 5)), 7, std, 199⟩,
  ⟨51217, (peel8 5 (peel128 5 7 5)), 5, std, 0⟩,
  ⟨51241, (peel32 97 7), 7, std, 0⟩,
  ⟨51421, (peel8 7 (peel32 41 5)), 11, std, 181⟩,
  ⟨51439, (peel32 61 5), 79, std, 13⟩,
  ⟨51679, (peel128 13 5 7), 401, std, 137⟩,
  ⟨51787, (peel128 5 7 5), 5, std, 11⟩,
  ⟨51829, (peel128 379 5 17), 7, std, 13⟩,
  ⟨51907, (peel8 5 (peel8 5 (peel128 5 7 5))), 5, std, 7⟩,
  ⟨51991, (peel8 13 (peel2 (peel128 5 13 5))), 31, std, 7⟩,
  ⟨52027, (peel128 5 41 5), 5, std, 0⟩,
  ⟨52057, (peel128 5 19 5), 5, std, 0⟩,
  ⟨52081, (peel128 41 7 19), 7, std, 31⟩,
  ⟨52237, (peel128 5 13 5), 5, std, 61⟩,
  ⟨52387, (peel128 5 691 5), 5, std, 0⟩,
  ⟨52627, (peel128 5 7 5), 5, std, 0⟩,
  ⟨52639, (peel128 7 5 31), 41, std, 31⟩,
  ⟨52807, (peel8 5 (peel128 5 101 5)), 5, std, 139⟩,
  ⟨52837, (peel128 5 7 5), 5, std, 0⟩,
  ⟨52957, (peel128 5 547 5), 5, std, 7⟩,
  ⟨52999, (peel32 239 5), 0, (peel128 773 7 757), 7⟩,
  ⟨53017, (peel128 5 13 5), 5, std, 0⟩,
  ⟨53149, (peel2 (peel128 5 11 5)), 13, std, 0⟩,
  ⟨53161, (peel8 11 (peel32 7 5)), 103, std, 0⟩,
  ⟨53269, (peel128 7 5 733), 11, std, 17⟩
]

open TreeCert in
private def certsW2 : List WCert2 := [
  ⟨15377, (peel128 11 5 643), 19, std, 0⟩,
  ⟨15401, (peel128 5 43 5), 5, std, 7⟩,
  ⟨15413, (peel128 17 11 7), 0, (peel32 7 5), 61⟩,
  ⟨15461, (peel8 5 (peel128 5 11 5)), 5, std, 151⟩,
  ⟨15497, (peel2 (peel128 5 13 5)), 11, std, 373⟩,
  ⟨15581, (peel8 5 (peel128 5 7 5)), 5, std, 11⟩,
  ⟨15641, (peel128 5 23 5), 5, std, 0⟩,
  ⟨15671, (peel8 5 (peel8 5 (peel128 5 1459 5))), 5, std, 31⟩,
  ⟨15683, (peel32 7 19), 59, std, 0⟩,
  ⟨15767, (peel128 7 5 41), 29, std, 67⟩,
  ⟨15803, (peel2 (peel128 17 7 29)), 7, std, 0⟩,
  ⟨15923, (peel128 17 37 19), 107, std, 0⟩,
  ⟨16187, (peel128 7 5 59), 0, (peel2 (peel8 71 std)), 29⟩,
  ⟨16223, (peel128 233 7 857), 7, std, 13⟩,
  ⟨16253, (peel2 (peel8 443 (peel128 283 5 7))), 0, (peel32 7 5), 0⟩,
  ⟨16301, (peel128 5 29 5), 5, std, 13⟩,
  ⟨16427, (peel2 (peel128 5 11 5)), 433, std, 19⟩,
  ⟨16433, (peel128 11 7 47), 7, std, 73⟩,
  ⟨16631, (peel8 5 (peel128 5 7 5)), 5, std, 0⟩,
  ⟨16661, (peel128 5 13 5), 5, std, 7⟩,
  ⟨16691, (peel128 5 43 5), 5, std, 13⟩,
  ⟨16883, (peel128 131 23 7), 11, std, 19⟩,
  ⟨16931, (peel128 5 11 5), 5, std, 0⟩,
  ⟨17093, (peel8 11 (peel128 17 5 3011)), 491, std, 0⟩,
  ⟨17123, (peel32 13 17), 0, (peel32 37 5), 7⟩,
  ⟨17291, (peel128 5 71 5), 5, std, 7⟩,
  ⟨17351, (peel128 5 107 5), 5, std, 23⟩,
  ⟨17483, (peel2 (peel32 13 7)), 7, std, 0⟩,
  ⟨17627, (peel128 23 5 17), 139, std, 7⟩,
  ⟨17657, (peel128 7 5 13), 19, std, 0⟩,
  ⟨17837, (peel128 31 5 263), 43, std, 7⟩,
  ⟨17891, (peel128 5 181 5), 5, std, 11⟩,
  ⟨17987, (peel32 37 5), 7, std, 0⟩,
  ⟨18077, (peel128 7 5 23), 223, std, 0⟩,
  ⟨18191, (peel128 5 19 5), 5, std, 79⟩,
  ⟨18233, (peel2 (peel2 (peel8 23 std))), 0, (peel128 13 5 7), 653⟩,
  ⟨18311, (peel128 5 79 5), 5, std, 41⟩,
  ⟨18341, (peel8 5 (peel128 5 13 5)), 5, std, 7⟩,
  ⟨18371, (peel8 5 (peel8 5 (peel128 5 11 5))), 5, std, 0⟩,
  ⟨18413, (peel8 7 (peel128 37 5 877)), 23, std, 47⟩,
  ⟨18443, (peel2 (peel2 (peel128 11 137 101))), 13, std, 0⟩,
  ⟨18731, (peel8 5 (peel128 5 7 5)), 5, std, 23⟩,
  ⟨18803, (peel8 359 (peel128 1091 5 7)), 37, std, 7⟩,
  ⟨18947, (peel2 (peel128 5 23 5)), 0, (peel2 (peel128 13 443 179)), 11⟩,
  ⟨19001, (peel128 5 13 5), 5, std, 499⟩,
  ⟨19031, (peel128 5 37 5), 5, std, 13⟩,
  ⟨19037, (peel2 (peel128 5 7 5)), 7, std, 0⟩,
  ⟨19163, (peel32 83 7), 7, std, 17⟩,
  ⟨19373, (peel2 (peel128 17 7 109)), 7, std, 911⟩,
  ⟨19391, (peel128 5 13 5), 5, std, 7⟩,
  ⟨19403, (peel8 11 (peel128 13 5 883)), 0, (peel128 7 5 331), 277⟩,
  ⟨19433, (peel2 (peel128 13 439 19)), 0, (peel32 281 5), 7⟩,
  ⟨19541, (peel128 5 7 5), 5, std, 11⟩,
  ⟨19571, (peel128 5 11 5), 5, std, 17⟩,
  ⟨19577, (peel128 199 5 31), 59, std, 13⟩,
  ⟨19661, (peel8 5 (peel8 5 (peel8 5 std))), 5, std, 0⟩,
  ⟨19697, (peel128 13 5 7), 83, std, 23⟩,
  ⟨19853, (peel8 13 (peel2 (peel128 5 11 5))), 11, std, 7⟩,
  ⟨19961, (peel128 5 7 5), 5, std, 19⟩,
  ⟨19997, (peel128 11 5 13), 31, std, 0⟩,
  ⟨20063, (peel32 11 181), 0, (peel2 (peel128 5 7 5)), 7⟩,
  ⟨20123, (peel2 (peel2 (peel32 379 17))), 397, std, 13⟩,
  ⟨20201, (peel8 5 (peel128 5 7 5)), 5, std, 11⟩,
  ⟨20231, (peel128 5 11 5), 5, std, 7⟩,
  ⟨20261, (peel8 5 (peel128 5 1223 5)), 5, std, 0⟩,
  ⟨20327, (peel128 11 5 7), 0, (peel8 7 (peel128 11 5 23)), 0⟩,
  ⟨20333, (peel128 29 23 467), 113, std, 11⟩,
  ⟨20483, (peel2 (peel2 (peel8 293 std))), 23, std, 7⟩,
  ⟨20543, (peel2 (peel128 19 1009 7)), 0, (peel128 17 5 7), 379⟩,
  ⟨20627, (peel128 31 5 293), 13, std, 0⟩,
  ⟨20663, (peel128 23 41 7), 0, (peel128 7 5 17), 11⟩,
  ⟨20681, (peel128 5 79 5), 5, std, 43⟩,
  ⟨20807, (peel128 7 5 881), 17, std, 0⟩,
  ⟨21017, (peel128 7 5 1289), 13, std, 41⟩,
  ⟨21341, (peel128 5 13 5), 5, std, 101⟩,
  ⟨21383, (peel128 11 19 29), 359, std, 733⟩,
  ⟨21407, (peel2 (peel128 5 43 5)), 13, std, 7⟩,
  ⟨21503, (peel2 (peel32 149 13)), 11, std, 0⟩,
  ⟨21521, (peel128 5 29 5), 5, std, 11⟩,
  ⟨21617, (peel2 (peel128 5 41 5)), 157, std, 7⟩,
  ⟨21647, (peel32 7 5), 19, std, 337⟩,
  ⟨21713, (peel128 11 17 7), 73, std, 17⟩,
  ⟨21803, (peel8 13 (peel128 7 5 31)), 199, std, 151⟩,
  ⟨21851, (peel128 5 7 5), 5, std, 11⟩,
  ⟨21881, (peel128 5 11 5), 5, std, 0⟩,
  ⟨21911, (peel128 5 179 5), 5, std, 7⟩,
  ⟨22193, (peel128 7 617 19), 0, (peel128 677 5 17), 89⟩,
  ⟨22271, (peel128 5 7 5), 5, std, 0⟩,
  ⟨22277, (peel32 7 5), 23, std, 29⟩,
  ⟨22307, (peel128 11 5 19), 61, std, 13⟩,
  ⟨22343, (peel128 47 11 7), 13, std, 0⟩,
  ⟨22391, (peel128 5 29 5), 5, std, 109⟩,
  ⟨22481, (peel128 5 7 5), 5, std, 127⟩,
  ⟨22541, (peel128 5 11 5), 5, std, 7⟩,
  ⟨22637, (peel128 11 5 7), 0, (peel8 7 (peel32 11 5)), 0⟩,
  ⟨22697, (peel32 7 5), 0, (peel2 (peel8 149 std)), 13⟩,
  ⟨22727, (peel2 (peel128 5 17 5)), 29, std, 59⟩,
  ⟨22811, (peel8 5 (peel8 5 (peel128 5 41 5))), 5, std, 19⟩,
  ⟨22853, (peel2 (peel2 (peel8 109 std))), 53, std, 13⟩,
  ⟨22943, (peel128 29 7 491), 7, std, 71⟩,
  ⟨23021, (peel128 5 263 5), 5, std, 0⟩,
  ⟨23027, (peel128 41 5 71), 7, std, 883⟩,
  ⟨23057, (peel128 139 5 7), 0, (peel8 7 (peel32 29 5)), 0⟩,
  ⟨23063, (peel128 17 101 379), 0, (peel128 421 5 7), 0⟩,
  ⟨23087, (peel2 (peel128 5 23 5)), 11, std, 7⟩,
  ⟨23117, (peel128 7 5 13), 59, std, 0⟩,
  ⟨23297, (peel128 11 5 29), 0, (peel32 17 7), 7⟩,
  ⟨23321, (peel128 5 7 5), 5, std, 13⟩,
  ⟨23327, (peel128 7 5 317), 0, (peel8 823 (peel128 7 5 79)), 97⟩,
  ⟨23357, (peel128 59 5 1399), 13, std, 457⟩,
  ⟨23447, (peel2 (peel128 5 7 5)), 7, std, 17⟩,
  ⟨23633, (peel2 (peel128 109 73 29)), 0, (peel2 (peel128 5 7 5)), 7⟩,
  ⟨23663, (peel128 7 11 13), 17, std, 307⟩,
  ⟨23687, (peel2 (peel128 5 11 5)), 37, std, 191⟩,
  ⟨23801, (peel8 5 (peel128 5 13 5)), 5, std, 7⟩,
  ⟨23981, (peel128 5 113 5), 5, std, 0⟩,
  ⟨23993, (peel128 367 7 29), 7, std, 907⟩,
  ⟨24083, (peel8 7 (peel32 13 5)), 0, (peel128 13 5 41), 239⟩,
  ⟨24113, (peel8 23 (peel32 7 5)), 193, std, 23⟩,
  ⟨24197, (peel2 (peel128 5 431 5)), 0, (peel8 11 (peel2 std)), 53⟩,
  ⟨24251, (peel128 5 31 5), 5, std, 23⟩,
  ⟨24413, (peel128 19 7 31), 7, std, 13⟩,
  ⟨24443, (peel2 (peel128 263 19 23)), 47, std, 149⟩,
  ⟨24611, (peel128 5 23 5), 5, std, 67⟩,
  ⟨24623, (peel128 281 7 41), 7, std, 11⟩,
  ⟨24683, (peel8 11 (peel128 227 5 7)), 13, std, 7⟩,
  ⟨24917, (peel32 53 5), 7, std, 1093⟩,
  ⟨24977, (peel2 (peel8 5 (peel128 5 23 5))), 167, std, 7⟩,
  ⟨25073, (peel128 79 317 7), 13, std, 71⟩,
  ⟨25121, (peel128 5 457 5), 5, std, 1259⟩,
  ⟨25247, (peel2 (peel128 5 13 5)), 0, (peel2 (peel32 11 23)), 107⟩,
  ⟨25301, (peel128 5 23 5), 5, std, 79⟩,
  ⟨25367, (peel2 (peel8 5 (peel128 5 37 5))), 0, (peel128 7 19 13), 0⟩,
  ⟨25667, (peel128 19 5 23), 0, (peel8 53 (peel128 13 5 127)), 383⟩,
  ⟨25703, (peel128 13 281 7), 17, std, 0⟩,
  ⟨25733, (peel8 41 (peel2 (peel8 5 std))), 0, (peel128 31 5 443), 7⟩,
  ⟨25793, (peel2 (peel128 409 13 7)), 11, std, 17⟩,
  ⟨25847, (peel128 7 5 13), 0, (peel32 11 29), 113⟩,
  ⟨25913, (peel2 (peel128 11 31 109)), 0, (peel128 7 5 13), 59⟩,
  ⟨25931, (peel128 5 61 5), 5, std, 29⟩,
  ⟨26171, (peel128 5 11 5), 5, std, 397⟩,
  ⟨26177, (peel128 61 5 241), 7, std, 0⟩,
  ⟨26237, (peel128 19 5 13), 0, (peel128 199 7 23), 7⟩,
  ⟨26417, (peel2 (peel128 5 13 5)), 17, std, 0⟩,
  ⟨26423, (peel128 29 103 1709), 569, std, 53⟩,
  ⟨26561, (peel8 5 (peel128 5 29 5)), 5, std, 313⟩,
  ⟨26573, (peel32 47 199), 37, std, 7⟩,
  ⟨26591, (peel128 5 491 5), 5, std, 47⟩,
  ⟨26633, (peel128 17 11 23), 13, std, 0⟩,
  ⟨26687, (peel128 7 5 53), 67, std, 19⟩
]

private lemma allW_covered :
    (List.range 6335).all (fun i =>
      let w := 15295 + 6 * i
      hasDiv primes239 w || hasDiv primes331 (2 * w - 1) ||
      certsW.any (fun c => c.w == w)) = true := by
  decide +kernel

private lemma allCertsW_valid :
    certsW.all (fun c => validW c && ltFrac (evalW c) 100007550 100000000) = true := by
  decide +kernel

private lemma certsW_no31A_ok :
    certsW.all (fun c => decide (c.w < 19944) || survNo31A.contains c.w || ltFrac (evalW c) 100004088 100000000) = true := by
  decide +kernel

private lemma certsW_no31B_ok :
    certsW.all (fun c => survNo31B.contains c.w || ltFrac (evalW c) 100004460 100000000) = true := by
  decide +kernel

private lemma certsW_ne63A_ok :
    certsW.all (fun c => decide (c.w < 19944) || survNe63A.contains c.w || ltFrac (evalW c) 100003275 100000000) = true := by
  decide +kernel

private lemma certsW_ne63B_ok :
    certsW.all (fun c => survNe63B.contains c.w || ltFrac (evalW c) 100003647 100000000) = true := by
  decide +kernel

private lemma certsW_63A_ok :
    certsW.all (fun c => decide (c.w < 19944) || surv63A.contains c.w || ltFrac (evalW c) 100002506 100000000) = true := by
  decide +kernel

private lemma certsW_63B_ok :
    certsW.all (fun c => surv63Bm1.contains c.w || ltFrac (evalW c) 100002878 100000000) = true := by
  decide +kernel

private lemma allW2_covered :
    (List.range 1902).all (fun i =>
      let w := 15293 + 6 * i
      hasDiv primes239 w || hasDiv primes331 (4 * w - 1) ||
      certsW2.any (fun c => c.w == w)) = true := by
  decide +kernel

private lemma allCertsW2_valid :
    certsW2.all (fun c => validW2 c && ltFrac (evalW2 c) 100003100 100000000) = true := by
  decide +kernel

private lemma certsW2_63A_ok :
    certsW2.all (fun c => decide (c.w < 19944) || ltFrac (evalW2 c) 100002506 100000000) = true := by
  decide +kernel

private lemma certsW2_63B_ok :
    certsW2.all (fun c => (c.w == 16253) || (c.w == 18233) || ltFrac (evalW2 c) 100002878 100000000) = true := by
  decide +kernel

private lemma ferm_small_768_ok :
    (List.range 46).all (fun i =>
      let z := 15617 + 768 * i
      (z == 23297) || hasDiv primes239 z || hasDiv primes449 (4 * z - 1)) = true := by
  decide +kernel

private lemma exists_certW {w : ℕ} (hw_p : w.Prime) (hw_lo : 15292 ≤ w) (hw_hi : w < 53300)
    (hw_m3 : w % 3 = 1) (h2p : (2 * w - 1).Prime) :
    ∃ c ∈ certsW, c.w = w := by
  have hodd : w % 2 = 1 := by
    have := hw_p.odd_of_ne_two (by omega); obtain ⟨k, hk⟩ := this; omega
  have hi : (w - 15295) / 6 < 6335 := by omega
  have heq : 15295 + 6 * ((w - 15295) / 6) = w := by omega
  have hall := List.all_eq_true.mp allW_covered ((w - 15295) / 6) (List.mem_range.mpr hi)
  simp only [heq, Bool.or_eq_true] at hall
  rcases hall with (hd1 | hd2) | hc
  · exact (not_prime_of_hasDiv hd1 hw_p).elim
  · exact (not_prime_of_hasDiv hd2 h2p).elim
  · simp only [List.any_eq_true, beq_iff_eq] at hc
    exact hc

private lemma exists_certW2 {w : ℕ} (hw_p : w.Prime) (hw_lo : 15292 ≤ w) (hw_hi : w < 26700)
    (hw_m3 : w % 3 = 2) (h4p : (4 * w - 1).Prime) :
    ∃ c ∈ certsW2, c.w = w := by
  have hodd : w % 2 = 1 := by
    have := hw_p.odd_of_ne_two (by omega); obtain ⟨k, hk⟩ := this; omega
  have hi : (w - 15293) / 6 < 1902 := by omega
  have heq : 15293 + 6 * ((w - 15293) / 6) = w := by omega
  have hall := List.all_eq_true.mp allW2_covered ((w - 15293) / 6) (List.mem_range.mpr hi)
  simp only [heq, Bool.or_eq_true] at hall
  rcases hall with (hd1 | hd2) | hc
  · exact (not_prime_of_hasDiv hd1 hw_p).elim
  · exact (not_prime_of_hasDiv hd2 h4p).elim
  · simp only [List.any_eq_true, beq_iff_eq] at hc
    exact hc

private lemma not_prime_4z_of_ferm_lt_50000 {z : ℕ} (hz_p : z.Prime) (hz_lo : 15292 ≤ z)
    (hz_hi : z < 50000) (hz_m3 : z % 3 = 2) (hz_256 : z % 256 = 1) (hz_ne : z ≠ 23297) :
    ¬ (4 * z - 1).Prime := by
  intro h4p
  have hm768 : z % 768 = 257 := by omega
  have hi : (z - 15617) / 768 < 46 := by omega
  have heq : 15617 + 768 * ((z - 15617) / 768) = z := by omega
  have hall := List.all_eq_true.mp ferm_small_768_ok ((z - 15617) / 768) (List.mem_range.mpr hi)
  simp only [heq, Bool.or_eq_true, beq_iff_eq] at hall
  rcases hall with (h23 | hd1) | hd2
  · exact hz_ne h23
  · exact not_prime_of_hasDiv hd1 hz_p
  · exact not_prime_of_hasDiv hd2 h4p


private lemma ordCompl_two_eq {m k r : ℕ} (hr : r % 2 = 1) (h : m = 2 ^ k * r) :
    ordCompl[2] m = r := by
  have hnd : ¬ 2 ∣ r := by omega
  have hr0 : r ≠ 0 := by omega
  have hf : m.factorization 2 = k := by
    rw [h, Nat.factorization_mul (by positivity) hr0, Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  have h1 : 2 ^ k * ordCompl[2] m = 2 ^ k * r := by
    calc 2 ^ k * ordCompl[2] m
        = 2 ^ m.factorization 2 * ordCompl[2] m := by rw [hf]
      _ = m := Nat.ordProj_mul_ordCompl_eq_self m 2
      _ = 2 ^ k * r := h
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ k) h1

private lemma odd_dvd_ordCompl {m r : ℕ} (hr : r % 2 = 1) (hd : r ∣ m) : r ∣ ordCompl[2] m := by
  have hcop : Nat.Coprime r (2 ^ m.factorization 2) :=
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hr)).pow_right _
  have hmul := Nat.ordProj_mul_ordCompl_eq_self m 2
  change 2 ^ m.factorization 2 * ordCompl[2] m = m at hmul
  rw [← hmul] at hd
  exact hcop.dvd_of_dvd_mul_left hd

private lemma capFn_eq_std_of_ordCompl_ge15292 {s : ℕ} (h : 15292 ≤ ordCompl[2] (s + 1)) :
    capFn true s = ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
  refine capFn_eq_std true ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro he; subst he; have := ordCompl_two_eq (m := 7933 + 1) (k := 1) (r := 3967) (by decide) (by norm_num); omega
  · intro he; subst he; have := ordCompl_two_eq (m := 8191 + 1) (k := 13) (r := 1) (by decide) (by norm_num); omega
  · intro he; subst he; have := ordCompl_two_eq (m := 19423 + 1) (k := 5) (r := 607) (by decide) (by norm_num); omega
  · intro he; subst he; have := ordCompl_two_eq (m := 63487 + 1) (k := 11) (r := 31) (by decide) (by norm_num); omega
  · intro he; subst he; have := ordCompl_two_eq (m := 126943 + 1) (k := 5) (r := 3967) (by decide) (by norm_num); omega
  · intro he; subst he; have := ordCompl_two_eq (m := 131071 + 1) (k := 17) (r := 1) (by decide) (by norm_num); omega
  · intro he; subst he; have := ordCompl_two_eq (m := 524287 + 1) (k := 19) (r := 1) (by decide) (by norm_num); omega

private lemma prime_odd_mod2 {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) : p % 2 = 1 := by
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega); omega

/- ### 12. Generalized no-31 forest packing engine & custom `Fsingle` / `7933` / `8191` / `607` caps -/

private lemma child_cases_7933_no31 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 7933 ∣ c + 1) (hsqf : ¬ 7933 ^ 2 ∣ c + 1)
    (hodd223 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r) :
    c = 63463 ∨ 1015423 ≤ c := by
  have hcases := child_next_cases_no31 prime_7933 (by norm_num) (by norm_num) hc_p hc3 hc_mod3 hdvd hsqf hodd223
  rcases hcases with h2 | h8 | h32 | h128
  · exfalso
    have : ¬ (15865 : ℕ).Prime := not_prime_of_isCompWit (d := 5) (by decide)
    exact this (by rw [show 15865 = c by omega]; exact hc_p)
  · left; omega
  · exfalso
    have : ¬ (253855 : ℕ).Prime := not_prime_of_isCompWit (d := 5) (by decide)
    exact this (by rw [show 253855 = c by omega]; exact hc_p)
  · right; omega

private lemma start_607_ne19423_no31 {s : ℕ} (hs_p : s.Prime) (hs_lo : 2224 ≤ s) (hs_mod3 : s % 3 = 1)
    (hdvd : 607 ∣ s + 1) (hsqf : ¬ 607 ^ 2 ∣ s + 1)
    (hodd223 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → 223 ≤ r)
    (hne19 : s ≠ 19423) : 270721 ≤ s := by
  by_cases hoc : ordCompl[2] (s + 1) = 607
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hs_mod3 (by norm_num : 607 % 3 = 1) hoc
    rcases lt_or_ge t 4 with hlt | hge
    · interval_cases t
      · norm_num at ht; omega
      · exfalso
        have : ¬ (4855 : ℕ).Prime := not_prime_of_isCompWit (d := 5) (by decide)
        exact this (by rw [show 4855 = s by norm_num at ht; omega]; exact hs_p)
      · norm_num at ht; omega
      · exfalso
        have : ¬ (77695 : ℕ).Prime := not_prime_of_isCompWit (d := 5) (by decide)
        exact this (by rw [show 77695 = s by norm_num at ht; omega]; exact hs_p)
    · have hpow : 512 ≤ 2 ^ (2 * t + 1) := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 9 ≤ 2 * t + 1 by omega)
        norm_num at this; exact this
      have hmul := Nat.mul_le_mul_right 607 hpow
      omega
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_607 (by norm_num) hdvd hsqf hoc
    have hr223 := hodd223 r hrp hr2 hrdvd
    have h2sr := two_mul_three_primes_le hs_p (le_trans (by norm_num) hs_lo) prime_607 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hmul : 2 * 607 * 223 ≤ 2 * 607 * r := Nat.mul_le_mul_left (2 * 607) hr223
    omega

private lemma chain_cap_standard_no31 {P : Finset ℕ}
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 2224 ≤ p ∧ p % 3 = 1 ∧ p ≠ 3967)
    (hP_no31 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 223 ≤ r)
    (hP_sqf : ∀ q ∈ P, ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1)
    {L : List ℕ} (hL : L ≠ [])
    (hmemL : ∀ u ∈ L, u ∈ P)
    (hstepL : ∀ i (hi : i + 1 < L.length), L[i] ∣ L[i + 1] + 1 ∧ 2 * L[i] ≤ L[i + 1] + 1) :
    ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤ capFn true (L[0]'(List.length_pos_of_ne_nil hL)) := by
  have hodd31 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 31 ≤ r :=
    fun p hp r hrp hr2 hd => le_trans (by norm_num) (hP_no31 p hp r hrp hr2 hd)
  set x := L[0]'(List.length_pos_of_ne_nil hL)
  have hxP : x ∈ P := hmemL x (List.getElem_mem (List.length_pos_of_ne_nil hL))
  have hge3 : ∀ y ∈ L, 3 ≤ y := fun y hy => le_trans (by norm_num) (hP_prop y (hmemL y hy)).2.1
  have hdbl : ∀ i, (hi : i + 1 < L.length) → 2 * L[i] ≤ L[i + 1] + 1 := fun i hi => (hstepL i hi).2
  by_cases h0a : x = 7933
  · cases L with
    | nil => exact (hL rfl).elim
    | cons a rest =>
      have ha79 : a = 7933 := by simpa [x] using h0a
      cases rest with
      | nil =>
        simp only [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (Finset.notMem_empty _),
          Finset.prod_empty, mul_one, ha79]
        rw [h0a]; simp [capFn]; norm_num
      | cons y rest' =>
        have hyP : y ∈ P := hmemL y (by simp)
        have hyI := hP_prop y hyP
        have hcases := child_cases_7933 hyI.1 (le_trans (by norm_num) hyI.2.1) hyI.2.2.1
          (by simpa [ha79] using (hstepL 0 (by simp)).1) (hP_sqf 7933 (h0a ▸ hxP) y hyP) (hodd31 y hyP)
        set R := y :: rest'
        have hRne : R ≠ [] := List.cons_ne_nil _ _
        have ha_not_R : a ∉ R.toFinset := by
          intro haR
          obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp haR)
          have hj' : j + 1 < (a :: y :: rest').length := by dsimp only [R] at hj; simp only [List.length_cons] at hj ⊢; omega
          have hlt := chain_strictMono hge3 hdbl 0 (j + 1) (by simp) hj' (by omega)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
          exact ne_of_lt hlt hj_eq.symm
        rw [List.toFinset_cons, Finset.prod_insert ha_not_R, ha79]
        have hR_bound : ∏ p ∈ R.toFinset, ((p : ℚ) + 1) / p ≤
            (63464 / 63463 : ℚ) * (28304498 / 28304496 : ℚ) := by
          rcases hcases with hy63 | hy491
          · have href := chain_prod_le_refined (L := R) hRne (c_lb := 28304497) (by norm_num)
              (fun u hu => hge3 u (List.mem_cons_of_mem a hu))
              (fun i hi => by have := hdbl (i + 1) (by simp [R] at hi ⊢; omega); simpa [R] using this)
              (fun hlen => by
                have hlen2 : 2 < (a :: y :: rest').length := by simp [R] at hlen ⊢; omega
                have hzP := hmemL _ (List.getElem_mem hlen2)
                have hzI := hP_prop _ hzP
                exact child_lb_63463_no31 hzI.1 (le_trans (by norm_num) hzI.2.1) hzI.2.2.1
                  (by simpa [R, hy63] using (hstepL 1 hlen2).1) (hP_sqf 63463 (hy63 ▸ hyP) _ hzP) (hP_no31 _ hzP))
            refine href.trans_eq ?_; simp only [R, List.getElem_cons_zero, hy63]; norm_num
          · have hcp := chain_prod_le (L := R) hRne (fun u hu => hge3 u (List.mem_cons_of_mem a hu))
              (fun i hi => by have := hdbl (i + 1) (by simp [R] at hi ⊢; omega); simpa [R] using this)
            simp only [R, List.getElem_cons_zero] at hcp
            have hyq : (491845 : ℚ) ≤ (y : ℚ) := by exact_mod_cast hy491
            have h1' : ((y : ℚ) + 1) / ((y : ℚ) - 1) ≤ (491846 / 491844 : ℚ) := by
              rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith only [hyq]
            exact (hcp.trans h1').trans (by norm_num)
        have hcap79 : capFn true x = (7934 / 7933 : ℚ) * (63464 / 63463 : ℚ) * (28304498 / 28304496 : ℚ) := by
          rw [h0a]; simp [capFn]
        have hcast79 : (((7933 : ℕ) : ℚ) + 1) / ((7933 : ℕ) : ℚ) = (7934 / 7933 : ℚ) := by norm_num
        rw [hcap79, hcast79, mul_assoc]
        exact mul_le_mul_of_nonneg_left hR_bound (by norm_num)
  · by_cases h0b : x = 8191
    · cases L with
      | nil => exact (hL rfl).elim
      | cons a rest =>
        have ha81 : a = 8191 := by simpa [x] using h0b
        cases rest with
        | nil =>
          simp only [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (Finset.notMem_empty _),
            Finset.prod_empty, mul_one, ha81]
          rw [h0b]; simp [capFn]; norm_num
        | cons y rest' =>
          have hyP : y ∈ P := hmemL y (by simp)
          have hyI := hP_prop y hyP
          have hcases := child_cases_8191 hyI.1 (le_trans (by norm_num) hyI.2.1) hyI.2.2.1
            (by simpa [ha81] using (hstepL 0 (by simp)).1) (hP_sqf 8191 (h0b ▸ hxP) y hyP) (hodd31 y hyP)
          set R := y :: rest'
          have hRne : R ≠ [] := List.cons_ne_nil _ _
          have ha_not_R : a ∉ R.toFinset := by
            intro haR
            obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp haR)
            have hj' : j + 1 < (a :: y :: rest').length := by dsimp only [R] at hj; simp only [List.length_cons] at hj ⊢; omega
            have hlt := chain_strictMono hge3 hdbl 0 (j + 1) (by simp) hj' (by omega)
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
            exact ne_of_lt hlt hj_eq.symm
          rw [List.toFinset_cons, Finset.prod_insert ha_not_R, ha81]
          have hR_bound : ∏ p ∈ R.toFinset, ((p : ℚ) + 1) / p ≤
              (16382 / 16381 : ℚ) * (7305926 / 7305924 : ℚ) := by
            rcases hcases with hy16 | hy262
            · have href := chain_prod_le_refined (L := R) hRne (c_lb := 7305925) (by norm_num)
                (fun u hu => hge3 u (List.mem_cons_of_mem a hu))
                (fun i hi => by have := hdbl (i + 1) (by simp [R] at hi ⊢; omega); simpa [R] using this)
                (fun hlen => by
                  have hlen2 : 2 < (a :: y :: rest').length := by simp [R] at hlen ⊢; omega
                  have hzP := hmemL _ (List.getElem_mem hlen2)
                  have hzI := hP_prop _ hzP
                  exact child_lb_16381_no31 hzI.1 (le_trans (by norm_num) hzI.2.1) hzI.2.2.1
                    (by simpa [R, hy16] using (hstepL 1 hlen2).1) (hP_sqf 16381 (hy16 ▸ hyP) _ hzP) (hP_no31 _ hzP))
              refine href.trans_eq ?_; simp only [R, List.getElem_cons_zero, hy16]; norm_num
            · have hcp := chain_prod_le (L := R) hRne (fun u hu => hge3 u (List.mem_cons_of_mem a hu))
                (fun i hi => by have := hdbl (i + 1) (by simp [R] at hi ⊢; omega); simpa [R] using this)
              simp only [R, List.getElem_cons_zero] at hcp
              have hyq : (262111 : ℚ) ≤ (y : ℚ) := by exact_mod_cast hy262
              have h1' : ((y : ℚ) + 1) / ((y : ℚ) - 1) ≤ (262112 / 262110 : ℚ) := by
                rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith only [hyq]
              exact (hcp.trans h1').trans (by norm_num)
          have hcap81 : capFn true x = (8192 / 8191 : ℚ) * (16382 / 16381 : ℚ) * (7305926 / 7305924 : ℚ) := by
            rw [h0b]; simp [capFn]
          have hcast81 : (((8191 : ℕ) : ℚ) + 1) / ((8191 : ℕ) : ℚ) = (8192 / 8191 : ℚ) := by norm_num
          rw [hcap81, hcast81, mul_assoc]
          exact mul_le_mul_of_nonneg_left hR_bound (by norm_num)
    · by_cases h1 : x = 19423
      · cases L with
        | nil => exact (hL rfl).elim
        | cons a rest =>
          have ha19 : a = 19423 := by simpa [x] using h1
          cases rest with
          | nil =>
            simp only [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (Finset.notMem_empty _),
              Finset.prod_empty, mul_one, ha19]
            rw [h1]; simp [capFn]; norm_num
          | cons y rest' =>
            have hyP : y ∈ P := hmemL y (by simp)
            have hyI := hP_prop y hyP
            have hcases := child_cases_19423 hyI.1 (le_trans (by norm_num) hyI.2.1) hyI.2.2.1
              (by simpa [ha19] using (hstepL 0 (by simp)).1) (hP_sqf 19423 (h1 ▸ hxP) y hyP) (hodd31 y hyP)
            set R := y :: rest'
            have hRne : R ≠ [] := List.cons_ne_nil _ _
            have ha_not_R : a ∉ R.toFinset := by
              intro haR
              obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp haR)
              have hj' : j + 1 < (a :: y :: rest').length := by dsimp only [R] at hj; simp only [List.length_cons] at hj ⊢; omega
              have hlt := chain_strictMono hge3 hdbl 0 (j + 1) (by simp) hj' (by omega)
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
              exact ne_of_lt hlt hj_eq.symm
            rw [List.toFinset_cons, Finset.prod_insert ha_not_R, ha19]
            have hR_bound : ∏ p ∈ R.toFinset, ((p : ℚ) + 1) / p ≤
                (155384 / 155383 : ℚ) * (69300818 / 69300816 : ℚ) := by
              rcases hcases with hy155 | hy120
              · have href := chain_prod_le_refined (L := R) hRne (c_lb := 69300817) (by norm_num)
                  (fun u hu => hge3 u (List.mem_cons_of_mem a hu))
                  (fun i hi => by have := hdbl (i + 1) (by simp [R] at hi ⊢; omega); simpa [R] using this)
                  (fun hlen => by
                    have hlen2 : 2 < (a :: y :: rest').length := by simp [R] at hlen ⊢; omega
                    have hzP := hmemL _ (List.getElem_mem hlen2)
                    have hzI := hP_prop _ hzP
                    exact child_lb_155383_no31 hzI.1 (le_trans (by norm_num) hzI.2.1) hzI.2.2.1
                      (by simpa [R, hy155] using (hstepL 1 hlen2).1) (hP_sqf 155383 (hy155 ▸ hyP) _ hzP) (hP_no31 _ hzP))
                refine href.trans_eq ?_; simp only [R, List.getElem_cons_zero, hy155]; norm_num
              · have hcp := chain_prod_le (L := R) hRne (fun u hu => hge3 u (List.mem_cons_of_mem a hu))
                  (fun i hi => by have := hdbl (i + 1) (by simp [R] at hi ⊢; omega); simpa [R] using this)
                simp only [R, List.getElem_cons_zero] at hcp
                have hyq : (1204225 : ℚ) ≤ (y : ℚ) := by exact_mod_cast hy120
                have h1' : ((y : ℚ) + 1) / ((y : ℚ) - 1) ≤ (1204226 / 1204224 : ℚ) := by
                  rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith only [hyq]
                exact (hcp.trans h1').trans (by norm_num)
            have hcap19 : capFn true x = (19424 / 19423 : ℚ) * (155384 / 155383 : ℚ) * (69300818 / 69300816 : ℚ) := by
              rw [h1]; simp [capFn]
            have hcast19 : (((19423 : ℕ) : ℚ) + 1) / ((19423 : ℕ) : ℚ) = (19424 / 19423 : ℚ) := by norm_num
            rw [hcap19, hcast19, mul_assoc]
            exact mul_le_mul_of_nonneg_left hR_bound (by norm_num)
      · by_cases h2 : x = 63487
        · exfalso
          have h31 := hP_no31 x hxP 31 prime_31 (by norm_num) (by rw [h2]; decide)
          omega
        · by_cases h3 : x = 126943
          · have href := chain_prod_le_refined hL (c_lb := 16248703) (by norm_num) hge3 hdbl (fun hlen => by
              have hcP := hmemL _ (List.getElem_mem hlen)
              have hcI := hP_prop _ hcP
              exact child_lb_126943_no31 hcI.1 (le_trans (by norm_num) hcI.2.1) hcI.2.2.1
                (h3 ▸ (hstepL 0 hlen).1) (hP_sqf 126943 (h3 ▸ hxP) _ hcP) (hP_no31 _ hcP))
            refine href.trans_eq ?_; change (((x : ℚ) + 1) / (x : ℚ)) * ((16248703 + 1 : ℚ) / (16248703 - 1)) = capFn true x; rw [h3]; simp [capFn]; norm_num
          · by_cases h4 : x = 131071
            · have href := chain_prod_le_refined hL (c_lb := 4194271) (by norm_num) hge3 hdbl (fun hlen => by
                have hcP := hmemL _ (List.getElem_mem hlen)
                have hcI := hP_prop _ hcP
                exact child_lb_131071 hcI.1 (le_trans (by norm_num) hcI.2.1) hcI.2.2.1
                  (h4 ▸ (hstepL 0 hlen).1) (hP_sqf 131071 (h4 ▸ hxP) _ hcP) (hodd31 _ hcP))
              refine href.trans_eq ?_; change (((x : ℚ) + 1) / (x : ℚ)) * ((4194271 + 1 : ℚ) / (4194271 - 1)) = capFn true x; rw [h4]; simp [capFn]; norm_num
            · by_cases h5 : x = 524287
              · cases L with
                | nil => exact (hL rfl).elim
                | cons a rest =>
                  have ha524 : a = 524287 := by simpa [x] using h5
                  cases rest with
                  | nil =>
                    simp only [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (Finset.notMem_empty _),
                      Finset.prod_empty, mul_one, ha524]
                    rw [h5]; simp [capFn]; norm_num
                  | cons y rest' =>
                    have hyP : y ∈ P := hmemL y (by simp)
                    have hyI := hP_prop y hyP
                    have hcases := child_cases_524287 hyI.1 (le_trans (by norm_num) hyI.2.1) hyI.2.2.1
                      (by simpa [ha524] using (hstepL 0 (by simp)).1) (hP_sqf 524287 (h5 ▸ hxP) y hyP) (hodd31 y hyP)
                    set R := y :: rest'
                    have hRne : R ≠ [] := List.cons_ne_nil _ _
                    have ha_not_R : a ∉ R.toFinset := by
                      intro haR
                      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp haR)
                      have hj' : j + 1 < (a :: y :: rest').length := by dsimp only [R] at hj; simp only [List.length_cons] at hj ⊢; omega
                      have hlt := chain_strictMono hge3 hdbl 0 (j + 1) (by simp) hj' (by omega)
                      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
                      exact ne_of_lt hlt hj_eq.symm
                    rw [List.toFinset_cons, Finset.prod_insert ha_not_R, ha524]
                    have hR_bound : ∏ p ∈ R.toFinset, ((p : ℚ) + 1) / p ≤
                        (1048574 / 1048573 : ℚ) * (65011526 / 65011524 : ℚ) := by
                      rcases hcases with hy104 | hy167
                      · have href := chain_prod_le_refined (L := R) hRne (c_lb := 65011525) (by norm_num)
                          (fun u hu => hge3 u (List.mem_cons_of_mem a hu))
                          (fun i hi => by have := hdbl (i + 1) (by simp [R] at hi ⊢; omega); simpa [R] using this)
                          (fun hlen => by
                            have hlen2 : 2 < (a :: y :: rest').length := by simp [R] at hlen ⊢; omega
                            have hzP := hmemL _ (List.getElem_mem hlen2)
                            have hzI := hP_prop _ hzP
                            exact child_lb_1048573 hzI.1 (le_trans (by norm_num) hzI.2.1) hzI.2.2.1
                              (by simpa [R, hy104] using (hstepL 1 hlen2).1) (hP_sqf 1048573 (hy104 ▸ hyP) _ hzP) (hodd31 _ hzP))
                        refine href.trans_eq ?_; simp only [R, List.getElem_cons_zero, hy104]; norm_num
                      · have hcp := chain_prod_le (L := R) hRne (fun u hu => hge3 u (List.mem_cons_of_mem a hu))
                          (fun i hi => by have := hdbl (i + 1) (by simp [R] at hi ⊢; omega); simpa [R] using this)
                        simp only [R, List.getElem_cons_zero] at hcp
                        have hyq : (16777183 : ℚ) ≤ (y : ℚ) := by exact_mod_cast hy167
                        have h1' : ((y : ℚ) + 1) / ((y : ℚ) - 1) ≤ (16777184 / 16777182 : ℚ) := by
                          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith only [hyq]
                        exact (hcp.trans h1').trans (by norm_num)
                    have hcap524 : capFn true x =
                        (524288 / 524287 : ℚ) * (1048574 / 1048573 : ℚ) * (65011526 / 65011524 : ℚ) := by
                      rw [h5]; simp [capFn]
                    have hcast524 : (((524287 : ℕ) : ℚ) + 1) / ((524287 : ℕ) : ℚ) = (524288 / 524287 : ℚ) := by norm_num
                    rw [hcap524, hcast524, mul_assoc]
                    exact mul_le_mul_of_nonneg_left hR_bound (by norm_num)
              · rw [capFn_eq_std true h0a h0b h1 h2 h3 h4 h5]
                exact chain_prod_le hL hge3 hdbl

private lemma chain_cap_8191_no16 {P : Finset ℕ}
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 2224 ≤ p ∧ p % 3 = 1 ∧ p ≠ 3967)
    (hP_no31 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 223 ≤ r)
    (hP_sqf : ∀ q ∈ P, ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1)
    (hno16 : 16381 ∉ P)
    {L : List ℕ} (hL : L ≠ []) (hx : L[0]'(List.length_pos_of_ne_nil hL) = 8191)
    (hmemL : ∀ u ∈ L, u ∈ P)
    (hstepL : ∀ i (hi : i + 1 < L.length), L[i] ∣ L[i + 1] + 1 ∧ 2 * L[i] ≤ L[i + 1] + 1) :
    ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤ (8192 / 8191 : ℚ) * (262112 / 262110 : ℚ) := by
  have hge3 : ∀ y ∈ L, 3 ≤ y := fun y hy => le_trans (by norm_num) (hP_prop y (hmemL y hy)).2.1
  have hdbl : ∀ i, (hi : i + 1 < L.length) → 2 * L[i] ≤ L[i + 1] + 1 := fun i hi => (hstepL i hi).2
  have href := chain_prod_le_refined hL (c_lb := 262111) (by norm_num) hge3 hdbl (fun hlen => by
    have hcP := hmemL _ (List.getElem_mem hlen)
    have hcI := hP_prop _ hcP
    have hcases := child_cases_8191 hcI.1 (le_trans (by norm_num) hcI.2.1) hcI.2.2.1
      (hx ▸ (hstepL 0 hlen).1) (hP_sqf 8191 (hx ▸ hmemL _ (List.getElem_mem (List.length_pos_of_ne_nil hL))) _ hcP)
      (fun r hrp hr2 hd => le_trans (by norm_num) (hP_no31 _ hcP r hrp hr2 hd))
    rcases hcases with h16 | h262
    · exact (hno16 (h16 ▸ hcP)).elim
    · exact h262)
  refine href.trans_eq ?_; rw [hx]; norm_num

private lemma chain_cap_7933_no63 {P : Finset ℕ}
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 2224 ≤ p ∧ p % 3 = 1 ∧ p ≠ 3967)
    (hP_no31 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 223 ≤ r)
    (hP_sqf : ∀ q ∈ P, ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1)
    (hno63 : 63463 ∉ P)
    {L : List ℕ} (hL : L ≠ []) (hx : L[0]'(List.length_pos_of_ne_nil hL) = 7933)
    (hmemL : ∀ u ∈ L, u ∈ P)
    (hstepL : ∀ i (hi : i + 1 < L.length), L[i] ∣ L[i + 1] + 1 ∧ 2 * L[i] ≤ L[i + 1] + 1) :
    ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤ (7934 / 7933 : ℚ) * (1015424 / 1015422 : ℚ) := by
  have hge3 : ∀ y ∈ L, 3 ≤ y := fun y hy => le_trans (by norm_num) (hP_prop y (hmemL y hy)).2.1
  have hdbl : ∀ i, (hi : i + 1 < L.length) → 2 * L[i] ≤ L[i + 1] + 1 := fun i hi => (hstepL i hi).2
  have href := chain_prod_le_refined hL (c_lb := 1015423) (by norm_num) hge3 hdbl (fun hlen => by
    have hcP := hmemL _ (List.getElem_mem hlen)
    have hcI := hP_prop _ hcP
    have hcases := child_cases_7933_no31 hcI.1 (le_trans (by norm_num) hcI.2.1) hcI.2.2.1
      (hx ▸ (hstepL 0 hlen).1) (hP_sqf 7933 (hx ▸ hmemL _ (List.getElem_mem (List.length_pos_of_ne_nil hL))) _ hcP)
      (hP_no31 _ hcP)
    rcases hcases with h63 | h101
    · exact (hno63 (h63 ▸ hcP)).elim
    · exact h101)
  refine href.trans_eq ?_; rw [hx]; norm_num

private lemma packing_no31_custom {S P : Finset ℕ}
    (h3967 : 3967 ∈ S) (hcard4 : S.card ≤ 4)
    (hS_prime : ∀ w ∈ S, w.Prime ∧ 3967 ≤ w)
    (hother : ∀ w ∈ S.erase 3967, 15292 ≤ w)
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 2224 ≤ p ∧ p % 3 = 1 ∧ p ≠ 3967)
    (hP_no31 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 223 ≤ r)
    (hP_div : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      r ∈ P ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r ∈ S)
    (hP_uniq : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂)
    (hP_sqf : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1)
    {cap : ℕ → ℚ} {B607 Bm13 Bc1 Bbase Bsingle : ℚ}
    (hB607_nn : 0 ≤ B607) (hBm13_nn : 0 ≤ Bm13) (hBc1_nn : 0 ≤ Bc1)
    (hBbase_nn : 0 ≤ Bbase) (_hBsingle_nn : 0 ≤ Bsingle)
    (hcap_ge1 : ∀ s ∈ P, 1 ≤ cap s)
    (hcap_chain : ∀ L : List ℕ, (hL : L ≠ []) → (∀ u ∈ L, u ∈ P) →
      (∀ i (hi : i + 1 < L.length), L[i] ∣ L[i + 1] + 1 ∧ 2 * L[i] ≤ L[i + 1] + 1) →
      ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤ cap (L[0]'(List.length_pos_of_ne_nil hL)))
    (hcap_base : ∀ s ∈ P, s ≠ 8191 → s ≠ 7933 → (∀ w ∈ S.erase 3967, ordCompl[2] (s + 1) ≠ w) →
      cap s = capFn true s)
    (hB607_cond : ∀ s ∈ P, 607 ∣ s + 1 → cap s ≤ B607)
    (hB607_one : 1 ≤ B607)
    (hBm13_cond : 8191 ∈ P → cap 8191 ≤ Bm13)
    (hBm13_one : 1 ≤ Bm13)
    (hBc1_cond : 7933 ∈ P → cap 7933 ≤ Bc1)
    (hBc1_one : 1 ≤ Bc1)
    (hBbase_cond :
      B607 *
      (((1769282 / 1769280 : ℚ) * Bm13) *
       (((131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)) *
        (capFn true 524287 * (3221225472 / 3221225468 : ℚ)))) *
      (Bc1 *
       (capFn true 126943 * ((2031104 / 2031102 : ℚ) * (779943936 / 779943932 : ℚ)))) *
      (100000050 / 100000000 : ℚ) ≤ Bbase)
    (hBsingle_cond : ∀ Fsingle : Finset ℕ,
      (∀ s ∈ Fsingle, s ∈ P ∧ ∃ w ∈ S.erase 3967, ordCompl[2] (s + 1) = w) →
      ∏ s ∈ Fsingle, cap s ≤ Bsingle) :
    ∏ p ∈ P, ((p : ℚ) + 1) / p ≤ Bbase * Bsingle := by
  classical
  have hodd31 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 31 ≤ r :=
    fun p hp r hrp hr2 hd => le_trans (by norm_num) (hP_no31 p hp r hrp hr2 hd)
  set Starts := P.filter (fun s => ∀ r ∈ P, ¬ r ∣ s + 1)
  have hforest : ∏ p ∈ P, ((p : ℚ) + 1) / p ≤ ∏ s ∈ Starts, cap s :=
    forest_prod_le_refined
      (fun p hp => let h := hP_prop p hp; ⟨h.1, le_trans (by norm_num) h.2.1⟩)
      (fun q hq => hP_uniq q (Or.inl hq)) hcap_ge1 hcap_chain
  set F607 := Starts.filter (fun s => 607 ∣ s + 1)
  set R1 := Starts \ F607
  set F223 := R1.filter (fun s => 223 ∣ s + 1)
  set R2 := R1 \ F223
  set Fm13 := R2.filter (fun s => s = 8191)
  set R3 := R2 \ Fm13
  set Fm17 := R3.filter (fun s => s = 131071)
  set R4 := R3 \ Fm17
  set Fm19 := R4.filter (fun s => ordCompl[2] (s + 1) = 1)
  set R5 := R4 \ Fm19
  set Fc1 := R5.filter (fun s => s = 7933)
  set R6 := R5 \ Fc1
  set Fc5 := R6.filter (fun s => s = 126943)
  set R7 := R6 \ Fc5
  set Fc9 := R7.filter (fun s => ordCompl[2] (s + 1) = 3967)
  set R8 := R7 \ Fc9
  set Fsingle := R8.filter (fun s => ∃ w ∈ S.erase 3967, ordCompl[2] (s + 1) = w)
  set Fhigh := R8 \ Fsingle
  have hStP : Starts ⊆ P := Finset.filter_subset _ _
  have hR1St : R1 ⊆ Starts := Finset.sdiff_subset
  have hR2R1 : R2 ⊆ R1 := Finset.sdiff_subset
  have hR3R2 : R3 ⊆ R2 := Finset.sdiff_subset
  have hR4R3 : R4 ⊆ R3 := Finset.sdiff_subset
  have hR5R4 : R5 ⊆ R4 := Finset.sdiff_subset
  have hR6R5 : R6 ⊆ R5 := Finset.sdiff_subset
  have hR7R6 : R7 ⊆ R6 := Finset.sdiff_subset
  have hR8R7 : R8 ⊆ R7 := Finset.sdiff_subset
  have hsplit_aux : ∀ (A : Finset ℕ) (p : ℕ → Prop) [DecidablePred p],
      ∏ s ∈ A, cap s = (∏ s ∈ A.filter p, cap s) * (∏ s ∈ A \ A.filter p, cap s) := by
    intro A p _
    have hu : A.filter p ∪ (A \ A.filter p) = A := Finset.union_sdiff_of_subset (Finset.filter_subset p A)
    have hd : Disjoint (A.filter p) (A \ A.filter p) := Finset.disjoint_sdiff
    rw [← Finset.prod_union hd, hu]
  have hpart : ∏ s ∈ Starts, cap s =
      F607.prod cap *
      ((F223.prod cap * Fm13.prod cap) * (Fm17.prod cap * Fm19.prod cap)) *
      (Fc1.prod cap * (Fc5.prod cap * Fc9.prod cap)) *
      Fhigh.prod cap * Fsingle.prod cap := by
    have e1 := hsplit_aux Starts (fun s => 607 ∣ s + 1)
    have e2 := hsplit_aux R1 (fun s => 223 ∣ s + 1)
    have e3 := hsplit_aux R2 (fun s => s = 8191)
    have e4 := hsplit_aux R3 (fun s => s = 131071)
    have e5 := hsplit_aux R4 (fun s => ordCompl[2] (s + 1) = 1)
    have e6 := hsplit_aux R5 (fun s => s = 7933)
    have e7 := hsplit_aux R6 (fun s => s = 126943)
    have e8 := hsplit_aux R7 (fun s => ordCompl[2] (s + 1) = 3967)
    have e9 := hsplit_aux R8 (fun s => ∃ w ∈ S.erase 3967, ordCompl[2] (s + 1) = w)
    change Starts.prod cap = F607.prod cap * R1.prod cap at e1
    change R1.prod cap = F223.prod cap * R2.prod cap at e2
    change R2.prod cap = Fm13.prod cap * R3.prod cap at e3
    change R3.prod cap = Fm17.prod cap * R4.prod cap at e4
    change R4.prod cap = Fm19.prod cap * R5.prod cap at e5
    change R5.prod cap = Fc1.prod cap * R6.prod cap at e6
    change R6.prod cap = Fc5.prod cap * R7.prod cap at e7
    change R7.prod cap = Fc9.prod cap * R8.prod cap at e8
    change R8.prod cap = Fsingle.prod cap * Fhigh.prod cap at e9
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]; ring
  have hcap_nn : ∀ T : Finset ℕ, T ⊆ P → (0 : ℚ) ≤ T.prod cap :=
    fun T hTP => Finset.prod_nonneg (fun s hs => le_trans zero_le_one (hcap_ge1 s (hTP hs)))
  -- Helper: any s ∈ R2 has all odd prime factors of s + 1 in S
  have hR2_oddS : ∀ s ∈ R2, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → r ∈ S := by
    intro s hs r hrp hr2 hrdvd
    have hsR1 := hR2R1 hs
    have hsN223 : s ∉ F223 := (Finset.mem_sdiff.mp hs).2
    have hsN607 : s ∉ F607 := (Finset.mem_sdiff.mp hsR1).2
    have hsSt := hR1St hsR1
    have ⟨hsP, hsNoP⟩ := Finset.mem_filter.mp hsSt
    rcases hP_div s hsP r hrp hr2 hrdvd with hrP | rfl | rfl | rfl | hrS
    · exact (hsNoP r hrP hrdvd).elim
    · have := hP_no31 s hsP 31 prime_31 (by norm_num) hrdvd; omega
    · exact (hsN223 (Finset.mem_filter.mpr ⟨hsR1, hrdvd⟩)).elim
    · exact (hsN607 (Finset.mem_filter.mpr ⟨hsSt, hrdvd⟩)).elim
    · exact hrS
  -- Helper: no element of R1..R7 with small ordCompl has ordCompl in S.erase 3967
  have hnot_sin_of_le : ∀ s ∈ P, ordCompl[2] (s + 1) < 15292 →
      ∀ w ∈ S.erase 3967, ordCompl[2] (s + 1) ≠ w :=
    fun s _ hlt w hw heq => by have := hother w hw; omega
  -- 1. F607
  have hB_607 : F607.prod cap ≤ B607 := by
    rcases F607.eq_empty_or_nonempty with hE | ⟨s0, hs0⟩
    · rw [hE, Finset.prod_empty]; exact hB607_one
    · have hEq : F607 = {s0} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hs0, fun y hy => by
        exact hP_uniq 607 (Or.inr (Or.inr (Or.inr rfl))) y (hStP (Finset.mem_filter.mp hy).1)
          s0 (hStP (Finset.mem_filter.mp hs0).1) (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hs0).2⟩
      rw [hEq, Finset.prod_singleton]
      exact hB607_cond s0 (hStP (Finset.mem_filter.mp hs0).1) (Finset.mem_filter.mp hs0).2
  -- 2. F223
  have hB_223 : F223.prod cap ≤ (1769282 / 1769280 : ℚ) := by
    rcases F223.eq_empty_or_nonempty with hE | ⟨s0, hs0⟩
    · rw [hE, Finset.prod_empty]; norm_num
    · have hEq : F223 = {s0} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hs0, fun y hy => by
        exact hP_uniq 223 (Or.inr (Or.inr (Or.inl rfl))) y (hStP (hR1St (Finset.mem_filter.mp hy).1))
          s0 (hStP (hR1St (Finset.mem_filter.mp hs0).1)) (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hs0).2⟩
      rw [hEq, Finset.prod_singleton]
      have hs0R1 := (Finset.mem_filter.mp hs0).1
      have hs0P := hStP (hR1St hs0R1)
      have hs0I := hP_prop s0 hs0P
      have hd223 := (Finset.mem_filter.mp hs0).2
      have hne81 : s0 ≠ 8191 := fun h => by subst h; norm_num at hd223
      have hne79 : s0 ≠ 7933 := fun h => by subst h; norm_num at hd223
      have hnsin : ∀ w ∈ S.erase 3967, ordCompl[2] (s0 + 1) ≠ w := fun w hw heq => by
        have hw223 : 223 ∣ ordCompl[2] (s0 + 1) := odd_dvd_ordCompl (by decide) hd223
        rw [heq] at hw223
        have hwI := hS_prime w (Finset.mem_erase.mp hw).2
        have := (Nat.prime_dvd_prime_iff_eq prime_223 hwI.1).mp hw223
        omega
      rw [hcap_base s0 hs0P hne81 hne79 hnsin]
      have h223_or : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s0 + 1 → r = 223 ∨ 3967 ≤ r := by
        intro r hrp hr2 hrdvd
        rcases hP_div s0 hs0P r hrp hr2 hrdvd with hrP | rfl | rfl | rfl | hrS
        · exact ((Finset.mem_filter.mp (hR1St hs0R1)).2 r hrP hrdvd).elim
        · have := hP_no31 s0 hs0P 31 prime_31 (by norm_num) hrdvd; omega
        · exact Or.inl rfl
        · exact ((Finset.mem_sdiff.mp hs0R1).2 (Finset.mem_filter.mpr ⟨hR1St hs0R1, hrdvd⟩)).elim
        · exact Or.inr (hS_prime r hrS).2
      exact start_223_cap true hs0I.1 hs0I.2.1 hs0I.2.2.1 hd223
        (hP_sqf 223 (Or.inr (Or.inr (Or.inl rfl))) s0 hs0P) h223_or
  -- 3. Fm13 (8191)
  have hB_m13 : Fm13.prod cap ≤ Bm13 := by
    rcases Fm13.eq_empty_or_nonempty with hE | ⟨y, hy⟩
    · rw [hE, Finset.prod_empty]; exact hBm13_one
    · have hy81 : y = 8191 := (Finset.mem_filter.mp hy).2
      have hEq : Fm13 = {8191} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hy81 ▸ hy, fun s hs => (Finset.mem_filter.mp hs).2⟩
      rw [hEq, Finset.prod_singleton]
      exact hBm13_cond (hy81 ▸ hStP (hR1St (hR2R1 (Finset.mem_filter.mp hy).1)))
  -- 4. Fm17 (131071)
  have hB_m17 : Fm17.prod cap ≤ (131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ) := by
    rcases Fm17.eq_empty_or_nonempty with hE | ⟨y, hy⟩
    · rw [hE, Finset.prod_empty]; norm_num
    · have hy131 : y = 131071 := (Finset.mem_filter.mp hy).2
      have hEq : Fm17 = {131071} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hy131 ▸ hy, fun s hs => (Finset.mem_filter.mp hs).2⟩
      rw [hEq, Finset.prod_singleton]
      have hP131 : 131071 ∈ P := hy131 ▸ hStP (hR1St (hR2R1 (hR3R2 (Finset.mem_filter.mp hy).1)))
      have hoc131 : ordCompl[2] (131071 + 1) = 1 :=
        ordCompl_two_eq (k := 17) (by decide) (by norm_num)
      rw [hcap_base 131071 hP131 (by decide) (by decide) (hnot_sin_of_le 131071 hP131 (by omega))]
      simp [capFn]
  -- 5. Fm19 (Mersenne >= 524287)
  have hB_m19 : Fm19.prod cap ≤ capFn true 524287 * (3221225472 / 3221225468 : ℚ) := by
    set Fm19a := Fm19.filter (fun s => s = 524287)
    set Fm31 := Fm19 \ Fm19a
    have hsplit := hsplit_aux Fm19 (fun s => s = 524287)
    change Fm19.prod cap = Fm19a.prod cap * Fm31.prod cap at hsplit
    rw [hsplit]
    have hA : Fm19a.prod cap ≤ capFn true 524287 := by
      rcases Fm19a.eq_empty_or_nonempty with hE | ⟨y, hy⟩
      · rw [hE, Finset.prod_empty]; exact capFn_ge_one true (by norm_num)
      · have hy524 : y = 524287 := (Finset.mem_filter.mp hy).2
        have hEq : Fm19a = {524287} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hy524 ▸ hy, fun s hs => (Finset.mem_filter.mp hs).2⟩
        rw [hEq, Finset.prod_singleton]
        have hP524 : 524287 ∈ P := hy524 ▸ hStP (hR1St (hR2R1 (hR3R2 (hR4R3 (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1))))
        have hoc524 : ordCompl[2] (524287 + 1) = 1 :=
          ordCompl_two_eq (k := 19) (by decide) (by norm_num)
        rw [hcap_base 524287 hP524 (by decide) (by decide) (hnot_sin_of_le 524287 hP524 (by omega))]
    have hB : Fm31.prod cap ≤ (3221225472 / 3221225468 : ℚ) := by
      have hcongr : Fm31.prod cap = ∏ s ∈ Fm31, ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
        refine Finset.prod_congr rfl (fun s hs => ?_)
        have ⟨hsFm19, hsN524⟩ := Finset.mem_sdiff.mp hs
        have ⟨hsR4, hoc1⟩ := Finset.mem_filter.mp hsFm19
        have hsR3 := hR4R3 hsR4
        have hsR2 := hR3R2 hsR3
        have hsP := hStP (hR1St (hR2R1 hsR2))
        have hsI := hP_prop s hsP
        have hne81 : s ≠ 8191 := fun h => (Finset.mem_sdiff.mp hsR3).2 (Finset.mem_filter.mpr ⟨hsR2, h⟩)
        have hne131 : s ≠ 131071 := fun h => (Finset.mem_sdiff.mp hsR4).2 (Finset.mem_filter.mpr ⟨hsR3, h⟩)
        have hne524 : s ≠ 524287 := fun h => hsN524 (Finset.mem_filter.mpr ⟨hsFm19, h⟩)
        have hne79 : s ≠ 7933 := fun h => by
          rw [h, ordCompl_two_eq (m := 7933 + 1) (k := 1) (r := 3967) (by decide) (by norm_num)] at hoc1; omega
        rw [hcap_base s hsP hne81 hne79 (hnot_sin_of_le s hsP (by omega))]
        refine capFn_eq_std true hne79 hne81 ?_ ?_ ?_ hne131 hne524
        · intro h; rw [h, ordCompl_two_eq (m := 19423 + 1) (k := 5) (r := 607) (by decide) (by norm_num)] at hoc1; omega
        · intro h; rw [h, ordCompl_two_eq (m := 63487 + 1) (k := 11) (r := 31) (by decide) (by norm_num)] at hoc1; omega
        · intro h; rw [h, ordCompl_two_eq (m := 126943 + 1) (k := 5) (r := 3967) (by decide) (by norm_num)] at hoc1; omega
      rw [hcongr]
      have hfac := factor4_fiber_bound (F := Fm31) (z0 := 2 ^ 30) (by norm_num) (fun s hs => by
        have ⟨hsFm19, hsN524⟩ := Finset.mem_sdiff.mp hs
        have ⟨hsR4, hoc1⟩ := Finset.mem_filter.mp hsFm19
        have hsR3 := hR4R3 hsR4
        have hsR2 := hR3R2 hsR3
        have hsP := hStP (hR1St (hR2R1 hsR2))
        have hsI := hP_prop s hsP
        have hne81 : s ≠ 8191 := fun h => (Finset.mem_sdiff.mp hsR3).2 (Finset.mem_filter.mpr ⟨hsR2, h⟩)
        have hne131 : s ≠ 131071 := fun h => (Finset.mem_sdiff.mp hsR4).2 (Finset.mem_filter.mpr ⟨hsR3, h⟩)
        have hne524 : s ≠ 524287 := fun h => hsN524 (Finset.mem_filter.mpr ⟨hsFm19, h⟩)
        rcases mersenne_cases hsI.1 hsI.2.1 hsI.2.2.1 hne81 hoc1 with h131 | h524 | hex
        · exact (hne131 h131).elim
        · exact (hne524 h524).elim
        · exact hex)
      exact hfac.trans (by norm_num)
    exact mul_le_mul hA hB (hcap_nn Fm31 (Finset.sdiff_subset.trans (((Finset.filter_subset _ _).trans hR4R3).trans hR3R2 |>.trans hR2R1 |>.trans hR1St |>.trans hStP)))
      (le_trans zero_le_one (capFn_ge_one true (by norm_num)))
  -- 6. Fc1 (7933)
  have hB_c1 : Fc1.prod cap ≤ Bc1 := by
    rcases Fc1.eq_empty_or_nonempty with hE | ⟨y, hy⟩
    · rw [hE, Finset.prod_empty]; exact hBc1_one
    · have hy79 : y = 7933 := (Finset.mem_filter.mp hy).2
      have hEq : Fc1 = {7933} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hy79 ▸ hy, fun s hs => (Finset.mem_filter.mp hs).2⟩
      rw [hEq, Finset.prod_singleton]
      exact hBc1_cond (hy79 ▸ hStP (hR1St (hR2R1 (hR3R2 (hR4R3 (hR5R4 (Finset.mem_filter.mp hy).1))))))
  -- 7. Fc5 (126943)
  have hB_c5 : Fc5.prod cap ≤ capFn true 126943 := by
    rcases Fc5.eq_empty_or_nonempty with hE | ⟨y, hy⟩
    · rw [hE, Finset.prod_empty]; exact capFn_ge_one true (by norm_num)
    · have hy126 : y = 126943 := (Finset.mem_filter.mp hy).2
      have hEq : Fc5 = {126943} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hy126 ▸ hy, fun s hs => (Finset.mem_filter.mp hs).2⟩
      rw [hEq, Finset.prod_singleton]
      have hP126 : 126943 ∈ P := hy126 ▸ hStP (hR1St (hR2R1 (hR3R2 (hR4R3 (hR5R4 (hR6R5 (Finset.mem_filter.mp hy).1))))))
      have hoc126 : ordCompl[2] (126943 + 1) = 3967 :=
        ordCompl_two_eq (k := 5) (by decide) (by norm_num)
      rw [hcap_base 126943 hP126 (by decide) (by decide) (hnot_sin_of_le 126943 hP126 (by omega))]
  -- 8. Fc9 (other 2^k * 3967 - 1)
  have hB_c9 : Fc9.prod cap ≤ (2031104 / 2031102 : ℚ) * (779943936 / 779943932 : ℚ) := by
    have hcongr : Fc9.prod cap = ∏ s ∈ Fc9, ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
      refine Finset.prod_congr rfl (fun s hs => ?_)
      have ⟨hsR7, hoc39⟩ := Finset.mem_filter.mp hs
      have hsR6 := hR7R6 hsR7
      have hsR5 := hR6R5 hsR6
      have hsP := hStP (hR1St (hR2R1 (hR3R2 (hR4R3 (hR5R4 hsR5)))))
      have hne79 : s ≠ 7933 := fun h => (Finset.mem_sdiff.mp hsR6).2 (Finset.mem_filter.mpr ⟨hsR5, h⟩)
      have hne126 : s ≠ 126943 := fun h => (Finset.mem_sdiff.mp hsR7).2 (Finset.mem_filter.mpr ⟨hsR6, h⟩)
      have hne81 : s ≠ 8191 := fun h => by
        rw [h, ordCompl_two_eq (m := 8191 + 1) (k := 13) (r := 1) (by decide) (by norm_num)] at hoc39; omega
      rw [hcap_base s hsP hne81 hne79 (hnot_sin_of_le s hsP (by omega))]
      refine capFn_eq_std true hne79 hne81 ?_ ?_ hne126 ?_ ?_
      · intro h; rw [h, ordCompl_two_eq (m := 19423 + 1) (k := 5) (r := 607) (by decide) (by norm_num)] at hoc39; omega
      · intro h; rw [h, ordCompl_two_eq (m := 63487 + 1) (k := 11) (r := 31) (by decide) (by norm_num)] at hoc39; omega
      · intro h; rw [h, ordCompl_two_eq (m := 131071 + 1) (k := 17) (r := 1) (by decide) (by norm_num)] at hoc39; omega
      · intro h; rw [h, ordCompl_two_eq (m := 524287 + 1) (k := 19) (r := 1) (by decide) (by norm_num)] at hoc39; omega
    rw [hcongr]
    set Fc9a := Fc9.filter (fun s => s = 2031103)
    set Fc17 := Fc9 \ Fc9a
    have hsplit : ∏ s ∈ Fc9, ((s : ℚ) + 1) / ((s : ℚ) - 1) =
        (∏ s ∈ Fc9a, ((s : ℚ) + 1) / ((s : ℚ) - 1)) * (∏ s ∈ Fc17, ((s : ℚ) + 1) / ((s : ℚ) - 1)) := by
      rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    rw [hsplit]
    have hA : ∏ s ∈ Fc9a, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (2031104 / 2031102 : ℚ) := by
      rcases Fc9a.eq_empty_or_nonempty with hE | ⟨y, hy⟩
      · rw [hE, Finset.prod_empty]; norm_num
      · have hy203 : y = 2031103 := (Finset.mem_filter.mp hy).2
        have hEq : Fc9a = {2031103} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hy203 ▸ hy, fun s hs => (Finset.mem_filter.mp hs).2⟩
        rw [hEq, Finset.prod_singleton]; norm_num
    have hB : ∏ s ∈ Fc17, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (779943936 / 779943932 : ℚ) := by
      have hfac := factor4_fiber_bound (F := Fc17) (z0 := 65536 * 3967) (by norm_num) (fun s hs => by
        have ⟨hsFc9, hsN203⟩ := Finset.mem_sdiff.mp hs
        have ⟨hsR7, hoc39⟩ := Finset.mem_filter.mp hsFc9
        have hsR6 := hR7R6 hsR7
        have hsR5 := hR6R5 hsR6
        have hsP := hStP (hR1St (hR2R1 (hR3R2 (hR4R3 (hR5R4 hsR5)))))
        have hsI := hP_prop s hsP
        have hne79 : s ≠ 7933 := fun h => (Finset.mem_sdiff.mp hsR6).2 (Finset.mem_filter.mpr ⟨hsR5, h⟩)
        have hne126 : s ≠ 126943 := fun h => (Finset.mem_sdiff.mp hsR7).2 (Finset.mem_filter.mpr ⟨hsR6, h⟩)
        have hne203 : s ≠ 2031103 := fun h => hsN203 (Finset.mem_filter.mpr ⟨hsFc9, h⟩)
        rcases pure_3967_cases hsI.1 hsI.2.1 hsI.2.2.1 hne79 hoc39 with h126 | h203 | hex
        · exact (hne126 h126).elim
        · exact (hne203 h203).elim
        · exact hex)
      exact hfac.trans (by norm_num)
    exact mul_le_mul hA hB (Finset.prod_nonneg (fun s hs => by
      have hsP := hStP (hR1St (hR2R1 (hR3R2 (hR4R3 (hR5R4 (hR6R5 (hR7R6 (Finset.mem_filter.mp (Finset.mem_sdiff.mp hs).1).1)))))))
      have hsq : (2224 : ℚ) ≤ (s : ℚ) := by exact_mod_cast (hP_prop s hsP).2.1
      have : (0 : ℚ) < (s : ℚ) - 1 := by linarith only [hsq]
      positivity)) (by norm_num)
  -- 9. Fhigh
  have hB_high : Fhigh.prod cap ≤ (100000050 / 100000000 : ℚ) := by
    have hcongr : Fhigh.prod cap = ∏ s ∈ Fhigh, ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
      refine Finset.prod_congr rfl (fun s hs => ?_)
      have ⟨hsR8, hsNsin⟩ := Finset.mem_sdiff.mp hs
      have hsR7 := hR8R7 hsR8
      have hsR6 := hR7R6 hsR7
      have hsR5 := hR6R5 hsR6
      have hsR4 := hR5R4 hsR5
      have hsR3 := hR4R3 hsR4
      have hsR2 := hR3R2 hsR3
      have hsP := hStP (hR1St (hR2R1 hsR2))
      have hne81 : s ≠ 8191 := fun h => (Finset.mem_sdiff.mp hsR3).2 (Finset.mem_filter.mpr ⟨hsR2, h⟩)
      have hne131 : s ≠ 131071 := fun h => (Finset.mem_sdiff.mp hsR4).2 (Finset.mem_filter.mpr ⟨hsR3, h⟩)
      have hne79 : s ≠ 7933 := fun h => (Finset.mem_sdiff.mp hsR6).2 (Finset.mem_filter.mpr ⟨hsR5, h⟩)
      have hne126 : s ≠ 126943 := fun h => (Finset.mem_sdiff.mp hsR7).2 (Finset.mem_filter.mpr ⟨hsR6, h⟩)
      have hnsin : ∀ w ∈ S.erase 3967, ordCompl[2] (s + 1) ≠ w := fun w hw heq =>
        hsNsin (Finset.mem_filter.mpr ⟨hsR8, ⟨w, hw, heq⟩⟩)
      have hoddS := hR2_oddS s hsR2
      have hoc_ne1 : ordCompl[2] (s + 1) ≠ 1 := fun h => (Finset.mem_sdiff.mp hsR5).2 (Finset.mem_filter.mpr ⟨hsR4, h⟩)
      rw [hcap_base s hsP hne81 hne79 hnsin]
      refine capFn_eq_std true hne79 hne81 ?_ ?_ hne126 hne131 ?_
      · intro h; subst h; have := hoddS 607 prime_607 (by norm_num) (by decide)
        have h607 := hS_prime 607 this; omega
      · intro h; subst h; have := hoddS 31 prime_31 (by norm_num) (by decide)
        have h31 := hS_prime 31 this; omega
      · intro h; subst h
        have : ordCompl[2] (524287 + 1) = 1 :=
          ordCompl_two_eq (k := 19) (by decide) (by norm_num)
        exact hoc_ne1 this
    rw [hcongr]
    refine higher_S_bound_15292 h3967 hcard4 hS_prime hother (fun s hs => ?_)
    have ⟨hsR8, hsNsin⟩ := Finset.mem_sdiff.mp hs
    have hsR7 := hR8R7 hsR8
    have hsR6 := hR7R6 hsR7
    have hsR5 := hR6R5 hsR6
    have hsR4 := hR5R4 hsR5
    have hsR2 := hR3R2 (hR4R3 hsR4)
    have hsP := hStP (hR1St (hR2R1 hsR2))
    have hsI := hP_prop s hsP
    refine ⟨hsI.1, le_trans (by norm_num) hsI.2.1, hR2_oddS s hsR2,
      fun h => (Finset.mem_sdiff.mp hsR5).2 (Finset.mem_filter.mpr ⟨hsR4, h⟩), fun w hw heq => ?_⟩
    by_cases hw39 : w = 3967
    · exact (Finset.mem_sdiff.mp hsR8).2 (Finset.mem_filter.mpr ⟨hsR7, hw39 ▸ heq⟩)
    · exact hsNsin (Finset.mem_filter.mpr ⟨hsR8, ⟨w, Finset.mem_erase.mpr ⟨hw39, hw⟩, heq⟩⟩)
  -- 10. Fsingle
  have hB_single : Fsingle.prod cap ≤ Bsingle :=
    hBsingle_cond Fsingle (fun s hs => ⟨hStP (hR1St (hR2R1 (hR3R2 (hR4R3 (hR5R4 (hR6R5 (hR7R6 (hR8R7 (Finset.mem_filter.mp hs).1)))))))),
      (Finset.mem_filter.mp hs).2⟩)
  -- Combine all products
  have hnn_F607 := hcap_nn F607 ((Finset.filter_subset _ _).trans hStP)
  have hnn_F223 := hcap_nn F223 (((Finset.filter_subset _ _).trans hR1St).trans hStP)
  have hnn_Fm13 := hcap_nn Fm13 ((((Finset.filter_subset _ _).trans hR2R1).trans hR1St).trans hStP)
  have hnn_Fm17 := hcap_nn Fm17 (((((Finset.filter_subset _ _).trans hR3R2).trans hR2R1).trans hR1St).trans hStP)
  have hnn_Fm19 := hcap_nn Fm19 ((((((Finset.filter_subset _ _).trans hR4R3).trans hR3R2).trans hR2R1).trans hR1St).trans hStP)
  have hnn_Fc1 := hcap_nn Fc1 (((((((Finset.filter_subset _ _).trans hR5R4).trans hR4R3).trans hR3R2).trans hR2R1).trans hR1St).trans hStP)
  have hnn_Fc5 := hcap_nn Fc5 ((((((((Finset.filter_subset _ _).trans hR6R5).trans hR5R4).trans hR4R3).trans hR3R2).trans hR2R1).trans hR1St).trans hStP)
  have hnn_Fc9 := hcap_nn Fc9 (((((((((Finset.filter_subset _ _).trans hR7R6).trans hR6R5).trans hR5R4).trans hR4R3).trans hR3R2).trans hR2R1).trans hR1St).trans hStP)
  have hnn_Fsin := hcap_nn Fsingle ((((((((((Finset.filter_subset _ _).trans hR8R7).trans hR7R6).trans hR6R5).trans hR5R4).trans hR4R3).trans hR3R2).trans hR2R1).trans hR1St).trans hStP)
  have hnn_Fhi := hcap_nn Fhigh (((((((((Finset.sdiff_subset.trans hR8R7).trans hR7R6).trans hR6R5).trans hR5R4).trans hR4R3).trans hR3R2).trans hR2R1).trans hR1St).trans hStP)
  have hC2a := mul_le_mul hB_223 hB_m13 hnn_Fm13 (by norm_num)
  have hC2b := mul_le_mul hB_m17 hB_m19 hnn_Fm19 (by norm_num)
  have hC2 := mul_le_mul hC2a hC2b (mul_nonneg hnn_Fm17 hnn_Fm19) (mul_nonneg (by norm_num) hBm13_nn)
  have hC3b := mul_le_mul hB_c5 hB_c9 hnn_Fc9 (le_trans zero_le_one (capFn_ge_one true (by norm_num)))
  have hC3 := mul_le_mul hB_c1 hC3b (mul_nonneg hnn_Fc5 hnn_Fc9) hBc1_nn
  have hC12 := mul_le_mul hB_607 hC2 (mul_nonneg (mul_nonneg hnn_F223 hnn_Fm13) (mul_nonneg hnn_Fm17 hnn_Fm19)) hB607_nn
  have hC123 := mul_le_mul hC12 hC3 (mul_nonneg hnn_Fc1 (mul_nonneg hnn_Fc5 hnn_Fc9))
    (mul_nonneg hB607_nn (mul_nonneg (mul_nonneg (by norm_num) hBm13_nn)
      (mul_nonneg (by norm_num) (mul_nonneg (le_trans zero_le_one (capFn_ge_one true (by norm_num))) (by norm_num)))))
  have hC123h := (mul_le_mul hC123 hB_high hnn_Fhi
    (mul_nonneg (mul_nonneg hB607_nn (mul_nonneg (mul_nonneg (by norm_num) hBm13_nn)
      (mul_nonneg (by norm_num) (mul_nonneg (le_trans zero_le_one (capFn_ge_one true (by norm_num))) (by norm_num)))))
      (mul_nonneg hBc1_nn (mul_nonneg (le_trans zero_le_one (capFn_ge_one true (by norm_num))) (by norm_num))))).trans hBbase_cond
  refine hforest.trans ?_
  rw [hpart]
  exact mul_le_mul hC123h hB_single hnn_Fsin hBbase_nn

/- ### 13. Precomputed base arithmetic chunks (fast `norm_num`) -/

private lemma h1_c1 : capFn true 19423 ≤ (1000057951 / 1000000000 : ℚ) := by simp [capFn]; norm_num
private lemma h1_c2a : (1769282 / 1769280 : ℚ) * capFn true 8191 ≤ (1000184544 / 1000000000 : ℚ) := by simp [capFn]; norm_num
private lemma h1_c2b : ((131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)) *
    (capFn true 524287 * (3221225472 / 3221225468 : ℚ)) ≤ (1000011000 / 1000000000 : ℚ) := by simp [capFn]; norm_num
private lemma h1_c3b : capFn true 126943 * ((2031104 / 2031102 : ℚ) * (779943936 / 779943932 : ℚ)) ≤
    (1000008991 / 1000000000 : ℚ) := by simp [capFn]; norm_num
private lemma h1_c3 : capFn true 7933 * (1000008991 / 1000000000 : ℚ) ≤ (1000150878 / 1000000000 : ℚ) := by
  simp [capFn]; norm_num
private lemma h1_base_full :
    capFn true 19423 *
    (((1769282 / 1769280 : ℚ) * capFn true 8191) *
     (((131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)) *
      (capFn true 524287 * (3221225472 / 3221225468 : ℚ)))) *
    (capFn true 7933 *
     (capFn true 126943 * ((2031104 / 2031102 : ℚ) * (779943936 / 779943932 : ℚ)))) *
    (100000050 / 100000000 : ℚ) ≤ (1000404926 / 1000000000 : ℚ) := by
  have h2 := mul_le_mul h1_c2a h1_c2b (by simp [capFn]; positivity) (by norm_num)
  have h3 := (mul_le_mul_of_nonneg_left h1_c3b (by simp [capFn]; positivity)).trans h1_c3
  have h12 := mul_le_mul h1_c1 h2 (by simp [capFn]; positivity) (by norm_num)
  have h123 := mul_le_mul h12 h3 (by simp [capFn]; positivity) (by norm_num)
  exact (mul_le_mul_of_nonneg_right h123 (by norm_num)).trans (by norm_num)

private lemma h1_base_no7933 :
    capFn true 19423 *
    (((1769282 / 1769280 : ℚ) * capFn true 8191) *
     (((131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)) *
      (capFn true 524287 * (3221225472 / 3221225468 : ℚ)))) *
    ((1 : ℚ) *
     (capFn true 126943 * ((2031104 / 2031102 : ℚ) * (779943936 / 779943932 : ℚ)))) *
    (100000050 / 100000000 : ℚ) ≤ (1000263100 / 1000000000 : ℚ) := by
  have h2 := mul_le_mul h1_c2a h1_c2b (by simp [capFn]; positivity) (by norm_num)
  have h12 := mul_le_mul h1_c1 h2 (by simp [capFn]; positivity) (by norm_num)
  have h3 : (1 : ℚ) * (capFn true 126943 * ((2031104 / 2031102 : ℚ) * (779943936 / 779943932 : ℚ))) ≤
      (1000008991 / 1000000000 : ℚ) := by rw [one_mul]; exact h1_c3b
  have h123 := mul_le_mul h12 h3 (by simp [capFn]; positivity) (by norm_num)
  exact (mul_le_mul_of_nonneg_right h123 (by norm_num)).trans (by norm_num)

private lemma h1_base_no8191 :
    capFn true 19423 *
    (((1769282 / 1769280 : ℚ) * (1 : ℚ)) *
     (((131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)) *
      (capFn true 524287 * (3221225472 / 3221225468 : ℚ)))) *
    (capFn true 7933 *
     (capFn true 126943 * ((2031104 / 2031102 : ℚ) * (779943936 / 779943932 : ℚ)))) *
    (100000050 / 100000000 : ℚ) ≤ (1000221600 / 1000000000 : ℚ) := by
  have h2 := mul_le_mul_of_nonneg_left h1_c2b (by norm_num : (0 : ℚ) ≤ (1769282 / 1769280 : ℚ) * 1)
  have h3 := (mul_le_mul_of_nonneg_left h1_c3b (by simp [capFn]; positivity)).trans h1_c3
  have h12 := mul_le_mul h1_c1 h2 (by simp [capFn]; positivity) (by norm_num)
  have h123 := mul_le_mul h12 h3 (by simp [capFn]; positivity) (by norm_num)
  exact (mul_le_mul_of_nonneg_right h123 (by norm_num)).trans (by norm_num)

private lemma h1_base_no16381 :
    capFn true 19423 *
    (((1769282 / 1769280 : ℚ) * ((8192 / 8191 : ℚ) * (262112 / 262110 : ℚ))) *
     (((131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)) *
      (capFn true 524287 * (3221225472 / 3221225468 : ℚ)))) *
    (capFn true 7933 *
     (capFn true 126943 * ((2031104 / 2031102 : ℚ) * (779943936 / 779943932 : ℚ)))) *
    (100000050 / 100000000 : ℚ) ≤ (1000351300 / 1000000000 : ℚ) := by
  have h2a : (1769282 / 1769280 : ℚ) * ((8192 / 8191 : ℚ) * (262112 / 262110 : ℚ)) ≤ (1000130850 / 1000000000 : ℚ) := by norm_num
  have h2 := mul_le_mul h2a h1_c2b (by simp [capFn]; positivity) (by norm_num)
  have h3 := (mul_le_mul_of_nonneg_left h1_c3b (by simp [capFn]; positivity)).trans h1_c3
  have h12 := mul_le_mul h1_c1 h2 (by simp [capFn]; positivity) (by norm_num)
  have h123 := mul_le_mul h12 h3 (by simp [capFn]; positivity) (by norm_num)
  exact (mul_le_mul_of_nonneg_right h123 (by norm_num)).trans (by norm_num)

private lemma h1_base_no19423 :
    (270722 / 270720 : ℚ) *
    (((1769282 / 1769280 : ℚ) * capFn true 8191) *
     (((131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)) *
      (capFn true 524287 * (3221225472 / 3221225468 : ℚ)))) *
    (capFn true 7933 *
     (capFn true 126943 * ((2031104 / 2031102 : ℚ) * (779943936 / 779943932 : ℚ)))) *
    (100000050 / 100000000 : ℚ) ≤ (1000354500 / 1000000000 : ℚ) := by
  have h2 := mul_le_mul h1_c2a h1_c2b (by simp [capFn]; positivity) (by norm_num)
  have h3 := (mul_le_mul_of_nonneg_left h1_c3b (by simp [capFn]; positivity)).trans h1_c3
  have h12 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℚ) ≤ 270722 / 270720)
  have h123 := mul_le_mul h12 h3 (by simp [capFn]; positivity) (by norm_num)
  exact (mul_le_mul_of_nonneg_right h123 (by norm_num)).trans (by norm_num)

private lemma h1_base_no63463 :
    capFn true 19423 *
    (((1769282 / 1769280 : ℚ) * capFn true 8191) *
     (((131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)) *
      (capFn true 524287 * (3221225472 / 3221225468 : ℚ)))) *
    (((7934 / 7933 : ℚ) * (1015424 / 1015422 : ℚ)) *
     (capFn true 126943 * ((2031104 / 2031102 : ℚ) * (779943936 / 779943932 : ℚ)))) *
    (100000050 / 100000000 : ℚ) ≤ (1000391100 / 1000000000 : ℚ) := by
  have h2 := mul_le_mul h1_c2a h1_c2b (by simp [capFn]; positivity) (by norm_num)
  have h3a : ((7934 / 7933 : ℚ) * (1015424 / 1015422 : ℚ)) * (1000008991 / 1000000000 : ℚ) ≤
      (1000137020 / 1000000000 : ℚ) := by norm_num
  have h3 := (mul_le_mul_of_nonneg_left h1_c3b (by positivity)).trans h3a
  have h12 := mul_le_mul h1_c1 h2 (by simp [capFn]; positivity) (by norm_num)
  have h123 := mul_le_mul h12 h3 (by simp [capFn]; positivity) (by norm_num)
  exact (mul_le_mul_of_nonneg_right h123 (by norm_num)).trans (by norm_num)

/- ### 14. Custom `Fsingle` fiber bounds for `WCert` and `65537` -/

private lemma single_S_fiber_missing_2w {P Fw : Finset ℕ} {w : ℕ}
    (_hw_p : w.Prime) (hw3 : 3967 ≤ w) (hw_m3 : w % 3 = 1) (hcomp : ¬ (2 * w - 1).Prime)
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 2224 ≤ p ∧ p % 3 = 1 ∧ p ≠ 3967)
    (hFw : ∀ s ∈ Fw, s ∈ P ∧ ordCompl[2] (s + 1) = w) :
    ∏ s ∈ Fw, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (3 * (w : ℚ)) / (3 * (w : ℚ) - 1) := by
  have hfac := factor4_fiber_bound (F := Fw) (z0 := 4 * w) (by omega) (fun s hs => by
    have ⟨hsP, hoc⟩ := hFw s hs
    have hsI := hP_prop s hsP
    obtain ⟨t, ht⟩ := odd_pow_mul_ge hsI.2.2.1 hw_m3 hoc
    have ht1 : 1 ≤ t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      rw [ht0] at ht; norm_num at ht
      exact hcomp (show (2 * w - 1).Prime by rw [show 2 * w - 1 = s by omega]; exact hsI.1)
    refine ⟨t - 1, ?_⟩
    rw [ht]
    have hexp : 2 * t + 1 = 2 * (t - 1) + 3 := by omega
    rw [hexp, pow_add, pow_mul]; norm_num; ring)
  refine hfac.trans_eq ?_
  have hwq : (3967 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw3
  push_cast
  rw [div_eq_div_iff (by linarith) (by linarith)]; ring

private lemma wcert_fiber_bound {P Fw : Finset ℕ} (wc : WCert)
    (hvalid : validW wc = true) (hw3 : 15292 ≤ wc.w) (hw_m3 : wc.w % 3 = 1)
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 2224 ≤ p ∧ p % 3 = 1 ∧ p ≠ 3967)
    (hFw : ∀ s ∈ Fw, s ∈ P ∧ ordCompl[2] (s + 1) = wc.w)
    (cap : ℕ → ℚ)
    (hcap2 : ∀ s ∈ Fw, s = 2 * wc.w - 1 →
      cap s ≤ ((evalTree (2 * wc.w - 1) wc.c2).1 : ℚ) / ((evalTree (2 * wc.w - 1) wc.c2).2 : ℚ))
    (hcap8 : wc.d8 = 0 → ∀ s ∈ Fw, s = 8 * wc.w - 1 →
      cap s ≤ ((evalTree (8 * wc.w - 1) wc.c8).1 : ℚ) / ((evalTree (8 * wc.w - 1) wc.c8).2 : ℚ))
    (hcap_std : ∀ s ∈ Fw, s ≠ 2 * wc.w - 1 → s ≠ 8 * wc.w - 1 → cap s = ((s : ℚ) + 1) / ((s : ℚ) - 1))
    (hcap_nn : ∀ s ∈ Fw, 0 ≤ cap s) :
    ∏ s ∈ Fw, cap s ≤ ((evalW wc).1 : ℚ) / ((evalW wc).2 : ℚ) := by
  classical
  simp only [validW, Bool.and_eq_true] at hvalid
  obtain ⟨⟨hvc2, hvd8⟩, hvd32⟩ := hvalid
  set w := wc.w
  set F2 := Fw.filter (fun s => s = 2 * w - 1)
  set R1 := Fw \ F2
  set F8 := R1.filter (fun s => s = 8 * w - 1)
  set R2 := R1 \ F8
  set F32 := R2.filter (fun s => s = 32 * w - 1)
  set Ftail := R2 \ F32
  have hsplit : ∀ (A : Finset ℕ) (p : ℕ → Prop) [DecidablePred p],
      A.prod cap = (A.filter p).prod cap * (A \ A.filter p).prod cap := fun A p _ => by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset p A)]
  have hpart : Fw.prod cap = F2.prod cap * F8.prod cap * F32.prod cap * Ftail.prod cap := by
    have e1 := hsplit Fw (fun s => s = 2 * w - 1)
    have e2 := hsplit R1 (fun s => s = 8 * w - 1)
    have e3 := hsplit R2 (fun s => s = 32 * w - 1)
    change Fw.prod cap = F2.prod cap * R1.prod cap at e1
    change R1.prod cap = F8.prod cap * R2.prod cap at e2
    change R2.prod cap = F32.prod cap * Ftail.prod cap at e3
    rw [e1, e2, e3]; ring
  -- Bound each of F2, F8, F32, Ftail
  have hB2 : F2.prod cap ≤ ((evalTree (2 * w - 1) wc.c2).1 : ℚ) / ((evalTree (2 * w - 1) wc.c2).2 : ℚ) := by
    rcases F2.eq_empty_or_nonempty with hE | ⟨y, hy⟩
    · rw [hE, Finset.prod_empty]; exact evalTree_ge_one wc.c2 (by omega)
    · have hy2 : y = 2 * w - 1 := (Finset.mem_filter.mp hy).2
      have hEq : F2 = {2 * w - 1} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hy2 ▸ hy, fun s hs => (Finset.mem_filter.mp hs).2⟩
      rw [hEq, Finset.prod_singleton]
      exact hcap2 (2 * w - 1) (hy2 ▸ (Finset.mem_filter.mp hy).1) rfl
  have hB8 : F8.prod cap ≤
      (((if wc.d8 == 0 then evalTree (8 * w - 1) wc.c8 else (1, 1)).1 : ℚ) /
       ((if wc.d8 == 0 then evalTree (8 * w - 1) wc.c8 else (1, 1)).2 : ℚ)) := by
    by_cases hd8 : wc.d8 = 0
    · simp only [hd8, beq_self_eq_true, ↓reduceIte]
      rcases F8.eq_empty_or_nonempty with hE | ⟨y, hy⟩
      · rw [hE, Finset.prod_empty]; exact evalTree_ge_one wc.c8 (by omega)
      · have hy8 : y = 8 * w - 1 := (Finset.mem_filter.mp hy).2
        have hEq : F8 = {8 * w - 1} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hy8 ▸ hy, fun s hs => (Finset.mem_filter.mp hs).2⟩
        rw [hEq, Finset.prod_singleton]
        exact hcap8 hd8 (8 * w - 1) (Finset.sdiff_subset (hy8 ▸ (Finset.mem_filter.mp hy).1)) rfl
    · have hd8b : (wc.d8 == 0) = false := beq_false_of_ne hd8
      simp only [hd8b, Bool.false_eq_true, ↓reduceIte] at hvd8 ⊢
      have hE : F8 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun y hy => by
        have hy8 : y = 8 * w - 1 := (Finset.mem_filter.mp hy).2
        have hyP := (hFw y (Finset.sdiff_subset (Finset.mem_filter.mp hy).1)).1
        exact not_prime_of_isCompWit hvd8 (hy8 ▸ (hP_prop y hyP).1))
      rw [hE, Finset.prod_empty]; norm_num
  have hB32 : F32.prod cap ≤
      (((if wc.d32 == 0 then (32 * w, 32 * w - 2) else (1, 1)).1 : ℚ) /
       ((if wc.d32 == 0 then (32 * w, 32 * w - 2) else (1, 1)).2 : ℚ)) := by
    by_cases hd32 : wc.d32 = 0
    · simp only [hd32, beq_self_eq_true, ↓reduceIte]
      rcases F32.eq_empty_or_nonempty with hE | ⟨y, hy⟩
      · rw [hE, Finset.prod_empty]
        have hsub : ((32 * w - 2 : ℕ) : ℚ) = 32 * (w : ℚ) - 2 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hwq : (15292 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw3
        push_cast; rw [hsub, one_le_div (by linarith)]; linarith
      · have hy32 : y = 32 * w - 1 := (Finset.mem_filter.mp hy).2
        have hEq : F32 = {32 * w - 1} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hy32 ▸ hy, fun s hs => (Finset.mem_filter.mp hs).2⟩
        rw [hEq, Finset.prod_singleton]
        have hyFw : 32 * w - 1 ∈ Fw := Finset.sdiff_subset (Finset.sdiff_subset (hy32 ▸ (Finset.mem_filter.mp hy).1))
        rw [hcap_std (32 * w - 1) hyFw (by omega) (by omega)]
        have h1 : ((32 * w - 1 : ℕ) : ℚ) = 32 * (w : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
        have h2 : ((32 * w - 2 : ℕ) : ℚ) = 32 * (w : ℚ) - 2 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
        push_cast; rw [h1, h2]; ring_nf; exact le_rfl
    · have hd32b : (wc.d32 == 0) = false := beq_false_of_ne hd32
      simp only [hd32b, Bool.false_eq_true, ↓reduceIte] at hvd32 ⊢
      have hE : F32 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun y hy => by
        have hy32 : y = 32 * w - 1 := (Finset.mem_filter.mp hy).2
        have hyP := (hFw y (Finset.sdiff_subset (Finset.sdiff_subset (Finset.mem_filter.mp hy).1))).1
        exact not_prime_of_isCompWit hvd32 (hy32 ▸ (hP_prop y hyP).1))
      rw [hE, Finset.prod_empty]; norm_num
  have hBtail : Ftail.prod cap ≤ ((192 * w : ℕ) : ℚ) / ((192 * w - 4 : ℕ) : ℚ) := by
    have hcongr : Ftail.prod cap = ∏ s ∈ Ftail, ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
      refine Finset.prod_congr rfl (fun s hs => ?_)
      have hsR2 := (Finset.mem_sdiff.mp hs).1
      have hsR1 := (Finset.mem_sdiff.mp hsR2).1
      have hsFw := (Finset.mem_sdiff.mp hsR1).1
      have hne2 : s ≠ 2 * w - 1 := fun h => (Finset.mem_sdiff.mp hsR1).2 (Finset.mem_filter.mpr ⟨hsFw, h⟩)
      have hne8 : s ≠ 8 * w - 1 := fun h => (Finset.mem_sdiff.mp hsR2).2 (Finset.mem_filter.mpr ⟨hsR1, h⟩)
      exact hcap_std s hsFw hne2 hne8
    rw [hcongr]
    have hfac := factor4_fiber_bound (F := Ftail) (z0 := 64 * w) (by omega) (fun s hs => by
      have hsR2 := (Finset.mem_sdiff.mp hs).1
      have hsR1 := (Finset.mem_sdiff.mp hsR2).1
      have hsFw := (Finset.mem_sdiff.mp hsR1).1
      have hne2 : s ≠ 2 * w - 1 := fun h => (Finset.mem_sdiff.mp hsR1).2 (Finset.mem_filter.mpr ⟨hsFw, h⟩)
      have hne8 : s ≠ 8 * w - 1 := fun h => (Finset.mem_sdiff.mp hsR2).2 (Finset.mem_filter.mpr ⟨hsR1, h⟩)
      have hne32 : s ≠ 32 * w - 1 := fun h => (Finset.mem_sdiff.mp hs).2 (Finset.mem_filter.mpr ⟨hsR2, h⟩)
      have ⟨hsP, hoc⟩ := hFw s hsFw
      obtain ⟨t, ht⟩ := odd_pow_mul_ge (hP_prop s hsP).2.2.1 hw_m3 hoc
      have ht3 : 3 ≤ t := by
        by_contra hlt
        interval_cases t <;> (norm_num at ht; omega)
      refine ⟨t - 3, ?_⟩
      rw [ht]
      have hexp : 2 * t + 1 = 2 * (t - 3) + 7 := by omega
      rw [hexp, pow_add, pow_mul]; norm_num; ring)
    refine hfac.trans_eq ?_
    have hsub : ((192 * w - 4 : ℕ) : ℚ) = 192 * (w : ℚ) - 4 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    push_cast; rw [hsub]; ring
  have hnn_sub : ∀ T : Finset ℕ, T ⊆ Fw → 0 ≤ T.prod cap :=
    fun T hT => Finset.prod_nonneg (fun s hs => hcap_nn s (hT hs))
  have hnn8 := hnn_sub F8 ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
  have hnn32 := hnn_sub F32 (((Finset.filter_subset _ _).trans Finset.sdiff_subset).trans Finset.sdiff_subset)
  have hnnT := hnn_sub Ftail (((Finset.sdiff_subset).trans Finset.sdiff_subset).trans Finset.sdiff_subset)
  have hrhs2 : (0 : ℚ) ≤ ((evalTree (2 * w - 1) wc.c2).1 : ℚ) / ((evalTree (2 * w - 1) wc.c2).2 : ℚ) := by positivity
  have hrhs8 : (0 : ℚ) ≤
      (((if wc.d8 == 0 then evalTree (8 * w - 1) wc.c8 else (1, 1)).1 : ℚ) /
       ((if wc.d8 == 0 then evalTree (8 * w - 1) wc.c8 else (1, 1)).2 : ℚ)) := by positivity
  have hrhs32 : (0 : ℚ) ≤
      (((if wc.d32 == 0 then (32 * w, 32 * w - 2) else (1, 1)).1 : ℚ) /
       ((if wc.d32 == 0 then (32 * w, 32 * w - 2) else (1, 1)).2 : ℚ)) := by positivity
  have hm1 := mul_le_mul hB2 hB8 hnn8 hrhs2
  have hm2 := mul_le_mul hm1 hB32 hnn32 (mul_nonneg hrhs2 hrhs8)
  have hm3 := mul_le_mul hm2 hBtail hnnT (mul_nonneg (mul_nonneg hrhs2 hrhs8) hrhs32)
  rw [hpart]
  refine hm3.trans_eq ?_
  simp only [evalW, mulPair, w]
  push_cast
  ring

private def cert262147 : TreeCert := TreeCert.peel128 7 5 2017

private lemma valid_cert262147 : validTree 262147 cert262147 = true := by decide

private lemma eval_cert262147_bound :
    (((evalTree 262147 cert262147).1 : ℚ) / ((evalTree 262147 cert262147).2 : ℚ)) *
    ((3 * (128 * 65537 : ℕ) : ℚ) / (3 * (128 * 65537 : ℕ) - 4)) ≤ (100000404 / 100000000 : ℚ) := by
  simp only [evalTree, cert262147]
  norm_num

private lemma fiber_65537_bound {P Fz : Finset ℕ}
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 2224 ≤ p ∧ p % 3 = 1 ∧ p ≠ 3967)
    (hFz : ∀ s ∈ Fz, s ∈ P ∧ ordCompl[2] (s + 1) = 65537)
    (cap : ℕ → ℚ)
    (hcap4 : ∀ s ∈ Fz, s = 262147 →
      cap s ≤ ((evalTree 262147 cert262147).1 : ℚ) / ((evalTree 262147 cert262147).2 : ℚ))
    (hcap_std : ∀ s ∈ Fz, s ≠ 262147 → cap s = ((s : ℚ) + 1) / ((s : ℚ) - 1))
    (hcap_nn : ∀ s ∈ Fz, 0 ≤ cap s) :
    ∏ s ∈ Fz, cap s ≤ (100000404 / 100000000 : ℚ) := by
  classical
  set F4 := Fz.filter (fun s => s = 262147)
  set Ftail := Fz \ F4
  have hsplit : Fz.prod cap = F4.prod cap * Ftail.prod cap := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
  have hB4 : F4.prod cap ≤ ((evalTree 262147 cert262147).1 : ℚ) / ((evalTree 262147 cert262147).2 : ℚ) := by
    rcases F4.eq_empty_or_nonempty with hE | ⟨y, hy⟩
    · rw [hE, Finset.prod_empty]; exact evalTree_ge_one cert262147 (by norm_num)
    · have hy4 : y = 262147 := (Finset.mem_filter.mp hy).2
      have hEq : F4 = {262147} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hy4 ▸ hy, fun s hs => (Finset.mem_filter.mp hs).2⟩
      rw [hEq, Finset.prod_singleton]
      exact hcap4 262147 (hy4 ▸ (Finset.mem_filter.mp hy).1) rfl
  have hBtail : Ftail.prod cap ≤ (3 * ((128 * 65537 : ℕ) : ℚ)) / (3 * ((128 * 65537 : ℕ) : ℚ) - 4) := by
    have hcongr : Ftail.prod cap = ∏ s ∈ Ftail, ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
      refine Finset.prod_congr rfl (fun s hs => ?_)
      have ⟨hsFz, hsN4⟩ := Finset.mem_sdiff.mp hs
      exact hcap_std s hsFz (fun h => hsN4 (Finset.mem_filter.mpr ⟨hsFz, h⟩))
    rw [hcongr]
    refine factor4_fiber_bound (F := Ftail) (z0 := 128 * 65537) (by norm_num) (fun s hs => ?_)
    have ⟨hsFz, hsN4⟩ := Finset.mem_sdiff.mp hs
    have hne4 : s ≠ 262147 := fun h => hsN4 (Finset.mem_filter.mpr ⟨hsFz, h⟩)
    have ⟨hsP, hoc⟩ := hFz s hsFz
    have hsI := hP_prop s hsP
    have hs_ge22 : 2224 ≤ s := hsI.2.1
    have h2s : 2 ∣ s + 1 := by
      obtain ⟨k, hk⟩ := hsI.1.odd_of_ne_two (by clear hoc; omega)
      exact ⟨k + 1, by clear hoc; omega⟩
    have he1 : 1 ≤ (s + 1).factorization 2 := Nat.prime_two.factorization_pos_of_dvd (by clear hoc; omega) h2s
    have hpow : s + 1 = 2 ^ (s + 1).factorization 2 * 65537 := by
      have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
      rw [hoc] at this; exact this.symm
    have heven := even_exp_of_mod_three hsI.2.2.1 (by norm_num : 65537 % 3 = 2) hpow
    obtain ⟨t, ht⟩ := heven
    have ht4 : 4 ≤ t := by
      by_contra hlt
      interval_cases t
      · omega
      · rw [ht] at hpow; norm_num at hpow; omega
      · rw [ht] at hpow; norm_num at hpow
        have hcomp : ¬ (1048591 : ℕ).Prime := not_prime_of_isCompWit (d := 19) (by decide)
        exact hcomp (by rw [show 1048591 = s by omega]; exact hsI.1)
      · rw [ht] at hpow; norm_num at hpow
        have hcomp : ¬ (4194367 : ℕ).Prime := not_prime_of_isCompWit (d := 53) (by decide)
        exact hcomp (by rw [show 4194367 = s by omega]; exact hsI.1)
    refine ⟨t - 4, ?_⟩
    rw [ht] at hpow; rw [hpow]
    have hexp : t + t = 2 * (t - 4) + 8 := by omega
    rw [hexp, pow_add, pow_mul]; norm_num; ring
  rw [hsplit]
  have hnnT : 0 ≤ Ftail.prod cap := Finset.prod_nonneg (fun s hs => hcap_nn s (Finset.sdiff_subset hs))
  exact (mul_le_mul hB4 hBtail hnnT (by positivity)).trans eval_cert262147_bound

/- ### 15. Standard no-31 packing wrapper and WCert-peeled packing wrapper -/

private lemma packing_no31_std {S P : Finset ℕ}
    (h3967 : 3967 ∈ S) (hcard4 : S.card ≤ 4)
    (hS_prime : ∀ w ∈ S, w.Prime ∧ 3967 ≤ w)
    (hother : ∀ w ∈ S.erase 3967, 15292 ≤ w)
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 2224 ≤ p ∧ p % 3 = 1 ∧ p ≠ 3967)
    (hP_no31 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 223 ≤ r)
    (hP_div : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      r ∈ P ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r ∈ S)
    (hP_uniq : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂)
    (hP_sqf : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1)
    {Bsingle : ℚ} (hBsingle_nn : 0 ≤ Bsingle)
    (hBsingle_cond : ∀ Fsingle : Finset ℕ,
      (∀ s ∈ Fsingle, s ∈ P ∧ ∃ w ∈ S.erase 3967, ordCompl[2] (s + 1) = w) →
      ∏ s ∈ Fsingle, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ Bsingle) :
    ∏ p ∈ P, ((p : ℚ) + 1) / p ≤ (1000404926 / 1000000000 : ℚ) * Bsingle := by
  have hodd31 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 31 ≤ r :=
    fun p hp r hrp hr2 hd => le_trans (by norm_num) (hP_no31 p hp r hrp hr2 hd)
  refine packing_no31_custom h3967 hcard4 hS_prime hother hP_prop hP_no31 hP_div hP_uniq hP_sqf
    (cap := capFn true) (B607 := capFn true 19423) (Bm13 := capFn true 8191) (Bc1 := capFn true 7933)
    (Bbase := 1000404926 / 1000000000) (Bsingle := Bsingle)
    (le_trans zero_le_one (capFn_ge_one true (by norm_num)))
    (le_trans zero_le_one (capFn_ge_one true (by norm_num)))
    (le_trans zero_le_one (capFn_ge_one true (by norm_num)))
    (by norm_num) hBsingle_nn
    (fun s hs => capFn_ge_one true (le_trans (by norm_num) (hP_prop s hs).2.1))
    (fun L hL hmem hstep => chain_cap_standard_no31 hP_prop hP_no31 (fun q hq => hP_sqf q (Or.inl hq)) hL hmem hstep)
    (fun _ _ _ _ _ => rfl)
    (fun s hs hd607 => start_607_cap true (hP_prop s hs).1 (hP_prop s hs).2.1 (hP_prop s hs).2.2.1 hd607
      (hP_sqf 607 (Or.inr (Or.inr (Or.inr rfl))) s hs) (hodd31 s hs))
    (capFn_ge_one true (by norm_num))
    (fun _ => le_rfl) (capFn_ge_one true (by norm_num))
    (fun _ => le_rfl) (capFn_ge_one true (by norm_num))
    h1_base_full
    (fun Fsingle hFsin => by
      have hcongr : Fsingle.prod (capFn true) = ∏ s ∈ Fsingle, ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
        refine Finset.prod_congr rfl (fun s hs => ?_)
        obtain ⟨hsP, w, hwE, hoc⟩ := hFsin s hs
        have hw15 := hother w hwE
        exact capFn_eq_std_of_ordCompl_ge15292 (hoc ▸ hw15)
      rw [hcongr]; exact hBsingle_cond Fsingle hFsin)

private lemma erase_triple_eq {S : Finset ℕ} {a b c : ℕ}
    (hS : S = {a, b, c}) (hb : b ≠ a) (hc : c ≠ a) : S.erase a = {b, c} := by
  ext u
  simp only [hS, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hne, h1 | h2 | h3⟩
    · exact (hne h1).elim
    · exact Or.inl h2
    · exact Or.inr h3
  · rintro (rfl | rfl)
    · exact ⟨hb, Or.inr (Or.inl rfl)⟩
    · exact ⟨hc, Or.inr (Or.inr rfl)⟩

private lemma packing_no31_with_wcert {S P : Finset ℕ} {z0 : ℕ} (wc : WCert) (use65 : Bool) (no63 : Bool)
    (h3967 : 3967 ∈ S) (hSeq : S = {3967, z0, wc.w})
    (hS_prime : ∀ u ∈ S, u.Prime ∧ 3967 ≤ u)
    (hother : ∀ u ∈ S.erase 3967, 15292 ≤ u)
    (hz0_ne : z0 ≠ 3967) (hw_ne : wc.w ≠ 3967) (hzw_ne : z0 ≠ wc.w)
    (hz0_m3 : z0 % 3 = 2) (hw_m3 : wc.w % 3 = 1)
    (hvalW : validW wc = true)
    (h65_eq : use65 = true → z0 = 65537)
    (hz0_ge : use65 = false → 2097153 ≤ z0)
    (hno63 : no63 = true → 63463 ∉ P)
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 2224 ≤ p ∧ p % 3 = 1 ∧ p ≠ 3967)
    (hP_no31 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 223 ≤ r)
    (hP_div : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      r ∈ P ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r ∈ S)
    (hP_uniq : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂)
    (hP_sqf : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1) :
    ∏ p ∈ P, ((p : ℚ) + 1) / p ≤
      (if no63 then (1000391100 / 1000000000 : ℚ) else (1000404926 / 1000000000 : ℚ)) *
      ((if use65 then (100000404 / 100000000 : ℚ) else (100000032 / 100000000 : ℚ)) *
        (((evalW wc).1 : ℚ) / ((evalW wc).2 : ℚ))) := by
  classical
  have hodd31 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 31 ≤ r :=
    fun p hp r hrp hr2 hd => le_trans (by norm_num) (hP_no31 p hp r hrp hr2 hd)
  have hcard4 : S.card ≤ 4 := by
    rw [hSeq]
    exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
  have hw15 : 15292 ≤ wc.w := hother wc.w (Finset.mem_erase.mpr ⟨hw_ne, by rw [hSeq]; simp⟩)
  have hvalidW_split := hvalW
  simp only [validW, Bool.and_eq_true] at hvalidW_split
  obtain ⟨⟨hvc2, hvd8⟩, _⟩ := hvalidW_split
  -- Define custom cap function overriding 7933 (if no63), 262147 (if use65), 2*w-1, and 8*w-1 (if d8=0)
  let cap : ℕ → ℚ := fun s =>
    if s = 7933 ∧ no63 = true then (7934 / 7933 : ℚ) * (1015424 / 1015422 : ℚ)
    else if s = 262147 ∧ use65 = true then
      ((evalTree 262147 cert262147).1 : ℚ) / ((evalTree 262147 cert262147).2 : ℚ)
    else if s = 2 * wc.w - 1 then
      ((evalTree (2 * wc.w - 1) wc.c2).1 : ℚ) / ((evalTree (2 * wc.w - 1) wc.c2).2 : ℚ)
    else if s = 8 * wc.w - 1 ∧ wc.d8 = 0 then
      ((evalTree (8 * wc.w - 1) wc.c8).1 : ℚ) / ((evalTree (8 * wc.w - 1) wc.c8).2 : ℚ)
    else capFn true s
  have hcap_ge1 : ∀ s ∈ P, 1 ≤ cap s := by
    intro s hs
    dsimp only [cap]
    split_ifs
    · norm_num
    · exact evalTree_ge_one cert262147 (by norm_num)
    · exact evalTree_ge_one wc.c2 (by omega)
    · exact evalTree_ge_one wc.c8 (by omega)
    · exact capFn_ge_one true (le_trans (by norm_num) (hP_prop s hs).2.1)
  have hcap_chain : ∀ L : List ℕ, (hL : L ≠ []) → (∀ u ∈ L, u ∈ P) →
      (∀ i (hi : i + 1 < L.length), L[i] ∣ L[i + 1] + 1 ∧ 2 * L[i] ≤ L[i + 1] + 1) →
      ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤ cap (L[0]'(List.length_pos_of_ne_nil hL)) := by
    intro L hL hmem hstep
    dsimp only [cap]
    split_ifs with h1 h2 h3 h4
    · exact chain_cap_7933_no63 hP_prop hP_no31 (fun q hq => hP_sqf q (Or.inl hq)) (hno63 h1.2) hL h1.1 hmem hstep
    · have ht := chain_prod_le_treeCert hP_prop hP_no31 (fun q hq => hP_sqf q (Or.inl hq))
        cert262147 L hL hmem hstep (by rw [h2.1]; exact valid_cert262147)
      simpa [h2.1] using ht
    · have ht := chain_prod_le_treeCert hP_prop hP_no31 (fun q hq => hP_sqf q (Or.inl hq))
        wc.c2 L hL hmem hstep (by rw [h3]; exact hvc2)
      simpa [h3] using ht
    · have hvc8 : validTree (8 * wc.w - 1) wc.c8 = true := by simpa [h4.2] using hvd8
      have ht := chain_prod_le_treeCert hP_prop hP_no31 (fun q hq => hP_sqf q (Or.inl hq))
        wc.c8 L hL hmem hstep (by rw [h4.1]; exact hvc8)
      simpa [h4.1] using ht
    · exact chain_cap_standard_no31 hP_prop hP_no31 (fun q hq => hP_sqf q (Or.inl hq)) hL hmem hstep
  have hcap_base : ∀ s ∈ P, s ≠ 8191 → s ≠ 7933 → (∀ u ∈ S.erase 3967, ordCompl[2] (s + 1) ≠ u) →
      cap s = capFn true s := by
    intro s _ _ hne79 hnsin
    have hwE : wc.w ∈ S.erase 3967 := Finset.mem_erase.mpr ⟨hw_ne, by rw [hSeq]; simp⟩
    have hzE : z0 ∈ S.erase 3967 := Finset.mem_erase.mpr ⟨hz0_ne, by rw [hSeq]; simp⟩
    have hns2 : s ≠ 2 * wc.w - 1 := by
      intro h; apply hnsin wc.w hwE
      have hwodd : wc.w % 2 = 1 := prime_odd_mod2 (hS_prime wc.w (Finset.mem_erase.mp hwE).2).1 (by omega)
      exact ordCompl_two_eq (k := 1) hwodd (by omega)
    have hns8 : s ≠ 8 * wc.w - 1 := by
      intro h; apply hnsin wc.w hwE
      have hwodd : wc.w % 2 = 1 := prime_odd_mod2 (hS_prime wc.w (Finset.mem_erase.mp hwE).2).1 (by omega)
      exact ordCompl_two_eq (k := 3) hwodd (by omega)
    have hns262 : ¬ (s = 262147 ∧ use65 = true) := by
      rintro ⟨rfl, hu⟩
      apply hnsin z0 hzE
      rw [h65_eq hu]; exact ordCompl_two_eq (k := 2) (by decide) (by norm_num)
    dsimp only [cap]
    simp [hne79, hns262, hns2, hns8]
  refine packing_no31_custom h3967 hcard4 hS_prime hother hP_prop hP_no31 hP_div hP_uniq hP_sqf
    (cap := cap) (B607 := capFn true 19423) (Bm13 := capFn true 8191)
    (Bc1 := if no63 then (7934 / 7933 : ℚ) * (1015424 / 1015422 : ℚ) else capFn true 7933)
    (Bbase := if no63 then (1000391100 / 1000000000 : ℚ) else (1000404926 / 1000000000 : ℚ))
    (Bsingle := (if use65 then (100000404 / 100000000 : ℚ) else (100000032 / 100000000 : ℚ)) *
      (((evalW wc).1 : ℚ) / ((evalW wc).2 : ℚ)))
    (le_trans zero_le_one (capFn_ge_one true (by norm_num)))
    (le_trans zero_le_one (capFn_ge_one true (by norm_num)))
    (by cases no63 <;> simp [capFn] <;> positivity)
    (by cases no63 <;> norm_num)
    (mul_nonneg (by cases use65 <;> norm_num) (by positivity))
    hcap_ge1 hcap_chain hcap_base
    (fun s hs hd607 => by
      have hne81 : s ≠ 8191 := fun h => by subst h; norm_num at hd607
      have hne79 : s ≠ 7933 := fun h => by subst h; norm_num at hd607
      have hnsin : ∀ u ∈ S.erase 3967, ordCompl[2] (s + 1) ≠ u := fun u hu heq => by
        have hu607 : 607 ∣ ordCompl[2] (s + 1) := odd_dvd_ordCompl (by decide) hd607
        rw [heq] at hu607
        have := (Nat.prime_dvd_prime_iff_eq prime_607 (hS_prime u (Finset.mem_erase.mp hu).2).1).mp hu607
        have := hother u hu; omega
      rw [hcap_base s hs hne81 hne79 hnsin]
      exact start_607_cap true (hP_prop s hs).1 (hP_prop s hs).2.1 (hP_prop s hs).2.2.1 hd607
        (hP_sqf 607 (Or.inr (Or.inr (Or.inr rfl))) s hs) (hodd31 s hs))
    (capFn_ge_one true (by norm_num))
    (fun h81 => by
      dsimp only [cap]
      have hne2 : 8191 ≠ 2 * wc.w - 1 := by omega
      have hne8 : 8191 ≠ 8 * wc.w - 1 := by omega
      simp [hne2, hne8])
    (capFn_ge_one true (by norm_num))
    (fun _ => by
      dsimp only [cap]
      cases no63
      · have hne2 : 7933 ≠ 2 * wc.w - 1 := by omega
        have hne8 : 7933 ≠ 8 * wc.w - 1 := by omega
        simp [hne2, hne8]
      · simp)
    (by cases no63 <;> (simp [capFn]; try norm_num))
    (by
      cases no63
      · exact h1_base_full
      · exact h1_base_no63463)
    (fun Fsingle hFsin => by
      -- Split Fsingle into Fz (ordCompl = z0) and Fw (ordCompl = wc.w)
      have hE_eq : S.erase 3967 = {z0, wc.w} := erase_triple_eq hSeq hz0_ne hw_ne
      set Fz := Fsingle.filter (fun s => ordCompl[2] (s + 1) = z0)
      set Fw := Fsingle \ Fz
      have hsplit : Fsingle.prod cap = Fz.prod cap * Fw.prod cap := by
        rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
      have hFw_spec : ∀ s ∈ Fw, s ∈ P ∧ ordCompl[2] (s + 1) = wc.w := fun s hs => by
        have ⟨hsF, hsNz⟩ := Finset.mem_sdiff.mp hs
        obtain ⟨hsP, u, huE, hoc⟩ := hFsin s hsF
        rw [hE_eq, Finset.mem_insert, Finset.mem_singleton] at huE
        rcases huE with rfl | rfl
        · exact (hsNz (Finset.mem_filter.mpr ⟨hsF, hoc⟩)).elim
        · exact ⟨hsP, hoc⟩
      -- Bound Fz
      have hBz : Fz.prod cap ≤ (if use65 then (100000404 / 100000000 : ℚ) else (100000032 / 100000000 : ℚ)) := by
        cases h65 : use65
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hz2M : 2097153 ≤ z0 := hz0_ge h65
          have hcongr : Fz.prod cap = ∏ s ∈ Fz, ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
            refine Finset.prod_congr rfl (fun s hs => ?_)
            have ⟨hsF, hoc⟩ := Finset.mem_filter.mp hs
            have hsP := (hFsin s hsF).1
            have hne79 : s ≠ 7933 := fun h => by rw [h, ordCompl_two_eq (m := 7933 + 1) (k := 1) (r := 3967) (by decide) (by norm_num)] at hoc; omega
            have hne2 : s ≠ 2 * wc.w - 1 := fun h => by
              have hwodd : wc.w % 2 = 1 := prime_odd_mod2 (hS_prime wc.w (by rw [hSeq]; simp)).1 (by omega)
              rw [ordCompl_two_eq (k := 1) hwodd (by omega)] at hoc
              exact hzw_ne hoc.symm
            have hne8 : s ≠ 8 * wc.w - 1 := fun h => by
              have hwodd : wc.w % 2 = 1 := prime_odd_mod2 (hS_prime wc.w (by rw [hSeq]; simp)).1 (by omega)
              rw [ordCompl_two_eq (k := 3) hwodd (by omega)] at hoc
              exact hzw_ne hoc.symm
            dsimp only [cap]
            rw [if_neg (fun h => hne79 h.1), if_neg (fun h => by rw [h65] at h; exact Bool.false_ne_true h.2),
                if_neg hne2, if_neg (fun h => hne8 h.1)]
            exact capFn_eq_std_of_ordCompl_ge15292 (by rw [hoc]; exact le_trans (by norm_num) hz2M)
          rw [hcongr]
          have hfac := factor4_fiber_bound (F := Fz) (z0 := 2 * z0) (by omega) (fun s hs => by
            have ⟨hsF, hoc⟩ := Finset.mem_filter.mp hs
            have hsI := hP_prop s (hFsin s hsF).1
            have hs22 : 2224 ≤ s := hsI.2.1
            have h2s : 2 ∣ s + 1 := by
              obtain ⟨k, hk⟩ := hsI.1.odd_of_ne_two (ne_of_gt (lt_of_lt_of_le (by norm_num) hs22))
              exact ⟨k + 1, by linarith only [hk]⟩
            have he1 : 1 ≤ (s + 1).factorization 2 :=
              Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero s) h2s
            have hpow : s + 1 = 2 ^ (s + 1).factorization 2 * z0 := by
              have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2; rw [hoc] at this; exact this.symm
            obtain ⟨t, ht⟩ := even_exp_of_mod_three hsI.2.2.1 hz0_m3 hpow
            refine ⟨t - 1, ?_⟩
            rw [hpow, ht]; have hexp : t + t = 2 * (t - 1) + 2 := by clear hpow hoc; omega
            rw [hexp, pow_add, pow_mul]; norm_num; ring)
          refine hfac.trans ?_
          have hz0q : (2097153 : ℚ) ≤ (z0 : ℚ) := by exact_mod_cast hz2M
          push_cast
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith
        · simp only [↓reduceIte]
          have hz65 : z0 = 65537 := h65_eq h65
          refine fiber_65537_bound hP_prop (fun s hs => ⟨(hFsin s (Finset.mem_filter.mp hs).1).1,
            hz65 ▸ (Finset.mem_filter.mp hs).2⟩) cap
            (fun s _ hs262 => by
              dsimp only [cap]; rw [hs262, h65]; simp)
            (fun s hs hne262 => by
              have ⟨hsF, hoc⟩ := Finset.mem_filter.mp hs
              have hne79 : s ≠ 7933 := fun h => by rw [h, ordCompl_two_eq (m := 7933 + 1) (k := 1) (r := 3967) (by decide) (by norm_num)] at hoc; omega
              have hne2 : s ≠ 2 * wc.w - 1 := fun h => by
                have hwodd : wc.w % 2 = 1 := prime_odd_mod2 (hS_prime wc.w (by rw [hSeq]; simp)).1 (by omega)
                rw [ordCompl_two_eq (k := 1) hwodd (by omega)] at hoc
                exact hzw_ne hoc.symm
              have hne8 : s ≠ 8 * wc.w - 1 := fun h => by
                have hwodd : wc.w % 2 = 1 := prime_odd_mod2 (hS_prime wc.w (by rw [hSeq]; simp)).1 (by omega)
                rw [ordCompl_two_eq (k := 3) hwodd (by omega)] at hoc
                exact hzw_ne hoc.symm
              dsimp only [cap]
              rw [if_neg (fun h => hne79 h.1), if_neg (fun h => hne262 h.1), if_neg hne2, if_neg (fun h => hne8 h.1)]
              exact capFn_eq_std_of_ordCompl_ge15292 (by rw [hoc, hz65]; norm_num))
            (fun s hs => le_trans zero_le_one (hcap_ge1 s (hFsin s (Finset.mem_filter.mp hs).1).1))
      -- Bound Fw via wcert_fiber_bound
      have hBw : Fw.prod cap ≤ ((evalW wc).1 : ℚ) / ((evalW wc).2 : ℚ) := by
        refine wcert_fiber_bound wc hvalW hw15 hw_m3 hP_prop hFw_spec cap
          (fun s hs hs2 => by
            have ⟨hsP, hoc⟩ := hFw_spec s hs
            have hne79 : s ≠ 7933 := by omega
            have hne262 : ¬ (s = 262147 ∧ use65 = true) := by
              rintro ⟨rfl, hu⟩; rw [h65_eq hu] at hzw_ne
              have : ordCompl[2] (262147 + 1) = 65537 := ordCompl_two_eq (k := 2) (by decide) (by norm_num)
              omega
            dsimp only [cap]
            rw [if_neg (fun h => hne79 h.1), if_neg hne262, if_pos hs2])
          (fun hd8 s hs hs8 => by
            have ⟨hsP, hoc⟩ := hFw_spec s hs
            have hne79 : s ≠ 7933 := by omega
            have hne2 : s ≠ 2 * wc.w - 1 := by omega
            have hne262 : ¬ (s = 262147 ∧ use65 = true) := by
              rintro ⟨rfl, hu⟩; rw [h65_eq hu] at hzw_ne
              have : ordCompl[2] (262147 + 1) = 65537 := ordCompl_two_eq (k := 2) (by decide) (by norm_num)
              omega
            dsimp only [cap]
            rw [if_neg (fun h => hne79 h.1), if_neg hne262, if_neg hne2, if_pos ⟨hs8, hd8⟩])
          (fun s hs hne2 hne8 => by
            have ⟨hsP, hoc⟩ := hFw_spec s hs
            have hne79 : s ≠ 7933 := fun h => by rw [h, ordCompl_two_eq (m := 7933 + 1) (k := 1) (r := 3967) (by decide) (by norm_num)] at hoc; omega
            have hne262 : ¬ (s = 262147 ∧ use65 = true) := by
              rintro ⟨rfl, hu⟩; rw [h65_eq hu] at hzw_ne
              have : ordCompl[2] (262147 + 1) = 65537 := ordCompl_two_eq (k := 2) (by decide) (by norm_num)
              omega
            dsimp only [cap]
            rw [if_neg (fun h => hne79 h.1), if_neg hne262, if_neg hne2, if_neg (fun h => hne8 h.1)]
            exact capFn_eq_std_of_ordCompl_ge15292 (by rw [hoc]; exact hw15))
          (fun s hs => le_trans zero_le_one (hcap_ge1 s (hFw_spec s hs).1))
      rw [hsplit]
      have hnnW : 0 ≤ Fw.prod cap := Finset.prod_nonneg (fun s hs => le_trans zero_le_one (hcap_ge1 s (hFw_spec s hs).1))
      exact mul_le_mul hBz hBw hnnW (by cases use65 <;> norm_num))


/- ### 16. New helpers for even-`v(3967)` branch (`R3.H2.R1.H2.R1`) -/

private lemma s_own_power_bound_ge4 {S : Finset ℕ} {a : ℕ} {v : ℕ → ℕ}
    (h3967 : 3967 ∈ S) (hcard4 : S.card ≤ 4) (ha64 : 64 ≤ a)
    (hother : ∀ w ∈ S.erase 3967, 15292 ≤ w)
    (hv2 : ∀ w ∈ S, 2 ≤ v w) (hv3967 : 4 ≤ v 3967) :
    ((1 + (2 : ℚ) ^ a) / (2 : ℚ) ^ a) *
      ∏ w ∈ S, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) ≤ (100000002 / 100000000 : ℚ) := by
  have h2le : (1 + (2 : ℚ) ^ a) / (2 : ℚ) ^ a ≤ 1 + 1 / (2 : ℚ) ^ 64 := by
    rw [add_div, div_self (by positivity), add_comm]
    have hpow : (2 : ℚ) ^ 64 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) ha64
    have := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < (2 : ℚ) ^ 64) hpow
    linarith
  have hS_split : ∏ w ∈ S, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) =
      ((1 + (3967 : ℚ) ^ v 3967) / (3967 : ℚ) ^ v 3967) *
      ∏ w ∈ S.erase 3967, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) := by
    have h1 := Finset.mul_prod_erase S (fun w : ℕ => (1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) h3967
    simpa using h1.symm
  have h3967_le : (1 + (3967 : ℚ) ^ v 3967) / (3967 : ℚ) ^ v 3967 ≤ 1 + 1 / (3967 : ℚ) ^ 4 := by
    have hpos : (0 : ℚ) < (3967 : ℚ) ^ v 3967 := by positivity
    rw [add_div, div_self hpos.ne', add_comm]
    have hpow : (3967 : ℚ) ^ 4 ≤ (3967 : ℚ) ^ v 3967 := pow_le_pow_right₀ (by norm_num) hv3967
    have := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < (3967 : ℚ) ^ 4) hpow
    linarith
  have hrest_le : ∏ w ∈ S.erase 3967, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) ≤
      (1 + 1 / (15292 : ℚ) ^ 2) ^ 3 := by
    have h1 : ∏ w ∈ S.erase 3967, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) ≤
        ∏ _w ∈ S.erase 3967, (1 + 1 / (15292 : ℚ) ^ 2) := by
      refine Finset.prod_le_prod (fun w hw => ?_) (fun w hw => ?_)
      · have hw0 : (0 : ℚ) < (w : ℚ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) (hother w hw)
        positivity
      · have hwS := (Finset.mem_erase.mp hw).2
        have hwq : (15292 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hother w hw
        have hpos : (0 : ℚ) < (w : ℚ) ^ v w := by positivity
        rw [add_div, div_self hpos.ne', add_comm]
        have hpow : (w : ℚ) ^ 2 ≤ (w : ℚ) ^ v w := pow_le_pow_right₀ (by linarith) (hv2 w hwS)
        have hsq : (15292 : ℚ) ^ 2 ≤ (w : ℚ) ^ 2 := by nlinarith
        have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < (15292 : ℚ) ^ 2) (hsq.trans hpow)
        linarith
    rw [Finset.prod_const] at h1
    refine h1.trans ?_
    have hcardE : (S.erase 3967).card ≤ 3 := by
      have := Finset.card_erase_of_mem h3967; omega
    exact pow_le_pow_right₀ (by norm_num) hcardE
  have hS_nn : (0 : ℚ) ≤ ∏ w ∈ S, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) := by
    rw [hS_split]
    exact mul_nonneg (by positivity) (Finset.prod_nonneg (fun w hw => by
      have hw0 : (0 : ℚ) < (w : ℚ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) (hother w hw)
      positivity))
  have hrest_nn : (0 : ℚ) ≤ ∏ w ∈ S.erase 3967, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) :=
    Finset.prod_nonneg (fun w hw => by
      have hw0 : (0 : ℚ) < (w : ℚ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) (hother w hw)
      positivity)
  have hS_le : ∏ w ∈ S, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) ≤
      (1 + 1 / (3967 : ℚ) ^ 4) * (1 + 1 / (15292 : ℚ) ^ 2) ^ 3 := by
    rw [hS_split]
    exact mul_le_mul h3967_le hrest_le hrest_nn (by positivity)
  have hmul := mul_le_mul h2le hS_le hS_nn (by positivity)
  exact hmul.trans (by norm_num)

private lemma single_S_fiber_missing_4w {P Fw : Finset ℕ} {w : ℕ}
    (_hw_p : w.Prime) (hw3 : 3967 ≤ w) (hw_m3 : w % 3 = 2) (hcomp : ¬ (4 * w - 1).Prime)
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 2224 ≤ p ∧ p % 3 = 1 ∧ p ≠ 3967)
    (hFw : ∀ s ∈ Fw, s ∈ P ∧ ordCompl[2] (s + 1) = w) :
    ∏ s ∈ Fw, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (6 * (w : ℚ)) / (6 * (w : ℚ) - 1) := by
  have hfac := factor4_fiber_bound (F := Fw) (z0 := 8 * w) (by omega) (fun s hs => by
    have ⟨hsP, hoc⟩ := hFw s hs
    have hsI := hP_prop s hsP
    have hs22 : 2224 ≤ s := hsI.2.1
    have h2s : 2 ∣ s + 1 := by
      obtain ⟨k, hk⟩ := hsI.1.odd_of_ne_two (ne_of_gt (lt_of_lt_of_le (by norm_num) hs22))
      exact ⟨k + 1, by linarith only [hk]⟩
    have he1 : 1 ≤ (s + 1).factorization 2 :=
      Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero s) h2s
    have hpow : s + 1 = 2 ^ (s + 1).factorization 2 * w := by
      have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2; rw [hoc] at this; exact this.symm
    obtain ⟨t, ht⟩ := even_exp_of_mod_three hsI.2.2.1 hw_m3 hpow
    have ht2 : 2 ≤ t := by
      by_contra hlt
      interval_cases t
      · clear hpow hoc; omega
      · rw [ht] at hpow; norm_num at hpow
        exact hcomp (show (4 * w - 1).Prime by rw [show 4 * w - 1 = s by omega]; exact hsI.1)
    refine ⟨t - 2, ?_⟩
    rw [hpow, ht]
    have hexp : t + t = 2 * (t - 2) + 4 := by clear hpow hoc; omega
    rw [hexp, pow_add, pow_mul]; norm_num; ring)
  refine hfac.trans_eq ?_
  have hwq : (3967 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw3
  push_cast
  rw [div_eq_div_iff (by linarith) (by linarith)]; ring

private lemma wcert2_fiber_bound {P Fw : Finset ℕ} (wc : WCert2)
    (hvalid : validW2 wc = true) (hw3 : 15292 ≤ wc.w) (hw_m3 : wc.w % 3 = 2)
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 2224 ≤ p ∧ p % 3 = 1 ∧ p ≠ 3967)
    (hFw : ∀ s ∈ Fw, s ∈ P ∧ ordCompl[2] (s + 1) = wc.w)
    (cap : ℕ → ℚ)
    (hcap4 : ∀ s ∈ Fw, s = 4 * wc.w - 1 →
      cap s ≤ ((evalTree (4 * wc.w - 1) wc.c4).1 : ℚ) / ((evalTree (4 * wc.w - 1) wc.c4).2 : ℚ))
    (hcap16 : wc.d16 = 0 → ∀ s ∈ Fw, s = 16 * wc.w - 1 →
      cap s ≤ ((evalTree (16 * wc.w - 1) wc.c16).1 : ℚ) / ((evalTree (16 * wc.w - 1) wc.c16).2 : ℚ))
    (hcap_std : ∀ s ∈ Fw, s ≠ 4 * wc.w - 1 → s ≠ 16 * wc.w - 1 → cap s = ((s : ℚ) + 1) / ((s : ℚ) - 1))
    (hcap_nn : ∀ s ∈ Fw, 0 ≤ cap s) :
    ∏ s ∈ Fw, cap s ≤ ((evalW2 wc).1 : ℚ) / ((evalW2 wc).2 : ℚ) := by
  classical
  simp only [validW2, Bool.and_eq_true] at hvalid
  obtain ⟨⟨hvc4, hvd16⟩, hvd64⟩ := hvalid
  set w := wc.w
  set F4 := Fw.filter (fun s => s = 4 * w - 1)
  set R1 := Fw \ F4
  set F16 := R1.filter (fun s => s = 16 * w - 1)
  set R2 := R1 \ F16
  set F64 := R2.filter (fun s => s = 64 * w - 1)
  set Ftail := R2 \ F64
  have hsplit : ∀ (A : Finset ℕ) (p : ℕ → Prop) [DecidablePred p],
      A.prod cap = (A.filter p).prod cap * (A \ A.filter p).prod cap := fun A p _ => by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset p A)]
  have hpart : Fw.prod cap = F4.prod cap * F16.prod cap * F64.prod cap * Ftail.prod cap := by
    have e1 := hsplit Fw (fun s => s = 4 * w - 1)
    have e2 := hsplit R1 (fun s => s = 16 * w - 1)
    have e3 := hsplit R2 (fun s => s = 64 * w - 1)
    change Fw.prod cap = F4.prod cap * R1.prod cap at e1
    change R1.prod cap = F16.prod cap * R2.prod cap at e2
    change R2.prod cap = F64.prod cap * Ftail.prod cap at e3
    rw [e1, e2, e3]; ring
  have hB4 : F4.prod cap ≤ ((evalTree (4 * w - 1) wc.c4).1 : ℚ) / ((evalTree (4 * w - 1) wc.c4).2 : ℚ) := by
    rcases F4.eq_empty_or_nonempty with hE | ⟨y, hy⟩
    · rw [hE, Finset.prod_empty]; exact evalTree_ge_one wc.c4 (by omega)
    · have hy4 : y = 4 * w - 1 := (Finset.mem_filter.mp hy).2
      have hEq : F4 = {4 * w - 1} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hy4 ▸ hy, fun s hs => (Finset.mem_filter.mp hs).2⟩
      rw [hEq, Finset.prod_singleton]
      exact hcap4 (4 * w - 1) (hy4 ▸ (Finset.mem_filter.mp hy).1) rfl
  have hB16 : F16.prod cap ≤
      (((if wc.d16 == 0 then evalTree (16 * w - 1) wc.c16 else (1, 1)).1 : ℚ) /
       ((if wc.d16 == 0 then evalTree (16 * w - 1) wc.c16 else (1, 1)).2 : ℚ)) := by
    by_cases hd16 : wc.d16 = 0
    · simp only [hd16, beq_self_eq_true, ↓reduceIte]
      rcases F16.eq_empty_or_nonempty with hE | ⟨y, hy⟩
      · rw [hE, Finset.prod_empty]; exact evalTree_ge_one wc.c16 (by omega)
      · have hy16 : y = 16 * w - 1 := (Finset.mem_filter.mp hy).2
        have hEq : F16 = {16 * w - 1} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hy16 ▸ hy, fun s hs => (Finset.mem_filter.mp hs).2⟩
        rw [hEq, Finset.prod_singleton]
        exact hcap16 hd16 (16 * w - 1) (Finset.sdiff_subset (hy16 ▸ (Finset.mem_filter.mp hy).1)) rfl
    · have hd16b : (wc.d16 == 0) = false := beq_false_of_ne hd16
      simp only [hd16b, Bool.false_eq_true, ↓reduceIte] at hvd16 ⊢
      have hE : F16 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun y hy => by
        have hy16 : y = 16 * w - 1 := (Finset.mem_filter.mp hy).2
        have hyP := (hFw y (Finset.sdiff_subset (Finset.mem_filter.mp hy).1)).1
        exact not_prime_of_isCompWit hvd16 (hy16 ▸ (hP_prop y hyP).1))
      rw [hE, Finset.prod_empty]; norm_num
  have hB64 : F64.prod cap ≤
      (((if wc.d64 == 0 then (64 * w, 64 * w - 2) else (1, 1)).1 : ℚ) /
       ((if wc.d64 == 0 then (64 * w, 64 * w - 2) else (1, 1)).2 : ℚ)) := by
    by_cases hd64 : wc.d64 = 0
    · simp only [hd64, beq_self_eq_true, ↓reduceIte]
      rcases F64.eq_empty_or_nonempty with hE | ⟨y, hy⟩
      · rw [hE, Finset.prod_empty]
        have hsub : ((64 * w - 2 : ℕ) : ℚ) = 64 * (w : ℚ) - 2 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hwq : (15292 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw3
        push_cast; rw [hsub, one_le_div (by linarith)]; linarith
      · have hy64 : y = 64 * w - 1 := (Finset.mem_filter.mp hy).2
        have hEq : F64 = {64 * w - 1} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hy64 ▸ hy, fun s hs => (Finset.mem_filter.mp hs).2⟩
        rw [hEq, Finset.prod_singleton]
        have hyFw : 64 * w - 1 ∈ Fw := Finset.sdiff_subset (Finset.sdiff_subset (hy64 ▸ (Finset.mem_filter.mp hy).1))
        rw [hcap_std (64 * w - 1) hyFw (by omega) (by omega)]
        have h1 : ((64 * w - 1 : ℕ) : ℚ) = 64 * (w : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
        have h2 : ((64 * w - 2 : ℕ) : ℚ) = 64 * (w : ℚ) - 2 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
        push_cast; rw [h1, h2]; ring_nf; exact le_rfl
    · have hd64b : (wc.d64 == 0) = false := beq_false_of_ne hd64
      simp only [hd64b, Bool.false_eq_true, ↓reduceIte] at hvd64 ⊢
      have hE : F64 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun y hy => by
        have hy64 : y = 64 * w - 1 := (Finset.mem_filter.mp hy).2
        have hyP := (hFw y (Finset.sdiff_subset (Finset.sdiff_subset (Finset.mem_filter.mp hy).1))).1
        exact not_prime_of_isCompWit hvd64 (hy64 ▸ (hP_prop y hyP).1))
      rw [hE, Finset.prod_empty]; norm_num
  have hBtail : Ftail.prod cap ≤ ((384 * w : ℕ) : ℚ) / ((384 * w - 4 : ℕ) : ℚ) := by
    have hcongr : Ftail.prod cap = ∏ s ∈ Ftail, ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
      refine Finset.prod_congr rfl (fun s hs => ?_)
      have hsR2 := (Finset.mem_sdiff.mp hs).1
      have hsR1 := (Finset.mem_sdiff.mp hsR2).1
      have hsFw := (Finset.mem_sdiff.mp hsR1).1
      have hne4 : s ≠ 4 * w - 1 := fun h => (Finset.mem_sdiff.mp hsR1).2 (Finset.mem_filter.mpr ⟨hsFw, h⟩)
      have hne16 : s ≠ 16 * w - 1 := fun h => (Finset.mem_sdiff.mp hsR2).2 (Finset.mem_filter.mpr ⟨hsR1, h⟩)
      exact hcap_std s hsFw hne4 hne16
    rw [hcongr]
    have hfac := factor4_fiber_bound (F := Ftail) (z0 := 128 * w) (by omega) (fun s hs => by
      have hsR2 := (Finset.mem_sdiff.mp hs).1
      have hsR1 := (Finset.mem_sdiff.mp hsR2).1
      have hsFw := (Finset.mem_sdiff.mp hsR1).1
      have hne4 : s ≠ 4 * w - 1 := fun h => (Finset.mem_sdiff.mp hsR1).2 (Finset.mem_filter.mpr ⟨hsFw, h⟩)
      have hne16 : s ≠ 16 * w - 1 := fun h => (Finset.mem_sdiff.mp hsR2).2 (Finset.mem_filter.mpr ⟨hsR1, h⟩)
      have hne64 : s ≠ 64 * w - 1 := fun h => (Finset.mem_sdiff.mp hs).2 (Finset.mem_filter.mpr ⟨hsR2, h⟩)
      have ⟨hsP, hoc⟩ := hFw s hsFw
      have hsI := hP_prop s hsP
      have h2s : 2 ∣ s + 1 := by
        obtain ⟨k, hk⟩ := hsI.1.odd_of_ne_two (ne_of_gt (lt_of_lt_of_le (by norm_num) hsI.2.1))
        exact ⟨k + 1, by linarith only [hk]⟩
      have he1 : 1 ≤ (s + 1).factorization 2 :=
        Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero s) h2s
      have hpow : s + 1 = 2 ^ (s + 1).factorization 2 * w := by
        have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2; rw [hoc] at this; exact this.symm
      obtain ⟨t, ht⟩ := even_exp_of_mod_three hsI.2.2.1 hw_m3 hpow
      have ht4 : 4 ≤ t := by
        by_contra hlt
        interval_cases t
        · clear hpow hoc; omega
        · rw [ht] at hpow; norm_num at hpow; omega
        · rw [ht] at hpow; norm_num at hpow; omega
        · rw [ht] at hpow; norm_num at hpow; omega
      refine ⟨t - 4, ?_⟩
      rw [hpow, ht]
      have hexp : t + t = 2 * (t - 4) + 8 := by clear hpow hoc; omega
      rw [hexp, pow_add, pow_mul]; norm_num; ring)
    refine hfac.trans_eq ?_
    have hsub : ((384 * w - 4 : ℕ) : ℚ) = 384 * (w : ℚ) - 4 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    push_cast; rw [hsub]; ring
  have hnn_sub : ∀ T : Finset ℕ, T ⊆ Fw → 0 ≤ T.prod cap :=
    fun T hT => Finset.prod_nonneg (fun s hs => hcap_nn s (hT hs))
  have hnn16 := hnn_sub F16 ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
  have hnn64 := hnn_sub F64 (((Finset.filter_subset _ _).trans Finset.sdiff_subset).trans Finset.sdiff_subset)
  have hnnT := hnn_sub Ftail ((Finset.sdiff_subset.trans Finset.sdiff_subset).trans Finset.sdiff_subset)
  have h12 := mul_le_mul hB4 hB16 hnn16 (by positivity)
  have h123 := mul_le_mul h12 hB64 hnn64 (by positivity)
  have h1234 := mul_le_mul h123 hBtail hnnT (by positivity)
  rw [hpart]
  refine h1234.trans_eq ?_
  simp only [evalW2, mulPair, w]
  push_cast
  ring

private lemma packing_no31_with_wcert2 {S P : Finset ℕ} {z0 : ℕ} (wc : WCert2) (use65 : Bool)
    (h3967 : 3967 ∈ S) (hSeq : S = {3967, z0, wc.w})
    (hS_prime : ∀ u ∈ S, u.Prime ∧ 3967 ≤ u)
    (hother : ∀ u ∈ S.erase 3967, 15292 ≤ u)
    (hz0_ne : z0 ≠ 3967) (hw_ne : wc.w ≠ 3967) (hzw_ne : z0 ≠ wc.w)
    (hz0_m3 : z0 % 3 = 2) (hw_m3 : wc.w % 3 = 2)
    (hvalW : validW2 wc = true)
    (h65_eq : use65 = true → z0 = 65537)
    (hz0_ge : use65 = false → 2097153 ≤ z0)
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 2224 ≤ p ∧ p % 3 = 1 ∧ p ≠ 3967)
    (hP_no31 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 223 ≤ r)
    (hP_div : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      r ∈ P ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r ∈ S)
    (hP_uniq : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂)
    (hP_sqf : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1) :
    ∏ p ∈ P, ((p : ℚ) + 1) / p ≤
      (1000404926 / 1000000000 : ℚ) *
      ((if use65 then (100000404 / 100000000 : ℚ) else (100000032 / 100000000 : ℚ)) *
        (((evalW2 wc).1 : ℚ) / ((evalW2 wc).2 : ℚ))) := by
  classical
  have hodd31 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 31 ≤ r :=
    fun p hp r hrp hr2 hd => le_trans (by norm_num) (hP_no31 p hp r hrp hr2 hd)
  have hcard4 : S.card ≤ 4 := by
    rw [hSeq]
    exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
  have hw15 : 15292 ≤ wc.w := hother wc.w (Finset.mem_erase.mpr ⟨hw_ne, by rw [hSeq]; simp⟩)
  have hvalidW_split := hvalW
  simp only [validW2, Bool.and_eq_true] at hvalidW_split
  obtain ⟨⟨hvc4, hvd16⟩, _⟩ := hvalidW_split
  let cap : ℕ → ℚ := fun s =>
    if s = 262147 ∧ use65 = true then
      ((evalTree 262147 cert262147).1 : ℚ) / ((evalTree 262147 cert262147).2 : ℚ)
    else if s = 4 * wc.w - 1 then
      ((evalTree (4 * wc.w - 1) wc.c4).1 : ℚ) / ((evalTree (4 * wc.w - 1) wc.c4).2 : ℚ)
    else if s = 16 * wc.w - 1 ∧ wc.d16 = 0 then
      ((evalTree (16 * wc.w - 1) wc.c16).1 : ℚ) / ((evalTree (16 * wc.w - 1) wc.c16).2 : ℚ)
    else capFn true s
  have hcap_ge1 : ∀ s ∈ P, 1 ≤ cap s := by
    intro s hs
    dsimp only [cap]
    split_ifs
    · exact evalTree_ge_one cert262147 (by norm_num)
    · exact evalTree_ge_one wc.c4 (by omega)
    · exact evalTree_ge_one wc.c16 (by omega)
    · exact capFn_ge_one true (le_trans (by norm_num) (hP_prop s hs).2.1)
  have hcap_chain : ∀ L : List ℕ, (hL : L ≠ []) → (∀ u ∈ L, u ∈ P) →
      (∀ i (hi : i + 1 < L.length), L[i] ∣ L[i + 1] + 1 ∧ 2 * L[i] ≤ L[i + 1] + 1) →
      ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤ cap (L[0]'(List.length_pos_of_ne_nil hL)) := by
    intro L hL hmem hstep
    dsimp only [cap]
    split_ifs with h2 h3 h4
    · have ht := chain_prod_le_treeCert hP_prop hP_no31 (fun q hq => hP_sqf q (Or.inl hq))
        cert262147 L hL hmem hstep (by rw [h2.1]; exact valid_cert262147)
      simpa [h2.1] using ht
    · have ht := chain_prod_le_treeCert hP_prop hP_no31 (fun q hq => hP_sqf q (Or.inl hq))
        wc.c4 L hL hmem hstep (by rw [h3]; exact hvc4)
      simpa [h3] using ht
    · have hvc16 : validTree (16 * wc.w - 1) wc.c16 = true := by simpa [h4.2] using hvd16
      have ht := chain_prod_le_treeCert hP_prop hP_no31 (fun q hq => hP_sqf q (Or.inl hq))
        wc.c16 L hL hmem hstep (by rw [h4.1]; exact hvc16)
      simpa [h4.1] using ht
    · exact chain_cap_standard_no31 hP_prop hP_no31 (fun q hq => hP_sqf q (Or.inl hq)) hL hmem hstep
  have hcap_base : ∀ s ∈ P, s ≠ 8191 → s ≠ 7933 → (∀ u ∈ S.erase 3967, ordCompl[2] (s + 1) ≠ u) →
      cap s = capFn true s := by
    intro s _ _ _ hnsin
    have hwE : wc.w ∈ S.erase 3967 := Finset.mem_erase.mpr ⟨hw_ne, by rw [hSeq]; simp⟩
    have hzE : z0 ∈ S.erase 3967 := Finset.mem_erase.mpr ⟨hz0_ne, by rw [hSeq]; simp⟩
    have hns4 : s ≠ 4 * wc.w - 1 := by
      intro h; apply hnsin wc.w hwE
      have hwodd : wc.w % 2 = 1 := prime_odd_mod2 (hS_prime wc.w (Finset.mem_erase.mp hwE).2).1 (by omega)
      exact ordCompl_two_eq (k := 2) hwodd (by omega)
    have hns16 : s ≠ 16 * wc.w - 1 := by
      intro h; apply hnsin wc.w hwE
      have hwodd : wc.w % 2 = 1 := prime_odd_mod2 (hS_prime wc.w (Finset.mem_erase.mp hwE).2).1 (by omega)
      exact ordCompl_two_eq (k := 4) hwodd (by omega)
    have hns262 : ¬ (s = 262147 ∧ use65 = true) := by
      rintro ⟨rfl, hu⟩
      apply hnsin z0 hzE
      rw [h65_eq hu]; exact ordCompl_two_eq (k := 2) (by decide) (by norm_num)
    dsimp only [cap]
    simp [hns262, hns4, hns16]
  refine packing_no31_custom h3967 hcard4 hS_prime hother hP_prop hP_no31 hP_div hP_uniq hP_sqf
    (cap := cap) (B607 := capFn true 19423) (Bm13 := capFn true 8191) (Bc1 := capFn true 7933)
    (Bbase := 1000404926 / 1000000000)
    (Bsingle := (if use65 then (100000404 / 100000000 : ℚ) else (100000032 / 100000000 : ℚ)) *
      (((evalW2 wc).1 : ℚ) / ((evalW2 wc).2 : ℚ)))
    (le_trans zero_le_one (capFn_ge_one true (by norm_num)))
    (le_trans zero_le_one (capFn_ge_one true (by norm_num)))
    (le_trans zero_le_one (capFn_ge_one true (by norm_num)))
    (by norm_num) (mul_nonneg (by cases use65 <;> norm_num) (by positivity))
    hcap_ge1 hcap_chain hcap_base
    (fun s hs hd607 => by
      have hne81 : s ≠ 8191 := fun h => by subst h; norm_num at hd607
      have hne79 : s ≠ 7933 := fun h => by subst h; norm_num at hd607
      have hnsin : ∀ u ∈ S.erase 3967, ordCompl[2] (s + 1) ≠ u := fun u hu heq => by
        have hu607 : 607 ∣ ordCompl[2] (s + 1) := odd_dvd_ordCompl (by decide) hd607
        rw [heq] at hu607
        have := (Nat.prime_dvd_prime_iff_eq prime_607 (hS_prime u (Finset.mem_erase.mp hu).2).1).mp hu607
        have := hother u hu; omega
      rw [hcap_base s hs hne81 hne79 hnsin]
      exact start_607_cap true (hP_prop s hs).1 (hP_prop s hs).2.1 (hP_prop s hs).2.2.1 hd607
        (hP_sqf 607 (Or.inr (Or.inr (Or.inr rfl))) s hs) (hodd31 s hs))
    (capFn_ge_one true (by norm_num))
    (fun _ => by
      dsimp only [cap]
      have hne4 : 8191 ≠ 4 * wc.w - 1 := by omega
      have hne16 : 8191 ≠ 16 * wc.w - 1 := by omega
      simp [hne4, hne16])
    (capFn_ge_one true (by norm_num))
    (fun _ => by
      dsimp only [cap]
      have hne4 : 7933 ≠ 4 * wc.w - 1 := by omega
      have hne16 : 7933 ≠ 16 * wc.w - 1 := by omega
      simp [hne4, hne16])
    (capFn_ge_one true (by norm_num)) h1_base_full
    (fun Fsingle hFsin => by
      have hE_eq : S.erase 3967 = {z0, wc.w} := erase_triple_eq hSeq hz0_ne hw_ne
      set Fz := Fsingle.filter (fun s => ordCompl[2] (s + 1) = z0)
      set Fw := Fsingle \ Fz
      have hsplit : Fsingle.prod cap = Fz.prod cap * Fw.prod cap := by
        rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
      have hFw_spec : ∀ s ∈ Fw, s ∈ P ∧ ordCompl[2] (s + 1) = wc.w := fun s hs => by
        have ⟨hsF, hsNz⟩ := Finset.mem_sdiff.mp hs
        obtain ⟨hsP, u, huE, hoc⟩ := hFsin s hsF
        rw [hE_eq, Finset.mem_insert, Finset.mem_singleton] at huE
        rcases huE with rfl | rfl
        · exact (hsNz (Finset.mem_filter.mpr ⟨hsF, hoc⟩)).elim
        · exact ⟨hsP, hoc⟩
      have hBz : Fz.prod cap ≤ (if use65 then (100000404 / 100000000 : ℚ) else (100000032 / 100000000 : ℚ)) := by
        cases h65 : use65
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hz2M : 2097153 ≤ z0 := hz0_ge h65
          have hcongr : Fz.prod cap = ∏ s ∈ Fz, ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
            refine Finset.prod_congr rfl (fun s hs => ?_)
            have ⟨hsF, hoc⟩ := Finset.mem_filter.mp hs
            have hne4 : s ≠ 4 * wc.w - 1 := fun h => by
              have hwodd : wc.w % 2 = 1 := prime_odd_mod2 (hS_prime wc.w (by rw [hSeq]; simp)).1 (by omega)
              rw [ordCompl_two_eq (k := 2) hwodd (by omega)] at hoc
              exact hzw_ne hoc.symm
            have hne16 : s ≠ 16 * wc.w - 1 := fun h => by
              have hwodd : wc.w % 2 = 1 := prime_odd_mod2 (hS_prime wc.w (by rw [hSeq]; simp)).1 (by omega)
              rw [ordCompl_two_eq (k := 4) hwodd (by omega)] at hoc
              exact hzw_ne hoc.symm
            dsimp only [cap]
            rw [if_neg (fun h => by rw [h65] at h; exact Bool.false_ne_true h.2),
                if_neg hne4, if_neg (fun h => hne16 h.1)]
            exact capFn_eq_std_of_ordCompl_ge15292 (by rw [hoc]; exact le_trans (by norm_num) hz2M)
          rw [hcongr]
          have hfac := factor4_fiber_bound (F := Fz) (z0 := 2 * z0) (by omega) (fun s hs => by
            have ⟨hsF, hoc⟩ := Finset.mem_filter.mp hs
            have hsI := hP_prop s (hFsin s hsF).1
            have h2s : 2 ∣ s + 1 := by
              obtain ⟨k, hk⟩ := hsI.1.odd_of_ne_two (ne_of_gt (lt_of_lt_of_le (by norm_num) hsI.2.1))
              exact ⟨k + 1, by linarith only [hk]⟩
            have he1 : 1 ≤ (s + 1).factorization 2 :=
              Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero s) h2s
            have hpow : s + 1 = 2 ^ (s + 1).factorization 2 * z0 := by
              have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2; rw [hoc] at this; exact this.symm
            obtain ⟨t, ht⟩ := even_exp_of_mod_three hsI.2.2.1 hz0_m3 hpow
            refine ⟨t - 1, ?_⟩
            rw [hpow, ht]; have hexp : t + t = 2 * (t - 1) + 2 := by clear hpow hoc; omega
            rw [hexp, pow_add, pow_mul]; norm_num; ring)
          refine hfac.trans ?_
          have hz0q : (2097153 : ℚ) ≤ (z0 : ℚ) := by exact_mod_cast hz2M
          push_cast; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        · simp only [↓reduceIte]
          have hz65 : z0 = 65537 := h65_eq h65
          refine fiber_65537_bound hP_prop (fun s hs => ⟨(hFsin s (Finset.mem_filter.mp hs).1).1,
            hz65 ▸ (Finset.mem_filter.mp hs).2⟩) cap
            (fun s _ hs262 => by dsimp only [cap]; rw [hs262, h65]; simp)
            (fun s hs hne262 => by
              have ⟨hsF, hoc⟩ := Finset.mem_filter.mp hs
              have hne4 : s ≠ 4 * wc.w - 1 := fun h => by
                have hwodd : wc.w % 2 = 1 := prime_odd_mod2 (hS_prime wc.w (by rw [hSeq]; simp)).1 (by omega)
                rw [ordCompl_two_eq (k := 2) hwodd (by omega)] at hoc
                exact hzw_ne hoc.symm
              have hne16 : s ≠ 16 * wc.w - 1 := fun h => by
                have hwodd : wc.w % 2 = 1 := prime_odd_mod2 (hS_prime wc.w (by rw [hSeq]; simp)).1 (by omega)
                rw [ordCompl_two_eq (k := 4) hwodd (by omega)] at hoc
                exact hzw_ne hoc.symm
              dsimp only [cap]
              rw [if_neg (fun h => hne262 h.1), if_neg hne4, if_neg (fun h => hne16 h.1)]
              exact capFn_eq_std_of_ordCompl_ge15292 (by rw [hoc, hz65]; norm_num))
            (fun s hs => le_trans zero_le_one (hcap_ge1 s (hFsin s (Finset.mem_filter.mp hs).1).1))
      have hBw : Fw.prod cap ≤ ((evalW2 wc).1 : ℚ) / ((evalW2 wc).2 : ℚ) := by
        refine wcert2_fiber_bound wc hvalW hw15 hw_m3 hP_prop hFw_spec cap
          (fun s hs hs4 => by
            have ⟨_, hoc⟩ := hFw_spec s hs
            have hne262 : ¬ (s = 262147 ∧ use65 = true) := by
              rintro ⟨rfl, hu⟩; rw [h65_eq hu] at hzw_ne
              have : ordCompl[2] (262147 + 1) = 65537 := ordCompl_two_eq (k := 2) (by decide) (by norm_num)
              omega
            dsimp only [cap]
            rw [if_neg hne262, if_pos hs4])
          (fun hd16 s hs hs16 => by
            have ⟨_, hoc⟩ := hFw_spec s hs
            have hne4 : s ≠ 4 * wc.w - 1 := by omega
            have hne262 : ¬ (s = 262147 ∧ use65 = true) := by
              rintro ⟨rfl, hu⟩; rw [h65_eq hu] at hzw_ne
              have : ordCompl[2] (262147 + 1) = 65537 := ordCompl_two_eq (k := 2) (by decide) (by norm_num)
              omega
            dsimp only [cap]
            rw [if_neg hne262, if_neg hne4, if_pos ⟨hs16, hd16⟩])
          (fun s hs hne4 hne16 => by
            have ⟨_, hoc⟩ := hFw_spec s hs
            have hne262 : ¬ (s = 262147 ∧ use65 = true) := by
              rintro ⟨rfl, hu⟩; rw [h65_eq hu] at hzw_ne
              have : ordCompl[2] (262147 + 1) = 65537 := ordCompl_two_eq (k := 2) (by decide) (by norm_num)
              omega
            dsimp only [cap]
            rw [if_neg hne262, if_neg hne4, if_neg (fun h => hne16 h.1)]
            exact capFn_eq_std_of_ordCompl_ge15292 (by rw [hoc]; exact hw15))
          (fun s hs => le_trans zero_le_one (hcap_ge1 s (hFw_spec s hs).1))
      rw [hsplit]
      have hnnW : 0 ≤ Fw.prod cap := Finset.prod_nonneg (fun s hs => le_trans zero_le_one (hcap_ge1 s (hFw_spec s hs).1))
      exact mul_le_mul hBz hBw hnnW (by cases use65 <;> norm_num))

private lemma h_base_no607 :
    (1 : ℚ) *
    (((1769282 / 1769280 : ℚ) * capFn true 8191) *
     (((131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)) *
      (capFn true 524287 * (3221225472 / 3221225468 : ℚ)))) *
    (capFn true 7933 *
     (capFn true 126943 * ((2031104 / 2031102 : ℚ) * (779943936 / 779943932 : ℚ)))) *
    (100000050 / 100000000 : ℚ) ≤ (1000347000 / 1000000000 : ℚ) := by
  have h2 := mul_le_mul h1_c2a h1_c2b (by simp [capFn]; positivity) (by norm_num)
  have h3 := (mul_le_mul_of_nonneg_left h1_c3b (by simp [capFn]; positivity)).trans h1_c3
  have h12 : (1 : ℚ) * (((1769282 / 1769280 : ℚ) * capFn true 8191) *
     (((131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)) *
      (capFn true 524287 * (3221225472 / 3221225468 : ℚ)))) ≤ (1000184544 / 1000000000 : ℚ) * (1000011000 / 1000000000 : ℚ) := by
    rw [one_mul]; exact h2
  have h123 := mul_le_mul h12 h3 (by simp [capFn]; positivity) (by norm_num)
  exact (mul_le_mul_of_nonneg_right h123 (by norm_num)).trans (by norm_num)

private lemma packing_no31_no607_std {S P : Finset ℕ}
    (h3967 : 3967 ∈ S) (hcard4 : S.card ≤ 4)
    (hS_prime : ∀ w ∈ S, w.Prime ∧ 3967 ≤ w)
    (hother : ∀ w ∈ S.erase 3967, 15292 ≤ w)
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 2224 ≤ p ∧ p % 3 = 1 ∧ p ≠ 3967)
    (hP_no31 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 223 ≤ r)
    (hP_no607 : ∀ p ∈ P, ¬ 607 ∣ p + 1)
    (hP_div : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      r ∈ P ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r ∈ S)
    (hP_uniq : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂)
    (hP_sqf : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1)
    {Bsingle : ℚ} (hBsingle_nn : 0 ≤ Bsingle)
    (hBsingle_cond : ∀ Fsingle : Finset ℕ,
      (∀ s ∈ Fsingle, s ∈ P ∧ ∃ w ∈ S.erase 3967, ordCompl[2] (s + 1) = w) →
      ∏ s ∈ Fsingle, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ Bsingle) :
    ∏ p ∈ P, ((p : ℚ) + 1) / p ≤ (1000347000 / 1000000000 : ℚ) * Bsingle := by
  refine packing_no31_custom h3967 hcard4 hS_prime hother hP_prop hP_no31 hP_div hP_uniq hP_sqf
    (cap := capFn true) (B607 := 1) (Bm13 := capFn true 8191) (Bc1 := capFn true 7933)
    (Bbase := 1000347000 / 1000000000) (Bsingle := Bsingle)
    (by norm_num)
    (le_trans zero_le_one (capFn_ge_one true (by norm_num)))
    (le_trans zero_le_one (capFn_ge_one true (by norm_num)))
    (by norm_num) hBsingle_nn
    (fun s hs => capFn_ge_one true (le_trans (by norm_num) (hP_prop s hs).2.1))
    (fun L hL hmem hstep => chain_cap_standard_no31 hP_prop hP_no31 (fun q hq => hP_sqf q (Or.inl hq)) hL hmem hstep)
    (fun _ _ _ _ _ => rfl)
    (fun s hs hd607 => (hP_no607 s hs hd607).elim)
    le_rfl
    (fun _ => le_rfl) (capFn_ge_one true (by norm_num))
    (fun _ => le_rfl) (capFn_ge_one true (by norm_num))
    h_base_no607
    (fun Fsingle hFsin => by
      have hcongr : Fsingle.prod (capFn true) = ∏ s ∈ Fsingle, ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
        refine Finset.prod_congr rfl (fun s hs => ?_)
        obtain ⟨_, w, hwE, hoc⟩ := hFsin s hs
        exact capFn_eq_std_of_ordCompl_ge15292 (hoc ▸ hother w hwE)
      rw [hcongr]; exact hBsingle_cond Fsingle hFsin)

private lemma packing_no31_wcert_variant {S P : Finset ℕ} {z0 : ℕ} (wc : WCert) (mode : ℕ)
    (h3967 : 3967 ∈ S) (hSeq : S = {3967, z0, wc.w})
    (hS_prime : ∀ u ∈ S, u.Prime ∧ 3967 ≤ u)
    (hother : ∀ u ∈ S.erase 3967, 15292 ≤ u)
    (hz0_ne : z0 ≠ 3967) (hw_ne : wc.w ≠ 3967) (hzw_ne : z0 ≠ wc.w)
    (hz0_m3 : z0 % 3 = 2) (hw_m3 : wc.w % 3 = 1)
    (hvalW : validW wc = true) (hz0_ge : 2097153 ≤ z0)
    (hmode0 : mode = 0 → ∀ p ∈ P, ¬ 607 ∣ p + 1)
    (hmode1 : mode = 1 → 16381 ∉ P)
    (hmode2 : mode = 2 → 19423 ∉ P)
    (hmode_le : mode ≤ 2)
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 2224 ≤ p ∧ p % 3 = 1 ∧ p ≠ 3967)
    (hP_no31 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 223 ≤ r)
    (hP_div : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      r ∈ P ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r ∈ S)
    (hP_uniq : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂)
    (hP_sqf : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1) :
    ∏ p ∈ P, ((p : ℚ) + 1) / p ≤
      (if mode = 0 then (1000347000 / 1000000000 : ℚ)
       else if mode = 1 then (1000351300 / 1000000000 : ℚ)
       else (1000354500 / 1000000000 : ℚ)) *
      ((100000032 / 100000000 : ℚ) * (((evalW wc).1 : ℚ) / ((evalW wc).2 : ℚ))) := by
  classical
  have hodd31 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 31 ≤ r :=
    fun p hp r hrp hr2 hd => le_trans (by norm_num) (hP_no31 p hp r hrp hr2 hd)
  have hcard4 : S.card ≤ 4 := by
    rw [hSeq]
    exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
  have hw15 : 15292 ≤ wc.w := hother wc.w (Finset.mem_erase.mpr ⟨hw_ne, by rw [hSeq]; simp⟩)
  have hvalidW_split := hvalW
  simp only [validW, Bool.and_eq_true] at hvalidW_split
  obtain ⟨⟨hvc2, hvd8⟩, _⟩ := hvalidW_split
  let cap : ℕ → ℚ := fun s =>
    if s = 8191 ∧ mode = 1 then (8192 / 8191 : ℚ) * (262112 / 262110 : ℚ)
    else if s = 2 * wc.w - 1 then
      ((evalTree (2 * wc.w - 1) wc.c2).1 : ℚ) / ((evalTree (2 * wc.w - 1) wc.c2).2 : ℚ)
    else if s = 8 * wc.w - 1 ∧ wc.d8 = 0 then
      ((evalTree (8 * wc.w - 1) wc.c8).1 : ℚ) / ((evalTree (8 * wc.w - 1) wc.c8).2 : ℚ)
    else capFn true s
  have hcap_ge1 : ∀ s ∈ P, 1 ≤ cap s := by
    intro s hs
    dsimp only [cap]
    split_ifs
    · norm_num
    · exact evalTree_ge_one wc.c2 (by omega)
    · exact evalTree_ge_one wc.c8 (by omega)
    · exact capFn_ge_one true (le_trans (by norm_num) (hP_prop s hs).2.1)
  have hcap_chain : ∀ L : List ℕ, (hL : L ≠ []) → (∀ u ∈ L, u ∈ P) →
      (∀ i (hi : i + 1 < L.length), L[i] ∣ L[i + 1] + 1 ∧ 2 * L[i] ≤ L[i + 1] + 1) →
      ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤ cap (L[0]'(List.length_pos_of_ne_nil hL)) := by
    intro L hL hmem hstep
    dsimp only [cap]
    split_ifs with h1 h3 h4
    · exact chain_cap_8191_no16 hP_prop hP_no31 (fun q hq => hP_sqf q (Or.inl hq)) (hmode1 h1.2) hL h1.1 hmem hstep
    · have ht := chain_prod_le_treeCert hP_prop hP_no31 (fun q hq => hP_sqf q (Or.inl hq))
        wc.c2 L hL hmem hstep (by rw [h3]; exact hvc2)
      simpa [h3] using ht
    · have hvc8 : validTree (8 * wc.w - 1) wc.c8 = true := by simpa [h4.2] using hvd8
      have ht := chain_prod_le_treeCert hP_prop hP_no31 (fun q hq => hP_sqf q (Or.inl hq))
        wc.c8 L hL hmem hstep (by rw [h4.1]; exact hvc8)
      simpa [h4.1] using ht
    · exact chain_cap_standard_no31 hP_prop hP_no31 (fun q hq => hP_sqf q (Or.inl hq)) hL hmem hstep
  have hcap_base : ∀ s ∈ P, s ≠ 8191 → s ≠ 7933 → (∀ u ∈ S.erase 3967, ordCompl[2] (s + 1) ≠ u) →
      cap s = capFn true s := by
    intro s _ hne81 _ hnsin
    have hwE : wc.w ∈ S.erase 3967 := Finset.mem_erase.mpr ⟨hw_ne, by rw [hSeq]; simp⟩
    have hns2 : s ≠ 2 * wc.w - 1 := by
      intro h; apply hnsin wc.w hwE
      have hwodd : wc.w % 2 = 1 := prime_odd_mod2 (hS_prime wc.w (Finset.mem_erase.mp hwE).2).1 (by omega)
      exact ordCompl_two_eq (k := 1) hwodd (by omega)
    have hns8 : s ≠ 8 * wc.w - 1 := by
      intro h; apply hnsin wc.w hwE
      have hwodd : wc.w % 2 = 1 := prime_odd_mod2 (hS_prime wc.w (Finset.mem_erase.mp hwE).2).1 (by omega)
      exact ordCompl_two_eq (k := 3) hwodd (by omega)
    dsimp only [cap]
    simp [hne81, hns2, hns8]
  refine packing_no31_custom h3967 hcard4 hS_prime hother hP_prop hP_no31 hP_div hP_uniq hP_sqf
    (cap := cap)
    (B607 := if mode = 0 then (1 : ℚ) else if mode = 1 then capFn true 19423 else (270722 / 270720 : ℚ))
    (Bm13 := if mode = 1 then (8192 / 8191 : ℚ) * (262112 / 262110 : ℚ) else capFn true 8191)
    (Bc1 := capFn true 7933)
    (Bbase := if mode = 0 then (1000347000 / 1000000000 : ℚ)
      else if mode = 1 then (1000351300 / 1000000000 : ℚ)
      else (1000354500 / 1000000000 : ℚ))
    (Bsingle := (100000032 / 100000000 : ℚ) * (((evalW wc).1 : ℚ) / ((evalW wc).2 : ℚ)))
    (by interval_cases mode <;> simp [capFn] <;> positivity)
    (by interval_cases mode <;> simp [capFn] <;> positivity)
    (le_trans zero_le_one (capFn_ge_one true (by norm_num)))
    (by interval_cases mode <;> norm_num)
    (mul_nonneg (by norm_num) (by positivity))
    hcap_ge1 hcap_chain hcap_base
    (fun s hs hd607 => by
      have hne81 : s ≠ 8191 := fun h => by subst h; norm_num at hd607
      have hne79 : s ≠ 7933 := fun h => by subst h; norm_num at hd607
      have hnsin : ∀ u ∈ S.erase 3967, ordCompl[2] (s + 1) ≠ u := fun u hu heq => by
        have hu607 : 607 ∣ ordCompl[2] (s + 1) := odd_dvd_ordCompl (by decide) hd607
        rw [heq] at hu607
        have := (Nat.prime_dvd_prime_iff_eq prime_607 (hS_prime u (Finset.mem_erase.mp hu).2).1).mp hu607
        have := hother u hu; omega
      rw [hcap_base s hs hne81 hne79 hnsin]
      interval_cases mode
      · exact (hmode0 rfl s hs hd607).elim
      · simp only [Nat.one_ne_zero, ↓reduceIte]
        exact start_607_cap true (hP_prop s hs).1 (hP_prop s hs).2.1 (hP_prop s hs).2.2.1 hd607
          (hP_sqf 607 (Or.inr (Or.inr (Or.inr rfl))) s hs) (hodd31 s hs)
      · simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
        have hne19 : s ≠ 19423 := fun h => hmode2 rfl (h ▸ hs)
        have hge := start_607_ne19423_no31 (hP_prop s hs).1 (hP_prop s hs).2.1 (hP_prop s hs).2.2.1 hd607
          (hP_sqf 607 (Or.inr (Or.inr (Or.inr rfl))) s hs) (hP_no31 s hs) hne19
        by_cases h524 : s = 524287
        · rw [h524]; simp [capFn]; norm_num
        · rw [capFn_eq_std true (by omega) (by omega) hne19 (by omega) (by omega) (by omega) h524]
          have hsq : (270721 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hge
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
    (by interval_cases mode <;> simp [capFn] <;> norm_num)
    (fun _ => by
      dsimp only [cap]
      have hne2 : 8191 ≠ 2 * wc.w - 1 := by omega
      have hne8 : 8191 ≠ 8 * wc.w - 1 := by omega
      interval_cases mode <;> simp [hne2, hne8])
    (by interval_cases mode <;> simp [capFn] <;> norm_num)
    (fun _ => by
      dsimp only [cap]
      have hne2 : 7933 ≠ 2 * wc.w - 1 := by omega
      have hne8 : 7933 ≠ 8 * wc.w - 1 := by omega
      simp [hne2, hne8])
    (capFn_ge_one true (by norm_num))
    (by
      interval_cases mode
      · simpa using h_base_no607
      · simpa using h1_base_no16381
      · simpa using h1_base_no19423)
    (fun Fsingle hFsin => by
      have hE_eq : S.erase 3967 = {z0, wc.w} := erase_triple_eq hSeq hz0_ne hw_ne
      set Fz := Fsingle.filter (fun s => ordCompl[2] (s + 1) = z0)
      set Fw := Fsingle \ Fz
      have hsplit : Fsingle.prod cap = Fz.prod cap * Fw.prod cap := by
        rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
      have hFw_spec : ∀ s ∈ Fw, s ∈ P ∧ ordCompl[2] (s + 1) = wc.w := fun s hs => by
        have ⟨hsF, hsNz⟩ := Finset.mem_sdiff.mp hs
        obtain ⟨hsP, u, huE, hoc⟩ := hFsin s hsF
        rw [hE_eq, Finset.mem_insert, Finset.mem_singleton] at huE
        rcases huE with rfl | rfl
        · exact (hsNz (Finset.mem_filter.mpr ⟨hsF, hoc⟩)).elim
        · exact ⟨hsP, hoc⟩
      have hBz : Fz.prod cap ≤ (100000032 / 100000000 : ℚ) := by
        have hcongr : Fz.prod cap = ∏ s ∈ Fz, ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
          refine Finset.prod_congr rfl (fun s hs => ?_)
          have ⟨hsF, hoc⟩ := Finset.mem_filter.mp hs
          have hne81 : s ≠ 8191 := fun h => by rw [h, ordCompl_two_eq (m := 8191 + 1) (k := 13) (r := 1) (by decide) (by norm_num)] at hoc; omega
          have hne2 : s ≠ 2 * wc.w - 1 := fun h => by
            have hwodd : wc.w % 2 = 1 := prime_odd_mod2 (hS_prime wc.w (by rw [hSeq]; simp)).1 (by omega)
            rw [ordCompl_two_eq (k := 1) hwodd (by omega)] at hoc; exact hzw_ne hoc.symm
          have hne8 : s ≠ 8 * wc.w - 1 := fun h => by
            have hwodd : wc.w % 2 = 1 := prime_odd_mod2 (hS_prime wc.w (by rw [hSeq]; simp)).1 (by omega)
            rw [ordCompl_two_eq (k := 3) hwodd (by omega)] at hoc; exact hzw_ne hoc.symm
          dsimp only [cap]
          rw [if_neg (fun h => hne81 h.1), if_neg hne2, if_neg (fun h => hne8 h.1)]
          exact capFn_eq_std_of_ordCompl_ge15292 (by rw [hoc]; exact le_trans (by norm_num) hz0_ge)
        rw [hcongr]
        have hfac := factor4_fiber_bound (F := Fz) (z0 := 2 * z0) (by omega) (fun s hs => by
          have ⟨hsF, hoc⟩ := Finset.mem_filter.mp hs
          have hsI := hP_prop s (hFsin s hsF).1
          have h2s : 2 ∣ s + 1 := by
            obtain ⟨k, hk⟩ := hsI.1.odd_of_ne_two (ne_of_gt (lt_of_lt_of_le (by norm_num) hsI.2.1))
            exact ⟨k + 1, by linarith only [hk]⟩
          have he1 : 1 ≤ (s + 1).factorization 2 :=
            Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero s) h2s
          have hpow : s + 1 = 2 ^ (s + 1).factorization 2 * z0 := by
            have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2; rw [hoc] at this; exact this.symm
          obtain ⟨t, ht⟩ := even_exp_of_mod_three hsI.2.2.1 hz0_m3 hpow
          refine ⟨t - 1, ?_⟩; rw [hpow, ht]
          have hexp : t + t = 2 * (t - 1) + 2 := by clear hpow hoc; omega
          rw [hexp, pow_add, pow_mul]; norm_num; ring)
        refine hfac.trans ?_
        have hz0q : (2097153 : ℚ) ≤ (z0 : ℚ) := by exact_mod_cast hz0_ge
        push_cast; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have hBw : Fw.prod cap ≤ ((evalW wc).1 : ℚ) / ((evalW wc).2 : ℚ) := by
        refine wcert_fiber_bound wc hvalW hw15 hw_m3 hP_prop hFw_spec cap
          (fun s hs hs2 => by
            have hne81 : s ≠ 8191 := by omega
            dsimp only [cap]; rw [if_neg (fun h => hne81 h.1), if_pos hs2])
          (fun hd8 s hs hs8 => by
            have hne81 : s ≠ 8191 := by omega
            have hne2 : s ≠ 2 * wc.w - 1 := by omega
            dsimp only [cap]; rw [if_neg (fun h => hne81 h.1), if_neg hne2, if_pos ⟨hs8, hd8⟩])
          (fun s hs hne2 hne8 => by
            have ⟨_, hoc⟩ := hFw_spec s hs
            have hne81 : s ≠ 8191 := fun h => by rw [h, ordCompl_two_eq (m := 8191 + 1) (k := 13) (r := 1) (by decide) (by norm_num)] at hoc; omega
            dsimp only [cap]; rw [if_neg (fun h => hne81 h.1), if_neg hne2, if_neg (fun h => hne8 h.1)]
            exact capFn_eq_std_of_ordCompl_ge15292 (by rw [hoc]; exact hw15))
          (fun s hs => le_trans zero_le_one (hcap_ge1 s (hFw_spec s hs).1))
      rw [hsplit]
      have hnnW : 0 ≤ Fw.prod cap := Finset.prod_nonneg (fun s hs => le_trans zero_le_one (hcap_ge1 s (hFw_spec s hs).1))
      exact mul_le_mul hBz hBw hnnW (by norm_num))

/- ### 17. Forest split at unique `31`-supplier `q0` & `7933 ≤ p` floor -/

private lemma min_P_ge_7933 {S P : Finset ℕ}
    (hS_prime : ∀ u ∈ S, u.Prime ∧ 3967 ≤ u)
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 2224 ≤ p ∧ p % 3 = 1 ∧ p ≠ 3967)
    (hP_odd31 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 31 ≤ r)
    (hP_div : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      r ∈ P ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r ∈ S)
    (hP_sqf : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1) :
    ∀ p ∈ P, 7933 ≤ p := by
  intro p0 hp0
  by_contra hlt0
  have hne : P.Nonempty := ⟨p0, hp0⟩
  set p := P.min' hne
  have hpP : p ∈ P := Finset.min'_mem P hne
  have hp_le : p ≤ p0 := Finset.min'_le P p0 hp0
  have hp_lt : p < 7933 := lt_of_le_of_lt hp_le (lt_of_not_ge hlt0)
  have hpI := hP_prop p hpP
  have hnoP : ∀ r ∈ P, ¬ r ∣ p + 1 := by
    intro r hrP hrd
    have hrge : p ≤ r := Finset.min'_le P r hrP
    have h2 : 2 * r ≤ p + 1 := two_mul_le_succ_of_dvd (hP_prop r hrP).1 (le_trans (by norm_num) (hP_prop r hrP).2.1)
      hpI.1 (le_trans (by norm_num) hpI.2.1) hrd
    have := hpI.2.1; omega
  have hnoS : ∀ r ∈ S, ¬ r ∣ p + 1 := by
    intro r hrS hrd
    have hrI := hS_prime r hrS
    have h2 : 2 * r ≤ p + 1 := two_mul_le_succ_of_dvd hrI.1 (le_trans (by norm_num) hrI.2)
      hpI.1 (le_trans (by norm_num) hpI.2.1) hrd
    omega
  have hpair : ∀ r₁ r₂ : ℕ, r₁.Prime → r₂.Prime → r₁ ≠ 2 → r₂ ≠ 2 → r₁ ≠ r₂ →
      r₁ ∣ p + 1 → r₂ ∣ p + 1 → False := by
    intro r₁ r₂ hr₁ hr₂ h12 h22 hne12 hd1 hd2
    have hge1 := hP_odd31 p hpP r₁ hr₁ h12 hd1
    have hge2 := hP_odd31 p hpP r₂ hr₂ h22 hd2
    have hbig : 223 ≤ r₁ ∨ 223 ≤ r₂ := by
      rcases hP_div p hpP r₁ hr₁ h12 hd1 with hP1 | rfl | rfl | rfl | hS1
      · exact (hnoP r₁ hP1 hd1).elim
      · rcases hP_div p hpP r₂ hr₂ h22 hd2 with hP2 | rfl | rfl | rfl | hS2
        · exact (hnoP r₂ hP2 hd2).elim
        · exact (hne12 rfl).elim
        · exact Or.inr le_rfl
        · exact Or.inr (by norm_num)
        · exact (hnoS r₂ hS2 hd2).elim
      · exact Or.inl le_rfl
      · exact Or.inl (by norm_num)
      · exact (hnoS r₁ hS1 hd1).elim
    have h2prod := two_mul_three_primes_le hpI.1 (le_trans (by norm_num) hpI.2.1)
      hr₁ (by omega) hr₂ h22 hne12.symm hd1 hd2
    rcases hbig with hb1 | hb2
    · have : 2 * 223 * 31 ≤ 2 * r₁ * r₂ := by nlinarith
      omega
    · have : 2 * 31 * 223 ≤ 2 * r₁ * r₂ := by nlinarith
      omega
  set m := ordCompl[2] (p + 1)
  have hm_odd : m % 2 = 1 := by
    have hnd : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero p)
    omega
  by_cases hm1 : m = 1
  · have hcases := mersenne_cases hpI.1 (le_trans (by norm_num) hpI.2.1) hpI.2.2.1 (by omega) hm1
    rcases hcases with h1 | h2 | ⟨j, hj⟩
    · omega
    · omega
    · have hpow : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by decide)
      have : 2 * 1 * 2 ^ 30 ≤ p + 1 := by rw [hj]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hpow)
      omega
  · have hm2 : 2 ≤ m := Nat.lt_of_le_of_ne (Nat.ordCompl_pos 2 (Nat.succ_ne_zero p)) (Ne.symm hm1)
    obtain ⟨r, hr_def⟩ : ∃ r, r = m.minFac := ⟨_, rfl⟩
    have hrp : r.Prime := hr_def ▸ Nat.minFac_prime (by omega)
    have hrm : r ∣ m := hr_def ▸ Nat.minFac_dvd m
    have hr2 : r ≠ 2 := by intro h2; rw [h2] at hrm; omega
    have hrd : r ∣ p + 1 := dvd_trans hrm (Nat.ordCompl_dvd (p + 1) 2)
    have hr3 : 3 ≤ r := le_trans (by norm_num) (hP_odd31 p hpP r hrp hr2 hrd)
    have hm_eq : m = r := by
      by_contra hne_mr
      obtain ⟨r', hr'p, hr'2, hr'ne, hr'd⟩ := exists_other_odd_prime hrp hr3 hrd (by
        rcases hP_div p hpP r hrp hr2 hrd with hP' | rfl | rfl | rfl | hS'
        · exact (hnoP r hP' hrd).elim
        · exact hP_sqf 31 (Or.inr (Or.inl rfl)) p hpP
        · exact hP_sqf 223 (Or.inr (Or.inr (Or.inl rfl))) p hpP
        · exact hP_sqf 607 (Or.inr (Or.inr (Or.inr rfl))) p hpP
        · exact (hnoS r hS' hrd).elim) hne_mr
      exact hpair r r' hrp hr'p hr2 hr'2 hr'ne.symm hrd hr'd
    rcases hP_div p hpP r hrp hr2 hrd with hP' | rfl | rfl | rfl | hS'
    · exact (hnoP r hP' hrd).elim
    · obtain ⟨t, ht⟩ := odd_pow_mul_ge hpI.2.2.1 (by norm_num : 31 % 3 = 1) hm_eq
      rcases lt_or_ge t 4 with hlt | hge
      · interval_cases t <;> (norm_num at ht; try omega)
      · have hpow : 512 ≤ 2 ^ (2 * t + 1) := le_trans (by decide) (Nat.pow_le_pow_right (by decide) (show 9 ≤ 2 * t + 1 by omega))
        have := Nat.mul_le_mul_right 31 hpow; omega
    · obtain ⟨t, ht⟩ := odd_pow_mul_ge hpI.2.2.1 (by norm_num : 223 % 3 = 1) hm_eq
      rcases lt_or_ge t 3 with hlt | hge
      · interval_cases t
        · norm_num at ht; omega
        · norm_num at ht; omega
        · norm_num at ht
          have : ¬ (7135 : ℕ).Prime := not_prime_of_isCompWit (d := 5) (by decide)
          exact this (by rw [show 7135 = p by omega]; exact hpI.1)
      · have hpow : 128 ≤ 2 ^ (2 * t + 1) := le_trans (by decide) (Nat.pow_le_pow_right (by decide) (show 7 ≤ 2 * t + 1 by omega))
        have := Nat.mul_le_mul_right 223 hpow; omega
    · obtain ⟨t, ht⟩ := odd_pow_mul_ge hpI.2.2.1 (by norm_num : 607 % 3 = 1) hm_eq
      rcases lt_or_ge t 2 with hlt | hge
      · interval_cases t
        · norm_num at ht; omega
        · norm_num at ht
          have : ¬ (4855 : ℕ).Prime := not_prime_of_isCompWit (d := 5) (by decide)
          exact this (by rw [show 4855 = p by omega]; exact hpI.1)
      · have hpow : 32 ≤ 2 ^ (2 * t + 1) := le_trans (by decide) (Nat.pow_le_pow_right (by decide) (show 5 ≤ 2 * t + 1 by omega))
        have := Nat.mul_le_mul_right 607 hpow; omega
    · exact (hnoS r hS' hrd).elim

private lemma mod2_eq_one_of_not_dvd {m : ℕ} (h : ¬ 2 ∣ m) : m % 2 = 1 := by omega

private lemma q0_ge_245953_of_ne63487_no607 {S P : Finset ℕ} {q0 : ℕ}
    (hS_prime : ∀ u ∈ S, u.Prime ∧ 3967 ≤ u)
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 2224 ≤ p ∧ p % 3 = 1 ∧ p ≠ 3967)
    (hP_ge7933 : ∀ p ∈ P, 7933 ≤ p)
    (hP_div : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      r ∈ P ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r ∈ S)
    (hP_sqf : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1)
    (hq0P : q0 ∈ P) (hd31 : 31 ∣ q0 + 1) (hne63 : q0 ≠ 63487) (hno607 : ¬ 607 ∣ q0 + 1) :
    245953 ≤ q0 := by
  have hqI := hP_prop q0 hq0P
  by_cases hoc : ordCompl[2] (q0 + 1) = 31
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hqI.2.2.1 (by norm_num : 31 % 3 = 1) hoc
    rcases lt_or_ge t 6 with hlt | hge
    · interval_cases t
      · norm_num at ht; omega
      · norm_num at ht; omega
      · norm_num at ht; omega
      · norm_num at ht; exact (hqI.2.2.2 (by omega)).elim
      · norm_num at ht
        have : ¬ (15871 : ℕ).Prime := not_prime_of_isCompWit (d := 59) (by decide)
        exact (this (by rw [show 15871 = q0 by omega]; exact hqI.1)).elim
      · norm_num at ht; exact (hne63 (by omega)).elim
    · have hpow : 8192 ≤ 2 ^ (2 * t + 1) := le_trans (by decide) (Nat.pow_le_pow_right (by decide) (show 13 ≤ 2 * t + 1 by omega))
      have := Nat.mul_le_mul_right 31 hpow; omega
  · obtain ⟨r, hrp, hr2, hrne, hrd⟩ := exists_other_odd_prime prime_31 (by norm_num) hd31
      (hP_sqf 31 (Or.inr (Or.inl rfl)) q0 hq0P) hoc
    rcases hP_div q0 hq0P r hrp hr2 hrd with hrP | rfl | rfl | rfl | hrS
    · have hr79 := hP_ge7933 r hrP
      have h2 := two_mul_three_primes_le hqI.1 (le_trans (by norm_num) hqI.2.1) prime_31 (by norm_num) hrp hr2 hrne hd31 hrd
      have : 2 * 31 * 7933 ≤ 2 * 31 * r := Nat.mul_le_mul_left (2 * 31) hr79
      omega
    · exact (hrne rfl).elim
    · -- r = 223: 31 * 223 = 6913 divides q0 + 1
      have h6913 : 6913 ∣ q0 + 1 := (by decide : Nat.Coprime 31 223).mul_dvd_of_dvd_of_dvd hd31 hrd
      by_cases hoc2 : ordCompl[2] (q0 + 1) = 6913
      · obtain ⟨t, ht⟩ := odd_pow_mul_ge hqI.2.2.1 (by norm_num : 6913 % 3 = 1) hoc2
        rcases lt_or_ge t 3 with hlt | hge
        · interval_cases t
          · norm_num at ht
            have : ¬ (13825 : ℕ).Prime := not_prime_of_isCompWit (d := 5) (by decide)
            exact (this (by rw [show 13825 = q0 by omega]; exact hqI.1)).elim
          · norm_num at ht
            have : ¬ (55303 : ℕ).Prime := not_prime_of_isCompWit (d := 29) (by decide)
            exact (this (by rw [show 55303 = q0 by omega]; exact hqI.1)).elim
          · norm_num at ht
            have : ¬ (221215 : ℕ).Prime := not_prime_of_isCompWit (d := 5) (by decide)
            exact (this (by rw [show 221215 = q0 by omega]; exact hqI.1)).elim
        · have hpow : 128 ≤ 2 ^ (2 * t + 1) := le_trans (by decide) (Nat.pow_le_pow_right (by decide) (show 7 ≤ 2 * t + 1 by omega))
          have := Nat.mul_le_mul_right 6913 hpow; omega
      · obtain ⟨oc, hoc_eq⟩ : ∃ oc, oc = ordCompl[2] (q0 + 1) := ⟨_, rfl⟩
        have hdiv_oc : 6913 ∣ oc := hoc_eq ▸ odd_dvd_ordCompl (by decide) h6913
        obtain ⟨k, hk⟩ := hdiv_oc
        have hk2 : 2 ≤ k := by
          rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · have hoc_pos : 0 < oc := hoc_eq ▸ Nat.ordCompl_pos 2 (Nat.succ_ne_zero q0)
            rw [hk] at hoc_pos; norm_num at hoc_pos
          · by_contra hlt
            have hk1 : k = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (lt_of_not_ge hlt)) hkpos
            rw [hk1, mul_one] at hk; exact hoc2 (hoc_eq ▸ hk)
        obtain ⟨r', hr'_def⟩ : ∃ r', r' = k.minFac := ⟨_, rfl⟩
        have hr'p : r'.Prime := hr'_def ▸ Nat.minFac_prime (ne_of_gt (lt_of_lt_of_le (by norm_num) hk2))
        have hr'k : r' ∣ k := hr'_def ▸ Nat.minFac_dvd k
        have hr'oc : r' ∣ oc := dvd_trans hr'k (hk ▸ dvd_mul_left k 6913)
        have hnd2 : ¬ 2 ∣ oc := hoc_eq ▸ Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero q0)
        have hr'2 : r' ≠ 2 := fun h2 => hnd2 (h2 ▸ hr'oc)
        have hoc_dvd : oc ∣ q0 + 1 := hoc_eq ▸ Nat.ordCompl_dvd (q0 + 1) 2
        have hr'd : r' ∣ q0 + 1 := dvd_trans hr'oc hoc_dvd
        have hr'31 : r' ≠ 31 := by
          intro h31; rw [h31] at hr'k
          have h961 : 31 ^ 2 ∣ oc := by
            rw [hk]; obtain ⟨m, hm⟩ := hr'k; exact ⟨223 * m, by rw [hm]; ring⟩
          exact hP_sqf 31 (Or.inr (Or.inl rfl)) q0 hq0P (dvd_trans h961 hoc_dvd)
        have hr'223 : r' ≠ 223 := by
          intro h223; rw [h223] at hr'k
          have hsq : 223 ^ 2 ∣ oc := by
            rw [hk]; obtain ⟨m, hm⟩ := hr'k; exact ⟨31 * m, by rw [hm]; ring⟩
          exact hP_sqf 223 (Or.inr (Or.inr (Or.inl rfl))) q0 hq0P (dvd_trans hsq hoc_dvd)
        have hr'ge : 3967 ≤ r' := by
          rcases hP_div q0 hq0P r' hr'p hr'2 hr'd with hP' | rfl | rfl | rfl | hS'
          · exact le_trans (by norm_num) (hP_ge7933 r' hP')
          · exact (hr'31 rfl).elim
          · exact (hr'223 rfl).elim
          · exact (hno607 hr'd).elim
          · exact (hS_prime r' hS').2
        have h2q : 2 ∣ q0 + 1 := by
          obtain ⟨j, hj⟩ := hqI.1.odd_of_ne_two (ne_of_gt (lt_of_lt_of_le (by norm_num) hqI.2.1))
          exact ⟨j + 1, by linarith only [hj]⟩
        have hoc_ge : 6913 * 3967 ≤ oc := by
          rw [hk]; exact Nat.mul_le_mul_left 6913 (le_trans hr'ge (Nat.le_of_dvd (lt_of_lt_of_le (by norm_num) hk2) hr'k))
        have h2oc : 2 * oc ≤ q0 + 1 := by
          have hcop : Nat.Coprime 2 oc := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (mod2_eq_one_of_not_dvd hnd2))
          exact Nat.le_of_dvd (Nat.succ_pos q0) (hcop.mul_dvd_of_dvd_of_dvd h2q hoc_dvd)
        have hbig : 2 * (6913 * 3967) ≤ q0 + 1 := le_trans (Nat.mul_le_mul_left 2 hoc_ge) h2oc
        exact Nat.le_of_lt_succ (lt_of_lt_of_le (by norm_num) hbig)
    · exact (hno607 hrd).elim
    · have hr39 := (hS_prime r hrS).2
      have h2 := two_mul_three_primes_le hqI.1 (le_trans (by norm_num) hqI.2.1) prime_31 (by norm_num) hrp hr2 hrne hd31 hrd
      have : 2 * 31 * 3967 ≤ 2 * 31 * r := Nat.mul_le_mul_left (2 * 31) hr39
      omega

private lemma q0_ge_602143_of_dvd607_ne37633 {q0 : ℕ}
    (hq_p : q0.Prime) (hq_lo : 2224 ≤ q0) (hq_m3 : q0 % 3 = 1)
    (hd31 : 31 ∣ q0 + 1) (hd607 : 607 ∣ q0 + 1)
    (hodd31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q0 + 1 → 31 ≤ r)
    (hne37 : q0 ≠ 37633) :
    602143 ≤ q0 := by
  have h18817 : 18817 ∣ q0 + 1 := (by decide : Nat.Coprime 31 607).mul_dvd_of_dvd_of_dvd hd31 hd607
  by_cases hoc : ordCompl[2] (q0 + 1) = 18817
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hq_m3 (by norm_num : 18817 % 3 = 1) hoc
    rcases lt_or_ge t 2 with hlt | hge
    · interval_cases t
      · norm_num at ht; exact (hne37 (by omega)).elim
      · norm_num at ht
        have : ¬ (150535 : ℕ).Prime := not_prime_of_isCompWit (d := 5) (by decide)
        exact (this (by rw [show 150535 = q0 by omega]; exact hq_p)).elim
    · have hpow : 32 ≤ 2 ^ (2 * t + 1) := le_trans (by decide) (Nat.pow_le_pow_right (by decide) (show 5 ≤ 2 * t + 1 by omega))
      have := Nat.mul_le_mul_right 18817 hpow; omega
  · obtain ⟨oc, hoc_eq⟩ : ∃ oc, oc = ordCompl[2] (q0 + 1) := ⟨_, rfl⟩
    have hdiv_oc : 18817 ∣ oc := hoc_eq ▸ odd_dvd_ordCompl (by decide) h18817
    obtain ⟨k, hk⟩ := hdiv_oc
    have hnd2 : ¬ 2 ∣ oc := hoc_eq ▸ Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero q0)
    have hnd2k : ¬ 2 ∣ k := fun h2 => hnd2 (hk ▸ dvd_mul_of_dvd_right h2 18817)
    have hk_odd : k % 2 = 1 := mod2_eq_one_of_not_dvd hnd2k
    have hk3 : 3 ≤ k := by
      rcases lt_or_ge k 3 with hlt | hge
      · interval_cases k
        · norm_num at hk_odd
        · rw [mul_one] at hk; exact (hoc (hoc_eq ▸ hk)).elim
        · norm_num at hk_odd
      · exact hge
    set r := k.minFac
    have hrp : r.Prime := Nat.minFac_prime (ne_of_gt (lt_of_lt_of_le (by norm_num) hk3))
    have hrk : r ∣ k := Nat.minFac_dvd k
    have hroc : r ∣ oc := dvd_trans hrk (hk ▸ dvd_mul_left k 18817)
    have hr2 : r ≠ 2 := fun h2 => hnd2k (h2 ▸ hrk)
    have hoc_dvd : oc ∣ q0 + 1 := hoc_eq ▸ Nat.ordCompl_dvd (q0 + 1) 2
    have hr31 := hodd31 r hrp hr2 (dvd_trans hroc hoc_dvd)
    have hk31 : 31 ≤ k := le_trans hr31 (Nat.le_of_dvd (lt_of_lt_of_le (by norm_num) hk3) hrk)
    have h2q : 2 ∣ q0 + 1 := by
      obtain ⟨j, hj⟩ := hq_p.odd_of_ne_two (ne_of_gt (lt_of_lt_of_le (by norm_num) hq_lo))
      exact ⟨j + 1, by linarith only [hj]⟩
    have h2oc : 2 * oc ≤ q0 + 1 := by
      have hcop : Nat.Coprime 2 oc := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (mod2_eq_one_of_not_dvd hnd2))
      exact Nat.le_of_dvd (Nat.succ_pos q0) (hcop.mul_dvd_of_dvd_of_dvd h2q hoc_dvd)
    have hoc_ge : 18817 * 31 ≤ oc := by rw [hk]; exact Nat.mul_le_mul_left 18817 hk31
    have hbig : 2 * (18817 * 31) ≤ q0 + 1 := le_trans (Nat.mul_le_mul_left 2 hoc_ge) h2oc
    exact Nat.le_of_lt_succ (lt_of_lt_of_le (by norm_num) hbig)

private lemma child_lb_37633_no31 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 37633 ∣ c + 1) (hsqf : ¬ 37633 ^ 2 ∣ c + 1)
    (hodd223 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r) :
    4817023 ≤ c := by
  have hp37 : Nat.Prime 37633 := by norm_num
  by_cases hoc : ordCompl[2] (c + 1) = 37633
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases lt_or_ge t 3 with hlt | ht3
    · interval_cases t
      · norm_num at ht
        exact (not_prime_of_mul (a := 5) (b := 15053) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
      · norm_num at ht
        exact (not_prime_of_mul (a := 7) (b := 43009) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
      · norm_num at ht
        exact (not_prime_of_mul (a := 5) (b := 240851) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
      have hm := Nat.mul_le_mul_right 37633 h128
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime hp37 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 hp37 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr223 := hodd223 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 37633) hr223
    linarith only [h2qr, hm]

private lemma split_at_q0 {S P : Finset ℕ} {q0 : ℕ}
    (hS_prime : ∀ u ∈ S, u.Prime ∧ 3967 ≤ u)
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 2224 ≤ p ∧ p % 3 = 1 ∧ p ≠ 3967)
    (hP_odd31 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 31 ≤ r)
    (hP_uniq31 : ∀ p ∈ P, 31 ∣ p + 1 → p = q0)
    (hP_div : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      r ∈ P ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r ∈ S)
    (hP_uniq : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂)
    (hP_sqf : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1)
    (hq0P : q0 ∈ P) (hd31 : 31 ∣ q0 + 1) :
    ∃ (L : List ℕ) (P' : Finset ℕ),
      P' = P \ L.toFinset ∧ P' ⊆ P ∧ L.toFinset ⊆ P ∧
      (∀ p ∈ P', p.Prime ∧ 2224 ≤ p ∧ p % 3 = 1 ∧ p ≠ 3967) ∧
      (∀ p ∈ P', ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 223 ≤ r) ∧
      (∀ p ∈ P', ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
        r ∈ P' ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r ∈ S) ∧
      (∀ q : ℕ, (q ∈ P' ∨ q = 31 ∨ q = 223 ∨ q = 607) →
        ∀ p₁ ∈ P', ∀ p₂ ∈ P', q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂) ∧
      (∀ q : ℕ, (q ∈ P' ∨ q = 31 ∨ q = 223 ∨ q = 607) →
        ∀ p ∈ P', ¬ q ^ 2 ∣ p + 1) ∧
      ∏ p ∈ P, ((p : ℚ) + 1) / p =
        (∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p) * (∏ p ∈ P', ((p : ℚ) + 1) / p) ∧
      (607 ∣ q0 + 1 →
        ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤ (37634 / 37633 : ℚ) * (4817024 / 4817022 : ℚ) ∧
        ∀ p ∈ P', ¬ 607 ∣ p + 1) ∧
      (¬ 607 ∣ q0 + 1 → q0 ≠ 63487 →
        ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤ (245954 / 245952 : ℚ)) ∧
      (q0 = 63487 →
        ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤ (63488 / 63487 : ℚ) * (28315202 / 28315200 : ℚ)) := by
  classical
  have hP_prime : ∀ p ∈ P, p.Prime ∧ 3 ≤ p := fun p hp => ⟨(hP_prop p hp).1, le_trans (by norm_num) (hP_prop p hp).2.1⟩
  have hP_ge7933 := min_P_ge_7933 hS_prime hP_prop hP_odd31 hP_div hP_sqf
  set L := buildChain P P.card q0
  obtain ⟨hL, hhead, hmemL, hstepL, hlastL⟩ :=
    buildChain_spec P hP_prime P.card q0 hq0P (Finset.card_filter_le _ _)
  set P' := P \ L.toFinset
  have hL_sub : L.toFinset ⊆ P := fun y hy => hmemL y (List.mem_toFinset.mp hy)
  have hP'_sub : P' ⊆ P := Finset.sdiff_subset
  have hq0_in_L : q0 ∈ L.toFinset := List.mem_toFinset.mpr (hhead ▸ List.getElem_mem (List.length_pos_of_ne_nil hL))
  have hP'_prop : ∀ p ∈ P', p.Prime ∧ 2224 ≤ p ∧ p % 3 = 1 ∧ p ≠ 3967 := fun p hp => hP_prop p (hP'_sub hp)
  have hP'_no31 : ∀ p ∈ P', ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 223 ≤ r := by
    intro p hp r hrp hr2 hrd
    have hpP := hP'_sub hp
    have hpne : p ≠ q0 := fun h => (Finset.mem_sdiff.mp hp).2 (h ▸ hq0_in_L)
    have hr31 := hP_odd31 p hpP r hrp hr2 hrd
    rcases hP_div p hpP r hrp hr2 hrd with hP' | rfl | rfl | rfl | hS'
    · exact le_trans (by norm_num) (hP_prop r hP').2.1
    · exact (hpne (hP_uniq31 p hpP hrd)).elim
    · exact le_rfl
    · norm_num
    · exact le_trans (by norm_num) (hS_prime r hS').2
  have hP'_div : ∀ p ∈ P', ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      r ∈ P' ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r ∈ S := by
    intro p hp r hrp hr2 hrd
    have hpP := hP'_sub hp
    rcases hP_div p hpP r hrp hr2 hrd with hrP | h31 | h223 | h607 | hrS
    · left
      refine Finset.mem_sdiff.mpr ⟨hrP, fun hrL => ?_⟩
      obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp hrL)
      by_cases hlt : i + 1 < L.length
      · have hstep := (hstepL i hlt).1
        rw [hi_eq] at hstep
        have hp_eq := hP_uniq r (Or.inl hrP) p hpP (L[i + 1]'hlt) (hmemL _ (List.getElem_mem hlt)) hrd hstep
        exact (Finset.mem_sdiff.mp hp).2 (hp_eq ▸ List.mem_toFinset.mpr (List.getElem_mem hlt))
      · have hlast_eq : L.getLast hL = r := by
          rw [List.getLast_eq_getElem]
          have : L.length - 1 = i := by omega
          simpa [this] using hi_eq
        exact hlastL p hpP (hlast_eq ▸ hrd)
    · exact Or.inr (Or.inl h31)
    · exact Or.inr (Or.inr (Or.inl h223))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h607)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hrS)))
  have hP'_uniq : ∀ q : ℕ, (q ∈ P' ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p₁ ∈ P', ∀ p₂ ∈ P', q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂ := fun q hq p₁ hp₁ p₂ hp₂ hd₁ hd₂ =>
    hP_uniq q (hq.elim (fun h => Or.inl (hP'_sub h)) Or.inr) p₁ (hP'_sub hp₁) p₂ (hP'_sub hp₂) hd₁ hd₂
  have hP'_sqf : ∀ q : ℕ, (q ∈ P' ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p ∈ P', ¬ q ^ 2 ∣ p + 1 := fun q hq p hp =>
    hP_sqf q (hq.elim (fun h => Or.inl (hP'_sub h)) Or.inr) p (hP'_sub hp)
  have hprod_split : ∏ p ∈ P, ((p : ℚ) + 1) / p =
      (∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p) * (∏ p ∈ P', ((p : ℚ) + 1) / p) := by
    have hunion : L.toFinset ∪ P' = P := by rw [Finset.union_comm]; exact Finset.sdiff_union_of_subset hL_sub
    have hdisj : Disjoint L.toFinset P' := Finset.disjoint_sdiff
    rw [← hunion, Finset.prod_union hdisj]
  have hL_ge3 : ∀ y ∈ L, 3 ≤ y := fun y hy => (hP_prime y (hmemL y hy)).2
  have hL_dbl : ∀ i (hi : i + 1 < L.length), 2 * L[i] ≤ L[i + 1] + 1 := fun i hi => (hstepL i hi).2
  have hL_no31_tail : ∀ (i : ℕ) (hi : i < L.length), 0 < i →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ L[i]'hi + 1 → 223 ≤ r := by
    intro i hi hipos r hrp hr2 hrd
    have hlt := chain_strictMono hL_ge3 hL_dbl 0 i (List.length_pos_of_ne_nil hL) hi hipos
    rw [hhead] at hlt
    have hne : L[i]'hi ≠ q0 := ne_of_gt hlt
    have hmem := hmemL _ (List.getElem_mem hi)
    rcases hP_div _ hmem r hrp hr2 hrd with hP' | rfl | rfl | rfl | hS'
    · exact le_trans (by norm_num) (hP_prop r hP').2.1
    · exact (hne (hP_uniq31 _ hmem hrd)).elim
    · exact le_rfl
    · norm_num
    · exact le_trans (by norm_num) (hS_prime r hS').2
  have hcase607 : 607 ∣ q0 + 1 →
      ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤ (37634 / 37633 : ℚ) * (4817024 / 4817022 : ℚ) ∧
      ∀ p ∈ P', ¬ 607 ∣ p + 1 := by
    intro hd607
    refine ⟨?_, fun p hp hd => ?_⟩
    · by_cases h37 : q0 = 37633
      · have href := chain_prod_le_refined (L := L) hL (c_lb := 4817023) (by norm_num) hL_ge3 hL_dbl (fun hlen => by
          have hcP := hmemL _ (List.getElem_mem hlen)
          have hcI := hP_prop _ hcP
          have hstep0 : 37633 ∣ (L[1]'hlen) + 1 := by
            rw [← h37, ← hhead]; exact (hstepL 0 hlen).1
          exact child_lb_37633_no31 hcI.1 (le_trans (by norm_num) hcI.2.1) hcI.2.2.1 hstep0
            (hP_sqf 37633 (Or.inl (h37 ▸ hq0P)) _ hcP) (hL_no31_tail 1 hlen (by decide)))
        rw [hhead, h37] at href
        exact href.trans (by norm_num)
      · have hqge := q0_ge_602143_of_dvd607_ne37633 (hP_prop q0 hq0P).1 (hP_prop q0 hq0P).2.1
          (hP_prop q0 hq0P).2.2.1 hd31 hd607 (hP_odd31 q0 hq0P) h37
        have hcp := chain_prod_le hL hL_ge3 hL_dbl
        rw [hhead] at hcp
        have hqq : (602143 : ℚ) ≤ (q0 : ℚ) := by exact_mod_cast hqge
        have h1 : ((q0 : ℚ) + 1) / ((q0 : ℚ) - 1) ≤ (602144 / 602142 : ℚ) := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        exact (hcp.trans h1).trans (by norm_num)
    · have hp_eq := hP_uniq 607 (Or.inr (Or.inr (Or.inr rfl))) p (hP'_sub hp) q0 hq0P hd hd607
      exact (Finset.mem_sdiff.mp hp).2 (hp_eq ▸ hq0_in_L)
  have hcase_ne63 : ¬ 607 ∣ q0 + 1 → q0 ≠ 63487 →
      ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤ (245954 / 245952 : ℚ) := by
    intro hno607 hne63
    have hqge := q0_ge_245953_of_ne63487_no607 hS_prime hP_prop hP_ge7933 hP_div hP_sqf hq0P hd31 hne63 hno607
    have hcp := chain_prod_le hL hL_ge3 hL_dbl
    rw [hhead] at hcp
    have hqq : (245953 : ℚ) ≤ (q0 : ℚ) := by exact_mod_cast hqge
    have h1 : ((q0 : ℚ) + 1) / ((q0 : ℚ) - 1) ≤ (245954 / 245952 : ℚ) := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    exact hcp.trans h1
  have hcase_63 : q0 = 63487 →
      ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤ (63488 / 63487 : ℚ) * (28315202 / 28315200 : ℚ) := by
    intro h63
    have href := chain_prod_le_refined (L := L) hL (c_lb := 28315201) (by norm_num) hL_ge3 hL_dbl (fun hlen => by
      have hcP := hmemL _ (List.getElem_mem hlen)
      have hcI := hP_prop _ hcP
      have hstep0 : 63487 ∣ (L[1]'hlen) + 1 := by
        rw [← h63, ← hhead]; exact (hstepL 0 hlen).1
      exact child_lb_63487_no31 hcI.1 (le_trans (by norm_num) hcI.2.1) hcI.2.2.1 hstep0
        (hP_sqf 63487 (Or.inl (h63 ▸ hq0P)) _ hcP) (hL_no31_tail 1 hlen (by decide)))
    rw [hhead, h63] at href
    exact href.trans (by norm_num)
  exact ⟨L, P', rfl, hP'_sub, hL_sub, hP'_prop, hP'_no31, hP'_div, hP'_uniq, hP'_sqf,
    hprod_split, hcase607, hcase_ne63, hcase_63⟩

/- ### 18. Pure `Finset ℕ` elimination and narrowing lemmas (zero `padicValNat`/`factorization`) -/

private lemma elim_card4_pure {S P' : Finset ℕ} {cQ0 : ℚ} (no607 : Bool)
    (h3967S : 3967 ∈ S) (hcard4 : S.card = 4)
    (hS_prime : ∀ u ∈ S, u.Prime ∧ 3967 ≤ u)
    (hother : ∀ u ∈ S.erase 3967, 15292 ≤ u)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hP'_prop : ∀ p ∈ P', p.Prime ∧ 2224 ≤ p ∧ p % 3 = 1 ∧ p ≠ 3967)
    (hP'_no31 : ∀ p ∈ P', ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 223 ≤ r)
    (hP'_no607 : no607 = true → ∀ p ∈ P', ¬ 607 ∣ p + 1)
    (hP'_div : ∀ p ∈ P', ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      r ∈ P' ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r ∈ S)
    (hP'_uniq : ∀ q : ℕ, (q ∈ P' ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p₁ ∈ P', ∀ p₂ ∈ P', q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂)
    (hP'_sqf : ∀ q : ℕ, (q ∈ P' ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p ∈ P', ¬ q ^ 2 ∣ p + 1)
    (hcQ0_le : cQ0 ≤ if no607 then (37634 / 37633 : ℚ) * (4817024 / 4817022 : ℚ)
      else (63488 / 63487 : ℚ) * (28315202 / 28315200 : ℚ))
    (hlo : (4196191 / 4194304 : ℚ) / (100000002 / 100000000 : ℚ) ≤ cQ0 * ∏ p ∈ P', ((p : ℚ) + 1) / p) :
    False := by
  have hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz => by have := (hS_prime z hz).2; omega
  have hBsin : ∀ Fsingle : Finset ℕ, (∀ s ∈ Fsingle, s ∈ P' ∧ ∃ u ∈ S.erase 3967, ordCompl[2] (s + 1) = u) →
      ∏ s ∈ Fsingle, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (100002805 / 100000000 : ℚ) := fun Fsingle hFsin => by
    refine (single_S_fiber_bound hS_prime hP'_prop hFsin
      (fBound := fun w => if w % 3 = 2 then (3 * (w : ℚ)) / (3 * (w : ℚ) - 2)
        else (3 * (w : ℚ)) / (3 * (w : ℚ) - 4))
      (fun w _ => ⟨fun hm2 => Or.inl (by simp [hm2]), fun hm1 => by simp [show w % 3 ≠ 2 by omega]⟩)).trans ?_
    exact single_S_card4_bound h3967S hcard4 hadm hprod
  have hP'_nn : (0 : ℚ) ≤ ∏ p ∈ P', ((p : ℚ) + 1) / p := Finset.prod_nonneg (fun p hp => by
    have hp0 : (0 : ℚ) < (p : ℚ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) (hP'_prop p hp).2.1
    exact div_nonneg (by linarith) hp0.le)
  cases h6 : no607
  · rw [h6] at hcQ0_le; simp only [Bool.false_eq_true, ↓reduceIte] at hcQ0_le
    have hup := packing_no31_std h3967S (by omega) hS_prime hother hP'_prop hP'_no31 hP'_div hP'_uniq hP'_sqf
      (Bsingle := 100002805 / 100000000) (by norm_num) hBsin
    have hcontra := hlo.trans (mul_le_mul hcQ0_le hup hP'_nn (by norm_num))
    norm_num at hcontra
  · rw [h6] at hcQ0_le; simp only [↓reduceIte] at hcQ0_le
    have hup := packing_no31_no607_std h3967S (by omega) hS_prime hother hP'_prop hP'_no31 (hP'_no607 h6)
      hP'_div hP'_uniq hP'_sqf (Bsingle := 100002805 / 100000000) (by norm_num) hBsin
    have hcontra := hlo.trans (mul_le_mul hcQ0_le hup hP'_nn (by norm_num))
    norm_num at hcontra

private lemma elim_card2_pure {S P' : Finset ℕ} {z0 : ℕ} {cQ0 : ℚ} (no607 : Bool)
    (h3967S : 3967 ∈ S) (hSeq : S = {3967, z0}) (hz39 : z0 ≠ 3967)
    (hz0m3 : z0 % 3 = 2) (hz65 : 65537 ≤ z0)
    (hS_prime : ∀ u ∈ S, u.Prime ∧ 3967 ≤ u)
    (hother : ∀ u ∈ S.erase 3967, 15292 ≤ u)
    (hP'_prop : ∀ p ∈ P', p.Prime ∧ 2224 ≤ p ∧ p % 3 = 1 ∧ p ≠ 3967)
    (hP'_no31 : ∀ p ∈ P', ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 223 ≤ r)
    (hP'_no607 : no607 = true → ∀ p ∈ P', ¬ 607 ∣ p + 1)
    (hP'_div : ∀ p ∈ P', ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      r ∈ P' ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r ∈ S)
    (hP'_uniq : ∀ q : ℕ, (q ∈ P' ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p₁ ∈ P', ∀ p₂ ∈ P', q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂)
    (hP'_sqf : ∀ q : ℕ, (q ∈ P' ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p ∈ P', ¬ q ^ 2 ∣ p + 1)
    (hcQ0_le : cQ0 ≤ if no607 then (37634 / 37633 : ℚ) * (4817024 / 4817022 : ℚ)
      else (63488 / 63487 : ℚ) * (28315202 / 28315200 : ℚ))
    (hlo : (4196191 / 4194304 : ℚ) / (100000002 / 100000000 : ℚ) ≤ cQ0 * ∏ p ∈ P', ((p : ℚ) + 1) / p) :
    False := by
  have hcard4 : S.card ≤ 4 := by rw [hSeq, Finset.card_pair hz39.symm]; norm_num
  have hEr : S.erase 3967 = {z0} := by
    rw [hSeq, Finset.erase_insert (by simp [hz39.symm])]
  have hBsin : ∀ Fsingle : Finset ℕ, (∀ s ∈ Fsingle, s ∈ P' ∧ ∃ u ∈ S.erase 3967, ordCompl[2] (s + 1) = u) →
      ∏ s ∈ Fsingle, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (100002805 / 100000000 : ℚ) := fun Fsingle hFsin => by
    refine (single_S_fiber_bound hS_prime hP'_prop hFsin
      (fBound := fun w => if w % 3 = 2 then (3 * (w : ℚ)) / (3 * (w : ℚ) - 2)
        else (3 * (w : ℚ)) / (3 * (w : ℚ) - 4))
      (fun w _ => ⟨fun hm2 => Or.inl (by simp [hm2]), fun hm1 => by simp [show w % 3 ≠ 2 by omega]⟩)).trans ?_
    rw [hEr, Finset.prod_singleton, if_pos hz0m3]
    have hz65q : (65537 : ℚ) ≤ (z0 : ℚ) := by exact_mod_cast hz65
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hP'_nn : (0 : ℚ) ≤ ∏ p ∈ P', ((p : ℚ) + 1) / p := Finset.prod_nonneg (fun p hp => by
    have hp0 : (0 : ℚ) < (p : ℚ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) (hP'_prop p hp).2.1
    exact div_nonneg (by linarith) hp0.le)
  cases h6 : no607
  · rw [h6] at hcQ0_le; simp only [Bool.false_eq_true, ↓reduceIte] at hcQ0_le
    have hup := packing_no31_std h3967S hcard4 hS_prime hother hP'_prop hP'_no31 hP'_div hP'_uniq hP'_sqf
      (Bsingle := 100002805 / 100000000) (by norm_num) hBsin
    have hcontra := hlo.trans (mul_le_mul hcQ0_le hup hP'_nn (by norm_num))
    norm_num at hcontra
  · rw [h6] at hcQ0_le; simp only [↓reduceIte] at hcQ0_le
    have hup := packing_no31_no607_std h3967S hcard4 hS_prime hother hP'_prop hP'_no31 (hP'_no607 h6)
      hP'_div hP'_uniq hP'_sqf (Bsingle := 100002805 / 100000000) (by norm_num) hBsin
    have hcontra := hlo.trans (mul_le_mul hcQ0_le hup hP'_nn (by norm_num))
    norm_num at hcontra

private lemma elim_ferm_two_pure {S P' : Finset ℕ} {q₁ q₂ s : ℕ} {cQ0 : ℚ} (no607 : Bool)
    (h3967S : 3967 ∈ S) (hcard3 : S.card = 3)
    (hS_prime : ∀ u ∈ S, u.Prime ∧ 3967 ≤ u)
    (hother : ∀ u ∈ S.erase 3967, 15292 ≤ u)
    (hP'_prop : ∀ p ∈ P', p.Prime ∧ 2224 ≤ p ∧ p % 3 = 1 ∧ p ≠ 3967)
    (hP'_no31 : ∀ p ∈ P', ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 223 ≤ r)
    (hP'_no607 : no607 = true → ∀ p ∈ P', ¬ 607 ∣ p + 1)
    (hP'_div : ∀ p ∈ P', ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      r ∈ P' ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r ∈ S)
    (hP'_uniq : ∀ q : ℕ, (q ∈ P' ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p₁ ∈ P', ∀ p₂ ∈ P', q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂)
    (hP'_sqf : ∀ q : ℕ, (q ∈ P' ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p ∈ P', ¬ q ^ 2 ∣ p + 1)
    (hcQ0_le : cQ0 ≤ if no607 then (37634 / 37633 : ℚ) * (4817024 / 4817022 : ℚ)
      else (63488 / 63487 : ℚ) * (28315202 / 28315200 : ℚ))
    (hlo : (4196191 / 4194304 : ℚ) / (100000002 / 100000000 : ℚ) ≤ cQ0 * ∏ p ∈ P', ((p : ℚ) + 1) / p)
    (hs6 : 6 ≤ s)
    (hq1S : q₁ ∈ S) (hq1m3 : q₁ % 3 = 2) (hq1F : q₁ ∣ Nat.fermatNumber s)
    (hq2S : q₂ ∈ S) (hq2m3 : q₂ % 3 = 2) (hq2F : q₂ ∣ Nat.fermatNumber s) :
    q₁ = q₂ := by
  by_contra hne
  have h1_39 : q₁ ≠ 3967 := by omega
  have h2_39 : q₂ ≠ 3967 := by omega
  have hSeq : S = {3967, q₁, q₂} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset h3967S (Finset.insert_subset hq1S (Finset.singleton_subset_iff.mpr hq2S)))
    (by rw [Finset.card_insert_of_notMem (by simp [h1_39.symm, h2_39.symm]), Finset.card_pair hne]; omega)).symm
  have hE_eq : S.erase 3967 = {q₁, q₂} := erase_triple_eq hSeq h1_39 h2_39
  have hferm_bound : ∀ u ∈ S.erase 3967, ∀ F : Finset ℕ,
      (∀ t ∈ F, t ∈ P' ∧ ordCompl[2] (t + 1) = u) →
      ∏ t ∈ F, ((t : ℚ) + 1) / ((t : ℚ) - 1) ≤ (3 * 50000 : ℚ) / (3 * 50000 - 2) := by
    intro u hu F hF
    have ⟨hum3, huF⟩ : u % 3 = 2 ∧ u ∣ Nat.fermatNumber s := by
      rw [hE_eq, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact ⟨hq1m3, hq1F⟩
      · exact ⟨hq2m3, hq2F⟩
    have hup : u.Prime := (hS_prime u (Finset.mem_erase.mp hu).2).1
    have hu15 : 15292 ≤ u := hother u hu
    rcases le_or_gt 50000 u with hge50 | hlt50
    · have hfac := factor4_fiber_bound (F := F) (z0 := 2 * u) (by omega) (fun t ht => by
        have ⟨htP, hoc⟩ := hF t ht
        have htI := hP'_prop t htP
        have h2t : 2 ∣ t + 1 := by
          obtain ⟨k, hk⟩ := htI.1.odd_of_ne_two (ne_of_gt (lt_of_lt_of_le (by norm_num) htI.2.1))
          exact ⟨k + 1, by linarith only [hk]⟩
        have he1 : 1 ≤ (t + 1).factorization 2 :=
          Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero t) h2t
        have hpow : t + 1 = 2 ^ (t + 1).factorization 2 * u := by
          have := Nat.ordProj_mul_ordCompl_eq_self (t + 1) 2; rw [hoc] at this; exact this.symm
        obtain ⟨k, hk⟩ := even_exp_of_mod_three htI.2.2.1 hum3 hpow
        refine ⟨k - 1, ?_⟩; rw [hpow, hk]
        have hexp : k + k = 2 * (k - 1) + 2 := by clear hpow hoc; omega
        rw [hexp, pow_add, pow_mul]; norm_num; ring)
      refine hfac.trans ?_
      have huq : (50000 : ℚ) ≤ (u : ℚ) := by exact_mod_cast hge50
      push_cast; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    · obtain ⟨b, hb⟩ := Nat.fermat_primeFactors_one_lt s u (by omega) hup huF
      have hu256 : u % 256 = 1 := by
        have h256 : 256 ∣ 2 ^ (s + 2) := by
          have : 2 ^ 8 ∣ 2 ^ (s + 2) := Nat.pow_dvd_pow 2 (by omega)
          simpa using this
        obtain ⟨m, hm⟩ := h256
        have h1 : u = 256 * (b * m) + 1 := by rw [hb, hm]; ring
        rw [h1]; omega
      have hne23297 : u ≠ 23297 := by
        intro h23; rw [h23] at huF hb
        rcases eq_or_lt_of_le hs6 with rfl | hs7
        · have hmod := Nat.dvd_iff_mod_eq_zero.mp huF
          have hpow : pow2SqMod 6 23297 = 13949 := by decide
          rw [pow2SqMod_eq] at hpow
          have hadd : (2 ^ 2 ^ 6 + 1) % 23297 = 13950 := by rw [Nat.add_mod, hpow]
          rw [Nat.fermatNumber, hadd] at hmod; exact absurd hmod (by decide)
        · have h512 : 512 ∣ 2 ^ (s + 2) := by
            have : 2 ^ 9 ∣ 2 ^ (s + 2) := Nat.pow_dvd_pow 2 (by omega)
            simpa using this
          obtain ⟨m, hm⟩ := h512
          have h1 : 23297 = 512 * (b * m) + 1 := by rw [hb, hm]; ring
          omega
      have hcomp := not_prime_4z_of_ferm_lt_50000 hup hu15 hlt50 hum3 hu256 hne23297
      refine (single_S_fiber_missing_4w hup (by omega) hum3 hcomp hP'_prop hF).trans ?_
      have huq : (15292 : ℚ) ≤ (u : ℚ) := by exact_mod_cast hu15
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hBsin : ∀ Fsingle : Finset ℕ, (∀ s ∈ Fsingle, s ∈ P' ∧ ∃ u ∈ S.erase 3967, ordCompl[2] (s + 1) = u) →
      ∏ t ∈ Fsingle, ((t : ℚ) + 1) / ((t : ℚ) - 1) ≤
        ((3 * 50000 : ℚ) / (3 * 50000 - 2)) * ((3 * 50000 : ℚ) / (3 * 50000 - 2)) := fun Fsingle hFsin => by
    set F1 := Fsingle.filter (fun t => ordCompl[2] (t + 1) = q₁)
    set F2 := Fsingle \ F1
    have hsplit : ∏ t ∈ Fsingle, ((t : ℚ) + 1) / ((t : ℚ) - 1) =
        (∏ t ∈ F1, ((t : ℚ) + 1) / ((t : ℚ) - 1)) * (∏ t ∈ F2, ((t : ℚ) + 1) / ((t : ℚ) - 1)) := by
      rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    rw [hsplit]
    have hB1 := hferm_bound q₁ (Finset.mem_erase.mpr ⟨h1_39, hq1S⟩) F1
      (fun t ht => ⟨(hFsin t (Finset.mem_filter.mp ht).1).1, (Finset.mem_filter.mp ht).2⟩)
    have hB2 := hferm_bound q₂ (Finset.mem_erase.mpr ⟨h2_39, hq2S⟩) F2 (fun t ht => by
      have ⟨htF, htN1⟩ := Finset.mem_sdiff.mp ht
      obtain ⟨htP, u, huE, hoc⟩ := hFsin t htF
      rw [hE_eq, Finset.mem_insert, Finset.mem_singleton] at huE
      rcases huE with rfl | rfl
      · exact (htN1 (Finset.mem_filter.mpr ⟨htF, hoc⟩)).elim
      · exact ⟨htP, hoc⟩)
    have hnn2 : (0 : ℚ) ≤ ∏ t ∈ F2, ((t : ℚ) + 1) / ((t : ℚ) - 1) := Finset.prod_nonneg (fun t ht => by
      have htq : (2224 : ℚ) ≤ (t : ℚ) := by exact_mod_cast (hP'_prop t (hFsin t (Finset.sdiff_subset ht)).1).2.1
      have ht1 : (0 : ℚ) < (t : ℚ) - 1 := by linarith only [htq]
      exact div_nonneg (by linarith only [htq]) ht1.le)
    exact mul_le_mul hB1 hB2 hnn2 (by norm_num)
  have hP'_nn : (0 : ℚ) ≤ ∏ p ∈ P', ((p : ℚ) + 1) / p := Finset.prod_nonneg (fun p hp => by
    have hp0 : (0 : ℚ) < (p : ℚ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) (hP'_prop p hp).2.1
    exact div_nonneg (by linarith) hp0.le)
  cases h6 : no607
  · rw [h6] at hcQ0_le; simp only [Bool.false_eq_true, ↓reduceIte] at hcQ0_le
    have hup := packing_no31_std h3967S (by omega) hS_prime hother hP'_prop hP'_no31 hP'_div hP'_uniq hP'_sqf
      (Bsingle := ((3 * 50000 : ℚ) / (3 * 50000 - 2)) * ((3 * 50000 : ℚ) / (3 * 50000 - 2))) (by norm_num) hBsin
    have hcontra := hlo.trans (mul_le_mul hcQ0_le hup hP'_nn (by norm_num))
    norm_num at hcontra
  · rw [h6] at hcQ0_le; simp only [↓reduceIte] at hcQ0_le
    have hup := packing_no31_no607_std h3967S (by omega) hS_prime hother hP'_prop hP'_no31 (hP'_no607 h6)
      hP'_div hP'_uniq hP'_sqf
      (Bsingle := ((3 * 50000 : ℚ) / (3 * 50000 - 2)) * ((3 * 50000 : ℚ) / (3 * 50000 - 2))) (by norm_num) hBsin
    have hcontra := hlo.trans (mul_le_mul hcQ0_le hup hP'_nn (by norm_num))
    norm_num at hcontra

private lemma fermat_z0_ge_2M_of_ferm_uniq {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (ha_pos : 0 < padicValNat 2 n) (h64 : 64 ∣ padicValNat 2 n)
    (hmod2 : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n → q ∈ S)
    (hferm_uniq : ∀ q₁ q₂ : ℕ, q₁ ∈ S → q₁ % 3 = 2 → q₁ ∣ Nat.fermatNumber (padicValNat 2 (padicValNat 2 n)) →
      q₂ ∈ S → q₂ % 3 = 2 → q₂ ∣ Nat.fermatNumber (padicValNat 2 (padicValNat 2 n)) → q₁ = q₂) :
    ∃ z0 ∈ S, z0 % 3 = 2 ∧ 2097153 ≤ z0 ∧ z0 ∣ 2 ^ padicValNat 2 n + 1 ∧
      padicValNat 2 n % 4096 ≠ 2048 ∧ padicValNat 2 n % 8192 ≠ 4096 := by
  set a := padicValNat 2 n
  obtain ⟨s, hs_def⟩ : ∃ s, s = padicValNat 2 a := ⟨_, rfl⟩
  have h2a : 2 ^ a + 1 ∣ 2 * n := unitary_two_pow_add_one_dvd h ha_pos
  set u := ordCompl[2] a
  have ha_eq : a = 2 ^ s * u := by
    have hmul := Nat.ordProj_mul_ordCompl_eq_self a 2
    change 2 ^ a.factorization 2 * u = a at hmul
    rw [Nat.factorization_def a Nat.prime_two, ← hs_def] at hmul
    exact hmul.symm
  have hu_odd : Odd u := Nat.odd_iff.mpr (by
    have hnd : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two ha_pos.ne'
    omega)
  have hs6 : 6 ≤ s := by
    have h64' : 2 ^ 6 ∣ a := by simpa using h64
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization ha_pos.ne').mp h64'
    rw [Nat.factorization_def a Nat.prime_two, ← hs_def] at hle; exact hle
  have hFs_dvd_2a : Nat.fermatNumber s ∣ 2 ^ a + 1 := fermat_dvd_two_pow_add_one hu_odd ha_eq
  have hFs_dvd_2n : Nat.fermatNumber s ∣ 2 * n := dvd_trans hFs_dvd_2a h2a
  have hmemS_of_F : ∀ q : ℕ, q.Prime → q % 3 = 2 → q ∣ Nat.fermatNumber s → q ∈ S := by
    intro q hqp hqm3 hqd
    have hq2 : q ≠ 2 := by intro h2; subst h2; have := fermat_odd s; have := Nat.dvd_iff_mod_eq_zero.mp hqd; omega
    have hq5 : q ≠ 5 := by intro h5; subst h5; have := fermat_mod5 s (by omega); have := Nat.dvd_iff_mod_eq_zero.mp hqd; omega
    have hqn : q ∣ n := by
      rcases hqp.dvd_mul.mp (dvd_trans hqd hFs_dvd_2n) with h2 | hn
      · exact (hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp h2)).elim
      · exact hn
    exact hmod2 q hqp hq2 hq5 hqm3 hqn
  obtain ⟨z0, hz0p, hz0m3, hz0_Fs⟩ := exists_prime_mod3_dvd (fermat_mod3 s (by omega))
  have hz0S : z0 ∈ S := hmemS_of_F z0 hz0p hz0m3 hz0_Fs
  have hfac_eq_z0 : ∀ q : ℕ, q.Prime → q % 3 = 2 → q ∣ Nat.fermatNumber s → q = z0 := fun q hqp hqm3 hqd =>
    hferm_uniq q z0 (hmemS_of_F q hqp hqm3 hqd) hqm3 (hs_def ▸ hqd) hz0S hz0m3 (hs_def ▸ hz0_Fs)
  have hz0_2a : z0 ∣ 2 ^ a + 1 := dvd_trans hz0_Fs hFs_dvd_2a
  have hs_ne11 : s ≠ 11 := by
    intro hs11; rw [hs11] at hfac_eq_z0
    have h1 := hfac_eq_z0 974849 (by norm_num) (by decide) (dvd_fermat_of_pow2SqMod (by decide) (by decide))
    have h2 := hfac_eq_z0 3560841906445833920513 prime_3560841906445833920513 (by decide)
      (dvd_fermat_of_pow2SqMod (by decide) (by decide))
    exact (by decide : (974849 : ℕ) ≠ 3560841906445833920513) (h1.trans h2.symm)
  have hs_ne12 : s ≠ 12 := by
    intro hs12; rw [hs12] at hfac_eq_z0
    have h1 := hfac_eq_z0 114689 (by norm_num) (by decide) (dvd_fermat_of_pow2SqMod (by decide) (by decide))
    have h2 := hfac_eq_z0 26017793 (by norm_num) (by decide) (dvd_fermat_of_pow2SqMod (by decide) (by decide))
    exact (by decide : (114689 : ℕ) ≠ 26017793) (h1.trans h2.symm)
  have ha_ne4096 : a % 4096 ≠ 2048 := by
    intro hmod; apply hs_ne11
    have h11 : 2 ^ 11 ∣ a := by clear hFs_dvd_2a hFs_dvd_2n hmemS_of_F hz0_Fs hfac_eq_z0 hz0_2a hferm_uniq; omega
    have h12 : ¬ 2 ^ 12 ∣ a := by clear hFs_dvd_2a hFs_dvd_2n hmemS_of_F hz0_Fs hfac_eq_z0 hz0_2a hferm_uniq; omega
    have hge : 11 ≤ s := by
      have := (Nat.prime_two.pow_dvd_iff_le_factorization ha_pos.ne').mp h11
      rwa [Nat.factorization_def a Nat.prime_two, ← hs_def] at this
    have hlt : ¬ 12 ≤ s := fun h12s => h12 <|
      (Nat.prime_two.pow_dvd_iff_le_factorization ha_pos.ne').mpr (by
        rwa [Nat.factorization_def a Nat.prime_two, ← hs_def])
    clear hFs_dvd_2a hFs_dvd_2n hmemS_of_F hz0_Fs hfac_eq_z0 hz0_2a hferm_uniq; omega
  have ha_ne8192 : a % 8192 ≠ 4096 := by
    intro hmod; apply hs_ne12
    have h12 : 2 ^ 12 ∣ a := by clear hFs_dvd_2a hFs_dvd_2n hmemS_of_F hz0_Fs hfac_eq_z0 hz0_2a hferm_uniq; omega
    have h13 : ¬ 2 ^ 13 ∣ a := by clear hFs_dvd_2a hFs_dvd_2n hmemS_of_F hz0_Fs hfac_eq_z0 hz0_2a hferm_uniq; omega
    have hge : 12 ≤ s := by
      have := (Nat.prime_two.pow_dvd_iff_le_factorization ha_pos.ne').mp h12
      rwa [Nat.factorization_def a Nat.prime_two, ← hs_def] at this
    have hlt : ¬ 13 ≤ s := fun h13s => h13 <|
      (Nat.prime_two.pow_dvd_iff_le_factorization ha_pos.ne').mpr (by
        rwa [Nat.factorization_def a Nat.prime_two, ← hs_def])
    clear hFs_dvd_2a hFs_dvd_2n hmemS_of_F hz0_Fs hfac_eq_z0 hz0_2a hferm_uniq; omega
  have hz0_ge : 2097153 ≤ z0 := by
    by_cases hs19 : 19 ≤ s
    · obtain ⟨b, hb⟩ := Nat.fermat_primeFactors_one_lt s z0 (lt_of_lt_of_le (by decide : 1 < 19) hs19) hz0p hz0_Fs
      have hb1 : 1 ≤ b := by
        rcases Nat.eq_zero_or_pos b with rfl | hbp
        · have hz2 := hz0p.two_le; simp at hb; omega
        · exact hbp
      have hpow : 2 ^ 21 ≤ 2 ^ (s + 2) := Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hs19 2)
      have hmul : 2 ^ 21 ≤ b * 2 ^ (s + 2) := le_trans hpow (Nat.le_mul_of_pos_left _ hb1)
      rw [hb]
      exact le_trans (by decide : 2097153 ≤ 2 ^ 21 + 1) (Nat.add_le_add_right hmul 1)
    · by_cases hs14 : 14 ≤ s
      · have hs18 : s ≤ 18 := by clear hFs_dvd_2a hFs_dvd_2n hmemS_of_F hz0_Fs hfac_eq_z0 hz0_2a hferm_uniq; omega
        exact fermat_ge_2M_of_check hs14 (noSmallFermat_of_range hs14 hs18) hz0p hz0m3 hz0_Fs
      · have hs_cases : s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 13 := by
          clear hFs_dvd_2a hFs_dvd_2n hmemS_of_F hz0_Fs hfac_eq_z0 hz0_2a hferm_uniq; omega
        rcases hs_cases with hs_eq | hs_eq | hs_eq | hs_eq | hs_eq | hs_eq
        · rw [hs_eq] at hfac_eq_z0
          rw [← hfac_eq_z0 67280421310721 prime_67280421310721 (by decide)
            (dvd_fermat_of_pow2SqMod (by decide) (by decide))]; decide
        · rw [hs_eq] at hfac_eq_z0
          rw [← hfac_eq_z0 59649589127497217 prime_59649589127497217 (by decide)
            (dvd_fermat_of_pow2SqMod (by decide) (by decide))]; decide
        · rw [hs_eq] at hfac_eq_z0
          rw [← hfac_eq_z0 1238926361552897 prime_1238926361552897 (by decide)
            (dvd_fermat_of_pow2SqMod (by decide) (by decide))]; decide
        · rw [hs_eq] at hfac_eq_z0
          rw [← hfac_eq_z0 2424833 (by norm_num) (by decide)
            (dvd_fermat_of_pow2SqMod (by decide) (by decide))]; decide
        · rw [hs_eq] at hfac_eq_z0
          rw [← hfac_eq_z0 45592577 (by norm_num) (by decide)
            (dvd_fermat_of_pow2SqMod (by decide) (by decide))]; decide
        · rw [hs_eq] at hfac_eq_z0
          rw [← hfac_eq_z0 2710954639361 prime_2710954639361 (by decide)
            (dvd_fermat_of_pow2SqMod (by decide) (by decide))]; decide
  exact ⟨z0, hz0S, hz0m3, hz0_ge, hz0_2a, ha_ne4096, ha_ne8192⟩

private lemma elim_no607_pure {S P' : Finset ℕ} {z0 w : ℕ} (use65 : Bool)
    (h3967S : 3967 ∈ S) (hSeq : S = {3967, z0, w})
    (hS_prime : ∀ u ∈ S, u.Prime ∧ 3967 ≤ u)
    (hother : ∀ u ∈ S.erase 3967, 15292 ≤ u)
    (hz0_ne : z0 ≠ 3967) (hw_ne : w ≠ 3967) (hzw_ne : z0 ≠ w)
    (hz0_m3 : z0 % 3 = 2)
    (h65_eq : use65 = true → z0 = 65537 ∧ 19944 ≤ w)
    (hz0_ge : use65 = false → 2097153 ≤ z0)
    (hP'_prop : ∀ p ∈ P', p.Prime ∧ 2224 ≤ p ∧ p % 3 = 1 ∧ p ≠ 3967)
    (hP'_no31 : ∀ p ∈ P', ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 223 ≤ r)
    (hP'_no607 : ∀ p ∈ P', ¬ 607 ∣ p + 1)
    (hP'_div : ∀ p ∈ P', ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      r ∈ P' ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r ∈ S)
    (hP'_uniq : ∀ q : ℕ, (q ∈ P' ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p₁ ∈ P', ∀ p₂ ∈ P', q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂)
    (hP'_sqf : ∀ q : ℕ, (q ∈ P' ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p ∈ P', ¬ q ^ 2 ∣ p + 1)
    (hlo : (4196191 / 4194304 : ℚ) / (100000002 / 100000000 : ℚ) ≤
      ((37634 / 37633 : ℚ) * (4817024 / 4817022 : ℚ)) * ∏ p ∈ P', ((p : ℚ) + 1) / p) :
    False := by
  have hcard4 : S.card ≤ 4 := by
    rw [hSeq]
    exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
  have hE_eq : S.erase 3967 = {z0, w} := erase_triple_eq hSeq hz0_ne hw_ne
  have hwE : w ∈ S.erase 3967 := Finset.mem_erase.mpr ⟨hw_ne, by rw [hSeq]; simp⟩
  have hw15 : 15292 ≤ w := hother w hwE
  have hwp : w.Prime := (hS_prime w (Finset.mem_erase.mp hwE).2).1
  have hP'_nn : (0 : ℚ) ≤ ∏ p ∈ P', ((p : ℚ) + 1) / p := Finset.prod_nonneg (fun p hp => by
    have hp0 : (0 : ℚ) < (p : ℚ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) (hP'_prop p hp).2.1
    exact div_nonneg (by linarith) hp0.le)
  cases h65 : use65
  · have hz2M := hz0_ge h65
    have hwm_ne0 : w % 3 ≠ 0 := fun h0 => by
      have := (Nat.prime_dvd_prime_iff_eq prime_3 hwp).mp (Nat.dvd_of_mod_eq_zero h0); omega
    by_cases hbig : 17700 ≤ w ∨ w % 3 = 2
    · have hup := packing_no31_no607_std h3967S hcard4 hS_prime hother hP'_prop hP'_no31 hP'_no607 hP'_div hP'_uniq hP'_sqf
        (Bsingle := (100000032 / 100000000 : ℚ) * ((3 * 17700 : ℚ) / (3 * 17700 - 4))) (by norm_num)
        (fun Fsingle hFsin => by
          refine (single_S_fiber_bound hS_prime hP'_prop hFsin
            (fBound := fun u => if u = z0 then (100000032 / 100000000 : ℚ) else (3 * 17700 : ℚ) / (3 * 17700 - 4))
            (fun u hu => ⟨fun hm2 => Or.inl (by
              by_cases huz : u = z0
              · rw [if_pos huz, huz]
                have hz0q : (2097153 : ℚ) ≤ (z0 : ℚ) := by exact_mod_cast hz2M
                rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
              · have huw : u = w := by
                  rw [hE_eq, Finset.mem_insert, Finset.mem_singleton] at hu
                  exact hu.resolve_left huz
                rw [if_neg huz, huw]
                have hwq : (15292 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw15
                rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith),
            fun hm1 => by
              have huz : u ≠ z0 := fun h => by subst h; omega
              have huw : u = w := by
                rw [hE_eq, Finset.mem_insert, Finset.mem_singleton] at hu
                exact hu.resolve_left huz
              rw [if_neg huz, huw]
              have hw17 : 17700 ≤ w := hbig.resolve_right (by omega)
              have hwq : (17700 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw17
              rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith⟩)).trans ?_
          rw [hE_eq, Finset.prod_pair hzw_ne]; simp [hzw_ne.symm])
      have hcontra := hlo.trans (mul_le_mul_of_nonneg_left hup (by norm_num))
      norm_num at hcontra
    · have hwlt : w < 17700 := by omega
      have hwm1 : w % 3 = 1 := by omega
      by_cases h2wp : (2 * w - 1).Prime
      · obtain ⟨wc, hwc_mem, hwc_eq⟩ := exists_certW hwp hw15 (by omega) hwm1 h2wp
        have hok := List.all_eq_true.mp allCertsW_valid wc hwc_mem
        simp only [Bool.and_eq_true] at hok
        have hup := packing_no31_wcert_variant wc 0 h3967S (hwc_eq.symm ▸ hSeq) hS_prime hother
          hz0_ne (hwc_eq.symm ▸ hw_ne) (hwc_eq.symm ▸ hzw_ne) hz0_m3 (hwc_eq.symm ▸ hwm1) hok.1 hz2M
          (fun _ => hP'_no607) (fun h => by cases h) (fun h => by cases h) (by decide)
          hP'_prop hP'_no31 hP'_div hP'_uniq hP'_sqf
        simp only [↓reduceIte] at hup
        have hlt := ltFrac_sound (evalW_den_pos wc (by omega)) (by decide) hok.2
        have hcontra := hlo.trans (mul_le_mul_of_nonneg_left (hup.trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlt (by norm_num)) (by norm_num))) (by norm_num))
        norm_num at hcontra
      · have hup := packing_no31_no607_std h3967S hcard4 hS_prime hother hP'_prop hP'_no31 hP'_no607 hP'_div hP'_uniq hP'_sqf
          (Bsingle := (100000032 / 100000000 : ℚ) * ((3 * 15292 : ℚ) / (3 * 15292 - 1))) (by norm_num)
          (fun Fsingle hFsin => by
            set Fz := Fsingle.filter (fun s => ordCompl[2] (s + 1) = z0)
            set Fw := Fsingle \ Fz
            have hsplit : ∏ s ∈ Fsingle, ((s : ℚ) + 1) / ((s : ℚ) - 1) =
                (∏ s ∈ Fz, ((s : ℚ) + 1) / ((s : ℚ) - 1)) * (∏ s ∈ Fw, ((s : ℚ) + 1) / ((s : ℚ) - 1)) := by
              rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
            rw [hsplit]
            have hBz : ∏ s ∈ Fz, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (100000032 / 100000000 : ℚ) := by
              have hfac := factor4_fiber_bound (F := Fz) (z0 := 2 * z0) (by omega) (fun s hs => by
                have ⟨hsF, hoc⟩ := Finset.mem_filter.mp hs
                have hsI := hP'_prop s (hFsin s hsF).1
                have h2s : 2 ∣ s + 1 := by
                  obtain ⟨k, hk⟩ := hsI.1.odd_of_ne_two (ne_of_gt (lt_of_lt_of_le (by norm_num) hsI.2.1))
                  exact ⟨k + 1, by linarith only [hk]⟩
                have he1 : 1 ≤ (s + 1).factorization 2 := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero s) h2s
                have hpow : s + 1 = 2 ^ (s + 1).factorization 2 * z0 := by
                  have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2; rw [hoc] at this; exact this.symm
                obtain ⟨t, ht⟩ := even_exp_of_mod_three hsI.2.2.1 hz0_m3 hpow
                refine ⟨t - 1, ?_⟩; rw [hpow, ht]
                have hexp : t + t = 2 * (t - 1) + 2 := by clear hpow hoc; omega
                rw [hexp, pow_add, pow_mul]; norm_num; ring)
              refine hfac.trans ?_
              have hz0q : (2097153 : ℚ) ≤ (z0 : ℚ) := by exact_mod_cast hz2M
              push_cast; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
            have hBw : ∏ s ∈ Fw, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (3 * 15292 : ℚ) / (3 * 15292 - 1) := by
              refine (single_S_fiber_missing_2w hwp (by omega) hwm1 h2wp hP'_prop (fun s hs => by
                have ⟨hsF, hsNz⟩ := Finset.mem_sdiff.mp hs
                obtain ⟨hsP, u, huE, hoc⟩ := hFsin s hsF
                rw [hE_eq, Finset.mem_insert, Finset.mem_singleton] at huE
                rcases huE with rfl | rfl
                · exact (hsNz (Finset.mem_filter.mpr ⟨hsF, hoc⟩)).elim
                · exact ⟨hsP, hoc⟩)).trans ?_
              have hwq : (15292 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw15
              rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
            have hnnW : (0 : ℚ) ≤ ∏ s ∈ Fw, ((s : ℚ) + 1) / ((s : ℚ) - 1) := Finset.prod_nonneg (fun s hs => by
              have hsq : (2224 : ℚ) ≤ (s : ℚ) := by exact_mod_cast (hP'_prop s (hFsin s (Finset.sdiff_subset hs)).1).2.1
              have h1 : (0 : ℚ) < (s : ℚ) - 1 := by linarith only [hsq]
              exact div_nonneg (by linarith only [hsq]) h1.le)
            exact mul_le_mul hBz hBw hnnW (by norm_num))
        have hcontra := hlo.trans (mul_le_mul_of_nonneg_left hup (by norm_num))
        norm_num at hcontra
  · obtain ⟨hz65, hw19⟩ := h65_eq h65
    have h65E : 65537 ∈ S.erase 3967 := Finset.mem_erase.mpr ⟨by decide, by rw [hSeq, hz65]; simp⟩
    let cap65 : ℕ → ℚ := fun s =>
      if s = 262147 then ((evalTree 262147 cert262147).1 : ℚ) / ((evalTree 262147 cert262147).2 : ℚ)
      else capFn true s
    have hcap65_ge1 : ∀ s ∈ P', 1 ≤ cap65 s := fun s hs => by
      dsimp only [cap65]; split_ifs
      · exact evalTree_ge_one cert262147 (by norm_num)
      · exact capFn_ge_one true (le_trans (by norm_num) (hP'_prop s hs).2.1)
    have hup := packing_no31_custom h3967S hcard4 hS_prime hother hP'_prop hP'_no31 hP'_div hP'_uniq hP'_sqf
      (cap := cap65) (B607 := 1) (Bm13 := capFn true 8191) (Bc1 := capFn true 7933)
      (Bbase := 1000347000 / 1000000000)
      (Bsingle := (100000404 / 100000000 : ℚ) * ((3 * 19944 : ℚ) / (3 * 19944 - 4)))
      (by norm_num) (le_trans zero_le_one (capFn_ge_one true (by norm_num)))
      (le_trans zero_le_one (capFn_ge_one true (by norm_num))) (by norm_num) (by norm_num)
      hcap65_ge1
      (fun L hL hmem hstep => by
        dsimp only [cap65]; split_ifs with h1
        · have ht := chain_prod_le_treeCert hP'_prop hP'_no31 (fun q hq => hP'_sqf q (Or.inl hq))
            cert262147 L hL hmem hstep (by rw [h1]; exact valid_cert262147)
          simpa [h1] using ht
        · exact chain_cap_standard_no31 hP'_prop hP'_no31 (fun q hq => hP'_sqf q (Or.inl hq)) hL hmem hstep)
      (fun s _ _ _ hnsin => by
        have hne262 : s ≠ 262147 := fun h => by
          apply hnsin 65537 h65E; rw [h]; exact ordCompl_two_eq (k := 2) (by decide) (by norm_num)
        dsimp only [cap65]; simp [hne262])
      (fun s hs hd607 => (hP'_no607 s hs hd607).elim) le_rfl
      (fun _ => by dsimp only [cap65]; simp) (capFn_ge_one true (by norm_num))
      (fun _ => by dsimp only [cap65]; simp) (capFn_ge_one true (by norm_num)) h_base_no607
      (fun Fsingle hFsin => by
        set Fz := Fsingle.filter (fun s => ordCompl[2] (s + 1) = 65537)
        set Fw := Fsingle \ Fz
        have hsplit : Fsingle.prod cap65 = Fz.prod cap65 * Fw.prod cap65 := by
          rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
        rw [hsplit]
        have hBz : Fz.prod cap65 ≤ (100000404 / 100000000 : ℚ) := by
          refine fiber_65537_bound hP'_prop (fun s hs => ⟨(hFsin s (Finset.mem_filter.mp hs).1).1,
            (Finset.mem_filter.mp hs).2⟩) cap65
            (fun s _ hs262 => by dsimp only [cap65]; simp [hs262])
            (fun s hs hne262 => by
              have ⟨_, hoc⟩ := Finset.mem_filter.mp hs
              dsimp only [cap65]; simp only [hne262, ↓reduceIte]
              exact capFn_eq_std_of_ordCompl_ge15292 (by rw [hoc]; norm_num))
            (fun s hs => le_trans zero_le_one (hcap65_ge1 s (hFsin s (Finset.mem_filter.mp hs).1).1))
        have hFw_spec : ∀ s ∈ Fw, s ∈ P' ∧ ordCompl[2] (s + 1) = w := fun s hs => by
          have ⟨hsF, hsNz⟩ := Finset.mem_sdiff.mp hs
          obtain ⟨hsP, u, huE, hoc⟩ := hFsin s hsF
          rw [hE_eq, hz65, Finset.mem_insert, Finset.mem_singleton] at huE
          rcases huE with rfl | rfl
          · exact (hsNz (Finset.mem_filter.mpr ⟨hsF, hoc⟩)).elim
          · exact ⟨hsP, hoc⟩
        have hcongr : Fw.prod cap65 = ∏ s ∈ Fw, ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
          refine Finset.prod_congr rfl (fun s hs => ?_)
          have ⟨_, hoc⟩ := hFw_spec s hs
          have hne262 : s ≠ 262147 := fun h => by
            rw [h, ordCompl_two_eq (m := 262147 + 1) (k := 2) (r := 65537) (by decide) (by norm_num)] at hoc
            exact hzw_ne (hz65.trans hoc)
          dsimp only [cap65]; simp only [hne262, ↓reduceIte]
          exact capFn_eq_std_of_ordCompl_ge15292 (by rw [hoc]; exact hw15)
        rw [hcongr]
        have hBw : ∏ s ∈ Fw, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (3 * 19944 : ℚ) / (3 * 19944 - 4) := by
          have hwm_ne0 : w % 3 ≠ 0 := fun h0 => by
            have := (Nat.prime_dvd_prime_iff_eq prime_3 hwp).mp (Nat.dvd_of_mod_eq_zero h0); omega
          have hwq : (19944 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw19
          rcases (show w % 3 = 1 ∨ w % 3 = 2 by omega) with hwm1 | hwm2
          · have hfac := factor4_fiber_bound (F := Fw) (z0 := w) (by omega) (fun s hs => by
              obtain ⟨hsP, hoc⟩ := hFw_spec s hs
              obtain ⟨t, ht⟩ := odd_pow_mul_ge (hP'_prop s hsP).2.2.1 hwm1 hoc
              exact ⟨t, by rw [ht, pow_succ', pow_mul]; norm_num⟩)
            refine hfac.trans ?_
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          · have hfac := factor4_fiber_bound (F := Fw) (z0 := 2 * w) (by omega) (fun s hs => by
              obtain ⟨hsP, hoc⟩ := hFw_spec s hs
              have hsI := hP'_prop s hsP
              have h2s : 2 ∣ s + 1 := by
                obtain ⟨k, hk⟩ := hsI.1.odd_of_ne_two (ne_of_gt (lt_of_lt_of_le (by norm_num) hsI.2.1))
                exact ⟨k + 1, by linarith only [hk]⟩
              have he1 : 1 ≤ (s + 1).factorization 2 := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero s) h2s
              have hpow : s + 1 = 2 ^ (s + 1).factorization 2 * w := by
                have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2; rw [hoc] at this; exact this.symm
              obtain ⟨t, ht⟩ := even_exp_of_mod_three hsI.2.2.1 hwm2 hpow
              refine ⟨t - 1, ?_⟩; rw [hpow, ht]
              have hexp : t + t = 2 * (t - 1) + 2 := by clear hpow hoc; omega
              rw [hexp, pow_add, pow_mul]; norm_num; ring)
            refine hfac.trans ?_
            push_cast; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        have hnnW : (0 : ℚ) ≤ ∏ s ∈ Fw, ((s : ℚ) + 1) / ((s : ℚ) - 1) := Finset.prod_nonneg (fun s hs => by
          have hsq : (2224 : ℚ) ≤ (s : ℚ) := by exact_mod_cast (hP'_prop s (hFw_spec s hs).1).2.1
          have h1 : (0 : ℚ) < (s : ℚ) - 1 := by linarith only [hsq]
          exact div_nonneg (by linarith only [hsq]) h1.le)
        exact mul_le_mul hBz hBw hnnW (by norm_num))
    have hcontra := hlo.trans (mul_le_mul_of_nonneg_left hup (by norm_num))
    norm_num at hcontra

private lemma forced_primes_pure {S P' : Finset ℕ} {z0 w : ℕ} {cQ0 : ℚ} (use65 : Bool)
    (h3967S : 3967 ∈ S) (hSeq : S = {3967, z0, w})
    (hS_prime : ∀ u ∈ S, u.Prime ∧ 3967 ≤ u)
    (hother : ∀ u ∈ S.erase 3967, 15292 ≤ u)
    (hz0_ne : z0 ≠ 3967) (hw_ne : w ≠ 3967) (hzw_ne : z0 ≠ w)
    (hz0_m3 : z0 % 3 = 2)
    (h65_eq : use65 = true → z0 = 65537 ∧ 19944 ≤ w)
    (hz0_ge : use65 = false → 2097153 ≤ z0)
    (hP'_prop : ∀ p ∈ P', p.Prime ∧ 2224 ≤ p ∧ p % 3 = 1 ∧ p ≠ 3967)
    (hP'_no31 : ∀ p ∈ P', ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 223 ≤ r)
    (hP'_div : ∀ p ∈ P', ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      r ∈ P' ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r ∈ S)
    (hP'_uniq : ∀ q : ℕ, (q ∈ P' ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p₁ ∈ P', ∀ p₂ ∈ P', q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂)
    (hP'_sqf : ∀ q : ℕ, (q ∈ P' ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p ∈ P', ¬ q ^ 2 ∣ p + 1)
    (_hcQ0_pos : 0 < cQ0) (hcQ0_le : cQ0 ≤ (63488 / 63487 : ℚ) * (28315202 / 28315200 : ℚ))
    (hlo : (4196191 / 4194304 : ℚ) / (100000002 / 100000000 : ℚ) ≤ cQ0 * ∏ p ∈ P', ((p : ℚ) + 1) / p) :
    7933 ∈ P' ∧ 8191 ∈ P' ∧ 16381 ∈ P' ∧ 19423 ∈ P' := by
  have hodd31 : ∀ p ∈ P', ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 31 ≤ r :=
    fun p hp r hrp hr2 hd => le_trans (by norm_num) (hP'_no31 p hp r hrp hr2 hd)
  have hcard4 : S.card ≤ 4 := by
    rw [hSeq]
    exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
  have hE_eq : S.erase 3967 = {z0, w} := erase_triple_eq hSeq hz0_ne hw_ne
  have hwE : w ∈ S.erase 3967 := Finset.mem_erase.mpr ⟨hw_ne, by rw [hSeq]; simp⟩
  have hw15 : 15292 ≤ w := hother w hwE
  have hwp : w.Prime := (hS_prime w (Finset.mem_erase.mp hwE).2).1
  have hP'_nn : (0 : ℚ) ≤ ∏ p ∈ P', ((p : ℚ) + 1) / p := Finset.prod_nonneg (fun p hp => by
    have hp0 : (0 : ℚ) < (p : ℚ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) (hP'_prop p hp).2.1
    exact div_nonneg (by linarith) hp0.le)
  have hcongr_sin : ∀ Fsingle : Finset ℕ,
      (∀ s ∈ Fsingle, s ∈ P' ∧ ∃ u ∈ S.erase 3967, ordCompl[2] (s + 1) = u) →
      Fsingle.prod (capFn true) = ∏ s ∈ Fsingle, ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
    intro Fsingle hFsin
    refine Finset.prod_congr rfl (fun s hs => ?_)
    obtain ⟨_, u, huE, hoc⟩ := hFsin s hs
    exact capFn_eq_std_of_ordCompl_ge15292 (hoc ▸ hother u huE)
  have hBsin_naive : ∀ Fsingle : Finset ℕ,
      (∀ s ∈ Fsingle, s ∈ P' ∧ ∃ u ∈ S.erase 3967, ordCompl[2] (s + 1) = u) →
      ∏ s ∈ Fsingle, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ ((3 * 65537 : ℚ) / (3 * 65537 - 2)) * ((3 * 15292 : ℚ) / (3 * 15292 - 4)) := by
    intro Fsingle hFsin
    refine (single_S_fiber_bound hS_prime hP'_prop hFsin
      (fBound := fun u => if u = z0 then (3 * 65537 : ℚ) / (3 * 65537 - 2) else (3 * 15292 : ℚ) / (3 * 15292 - 4))
      (fun u hu => ⟨fun hm2 => Or.inl (by
        by_cases huz : u = z0
        · rw [if_pos huz, huz]
          have hz65 : 65537 ≤ z0 := by
            cases h65 : use65
            · exact le_trans (by norm_num) (hz0_ge h65)
            · rw [(h65_eq h65).1]
          have hzq : (65537 : ℚ) ≤ (z0 : ℚ) := by exact_mod_cast hz65
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        · rw [if_neg huz]
          have huq : (15292 : ℚ) ≤ (u : ℚ) := by exact_mod_cast hother u hu
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith),
      fun hm1 => by
        have huz : u ≠ z0 := fun h => by subst h; omega
        rw [if_neg huz]
        have huq : (15292 : ℚ) ≤ (u : ℚ) := by exact_mod_cast hother u hu
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith⟩)).trans ?_
    rw [hE_eq, Finset.prod_pair hzw_ne]; simp [hzw_ne.symm]
  have h79 : 7933 ∈ P' := by
    by_contra hno
    have hup := packing_no31_custom h3967S hcard4 hS_prime hother hP'_prop hP'_no31 hP'_div hP'_uniq hP'_sqf
      (cap := capFn true) (B607 := capFn true 19423) (Bm13 := capFn true 8191) (Bc1 := 1)
      (Bbase := 1000263100 / 1000000000)
      (Bsingle := ((3 * 65537 : ℚ) / (3 * 65537 - 2)) * ((3 * 15292 : ℚ) / (3 * 15292 - 4)))
      (le_trans zero_le_one (capFn_ge_one true (by norm_num)))
      (le_trans zero_le_one (capFn_ge_one true (by norm_num))) (by norm_num) (by norm_num) (by norm_num)
      (fun s hs => capFn_ge_one true (le_trans (by norm_num) (hP'_prop s hs).2.1))
      (fun L hL hmem hstep => chain_cap_standard_no31 hP'_prop hP'_no31 (fun q hq => hP'_sqf q (Or.inl hq)) hL hmem hstep)
      (fun _ _ _ _ _ => rfl)
      (fun s hs hd607 => start_607_cap true (hP'_prop s hs).1 (hP'_prop s hs).2.1 (hP'_prop s hs).2.2.1 hd607
        (hP'_sqf 607 (Or.inr (Or.inr (Or.inr rfl))) s hs) (hodd31 s hs))
      (capFn_ge_one true (by norm_num)) (fun _ => le_rfl) (capFn_ge_one true (by norm_num))
      (fun h => (hno h).elim) le_rfl h1_base_no7933
      (fun Fsingle hFsin => by rw [hcongr_sin Fsingle hFsin]; exact hBsin_naive Fsingle hFsin)
    have hcontra := hlo.trans (mul_le_mul hcQ0_le hup hP'_nn (by norm_num))
    norm_num at hcontra
  have h81 : 8191 ∈ P' := by
    by_contra hno
    have hup := packing_no31_custom h3967S hcard4 hS_prime hother hP'_prop hP'_no31 hP'_div hP'_uniq hP'_sqf
      (cap := capFn true) (B607 := capFn true 19423) (Bm13 := 1) (Bc1 := capFn true 7933)
      (Bbase := 1000221600 / 1000000000)
      (Bsingle := ((3 * 65537 : ℚ) / (3 * 65537 - 2)) * ((3 * 15292 : ℚ) / (3 * 15292 - 4)))
      (le_trans zero_le_one (capFn_ge_one true (by norm_num))) (by norm_num)
      (le_trans zero_le_one (capFn_ge_one true (by norm_num))) (by norm_num) (by norm_num)
      (fun s hs => capFn_ge_one true (le_trans (by norm_num) (hP'_prop s hs).2.1))
      (fun L hL hmem hstep => chain_cap_standard_no31 hP'_prop hP'_no31 (fun q hq => hP'_sqf q (Or.inl hq)) hL hmem hstep)
      (fun _ _ _ _ _ => rfl)
      (fun s hs hd607 => start_607_cap true (hP'_prop s hs).1 (hP'_prop s hs).2.1 (hP'_prop s hs).2.2.1 hd607
        (hP'_sqf 607 (Or.inr (Or.inr (Or.inr rfl))) s hs) (hodd31 s hs))
      (capFn_ge_one true (by norm_num)) (fun h => (hno h).elim) le_rfl
      (fun _ => le_rfl) (capFn_ge_one true (by norm_num)) h1_base_no8191
      (fun Fsingle hFsin => by rw [hcongr_sin Fsingle hFsin]; exact hBsin_naive Fsingle hFsin)
    have hcontra := hlo.trans (mul_le_mul hcQ0_le hup hP'_nn (by norm_num))
    norm_num at hcontra
  -- Helper to bound P' under missing 16381 (mode=1) or missing 19423 (mode=2)
  have h16_or_19 : ∀ (mode : ℕ), (mode = 1 ∨ mode = 2) → (mode = 1 → 16381 ∉ P') → (mode = 2 → 19423 ∉ P') → False := by
    intro mode hm hm1 hm2
    have hB_of_sin : ∀ (Bsin : ℚ), 0 ≤ Bsin →
        (∀ Fsingle : Finset ℕ, (∀ s ∈ Fsingle, s ∈ P' ∧ ∃ u ∈ S.erase 3967, ordCompl[2] (s + 1) = u) →
          ∏ s ∈ Fsingle, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ Bsin) →
        ∏ p ∈ P', ((p : ℚ) + 1) / p ≤ (1000354500 / 1000000000 : ℚ) * Bsin := by
      intro Bsin hBnn hBcond
      rcases hm with rfl | rfl
      · let cap16 : ℕ → ℚ := fun s => if s = 8191 then (8192 / 8191 : ℚ) * (262112 / 262110 : ℚ) else capFn true s
        have hup := packing_no31_custom h3967S hcard4 hS_prime hother hP'_prop hP'_no31 hP'_div hP'_uniq hP'_sqf
          (cap := cap16) (B607 := capFn true 19423) (Bm13 := (8192 / 8191 : ℚ) * (262112 / 262110 : ℚ))
          (Bc1 := capFn true 7933) (Bbase := 1000351300 / 1000000000) (Bsingle := Bsin)
          (le_trans zero_le_one (capFn_ge_one true (by norm_num))) (by norm_num)
          (le_trans zero_le_one (capFn_ge_one true (by norm_num))) (by norm_num) hBnn
          (fun s hs => by
            dsimp only [cap16]; split_ifs
            · norm_num
            · exact capFn_ge_one true (le_trans (by norm_num) (hP'_prop s hs).2.1))
          (fun L hL hmem hstep => by
            dsimp only [cap16]; split_ifs with h1
            · exact chain_cap_8191_no16 hP'_prop hP'_no31 (fun q hq => hP'_sqf q (Or.inl hq)) (hm1 rfl) hL h1 hmem hstep
            · exact chain_cap_standard_no31 hP'_prop hP'_no31 (fun q hq => hP'_sqf q (Or.inl hq)) hL hmem hstep)
          (fun s _ hne81 _ _ => by dsimp only [cap16]; simp [hne81])
          (fun s hs hd607 => by
            have hne81 : s ≠ 8191 := fun h => by subst h; norm_num at hd607
            dsimp only [cap16]; simp only [hne81, ↓reduceIte]
            exact start_607_cap true (hP'_prop s hs).1 (hP'_prop s hs).2.1 (hP'_prop s hs).2.2.1 hd607
              (hP'_sqf 607 (Or.inr (Or.inr (Or.inr rfl))) s hs) (hodd31 s hs))
          (capFn_ge_one true (by norm_num)) (fun _ => by dsimp only [cap16]; simp) (by norm_num)
          (fun _ => by dsimp only [cap16]; simp) (capFn_ge_one true (by norm_num)) h1_base_no16381
          (fun Fsingle hFsin => by
            have heq : Fsingle.prod cap16 = Fsingle.prod (capFn true) := Finset.prod_congr rfl (fun s hs => by
              obtain ⟨_, u, huE, hoc⟩ := hFsin s hs; have := hother u huE
              have hne81 : s ≠ 8191 := fun h => by subst h; have := ordCompl_two_eq (m := 8191 + 1) (k := 13) (r := 1) (by decide) (by norm_num); omega
              dsimp only [cap16]; simp [hne81])
            rw [heq, hcongr_sin Fsingle hFsin]; exact hBcond Fsingle hFsin)
        exact hup.trans (mul_le_mul_of_nonneg_right (by norm_num) hBnn)
      · exact packing_no31_custom h3967S hcard4 hS_prime hother hP'_prop hP'_no31 hP'_div hP'_uniq hP'_sqf
          (cap := capFn true) (B607 := 270722 / 270720) (Bm13 := capFn true 8191) (Bc1 := capFn true 7933)
          (Bbase := 1000354500 / 1000000000) (Bsingle := Bsin)
          (by norm_num) (le_trans zero_le_one (capFn_ge_one true (by norm_num)))
          (le_trans zero_le_one (capFn_ge_one true (by norm_num))) (by norm_num) hBnn
          (fun s hs => capFn_ge_one true (le_trans (by norm_num) (hP'_prop s hs).2.1))
          (fun L hL hmem hstep => chain_cap_standard_no31 hP'_prop hP'_no31 (fun q hq => hP'_sqf q (Or.inl hq)) hL hmem hstep)
          (fun _ _ _ _ _ => rfl)
          (fun s hs hd607 => by
            have hne19 : s ≠ 19423 := fun h => hm2 rfl (h ▸ hs)
            have hge := start_607_ne19423_no31 (hP'_prop s hs).1 (hP'_prop s hs).2.1 (hP'_prop s hs).2.2.1 hd607
              (hP'_sqf 607 (Or.inr (Or.inr (Or.inr rfl))) s hs) (hP'_no31 s hs) hne19
            by_cases h524 : s = 524287
            · rw [h524]; simp [capFn]; norm_num
            · rw [capFn_eq_std true (by omega) (by omega) hne19 (by omega) (by omega) (by omega) h524]
              have hsq : (270721 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hge
              rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
          (by norm_num) (fun _ => le_rfl) (capFn_ge_one true (by norm_num))
          (fun _ => le_rfl) (capFn_ge_one true (by norm_num)) h1_base_no19423
          (fun Fsingle hFsin => by rw [hcongr_sin Fsingle hFsin]; exact hBcond Fsingle hFsin)
    cases h65 : use65
    · have hz2M := hz0_ge h65
      have hwm_ne0 : w % 3 ≠ 0 := fun h0 => by
        have := (Nat.prime_dvd_prime_iff_eq prime_3 hwp).mp (Nat.dvd_of_mod_eq_zero h0); omega
      by_cases hbig : 17000 ≤ w ∨ w % 3 = 2
      · have hup := hB_of_sin ((100000032 / 100000000 : ℚ) * ((3 * 17000 : ℚ) / (3 * 17000 - 4))) (by norm_num)
          (fun Fsingle hFsin => by
            refine (single_S_fiber_bound hS_prime hP'_prop hFsin
              (fBound := fun u => if u = z0 then (100000032 / 100000000 : ℚ) else (3 * 17000 : ℚ) / (3 * 17000 - 4))
              (fun u hu => ⟨fun hm2 => Or.inl (by
                by_cases huz : u = z0
                · rw [if_pos huz, huz]
                  have hz0q : (2097153 : ℚ) ≤ (z0 : ℚ) := by exact_mod_cast hz2M
                  rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
                · have huw : u = w := by rw [hE_eq, Finset.mem_insert, Finset.mem_singleton] at hu; exact hu.resolve_left huz
                  rw [if_neg huz, huw]
                  have hwq : (15292 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw15
                  rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith),
              fun hm1 => by
                have huz : u ≠ z0 := fun h => by subst h; omega
                have huw : u = w := by rw [hE_eq, Finset.mem_insert, Finset.mem_singleton] at hu; exact hu.resolve_left huz
                rw [if_neg huz, huw]
                have hw17 : 17000 ≤ w := hbig.resolve_right (by omega)
                have hwq : (17000 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw17
                rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith⟩)).trans ?_
            rw [hE_eq, Finset.prod_pair hzw_ne]; simp [hzw_ne.symm])
        have hcontra := hlo.trans (mul_le_mul hcQ0_le hup hP'_nn (by norm_num))
        norm_num at hcontra
      · have hwlt : w < 17000 := by omega
        have hwm1 : w % 3 = 1 := by omega
        by_cases h2wp : (2 * w - 1).Prime
        · obtain ⟨wc, hwc_mem, hwc_eq⟩ := exists_certW hwp hw15 (by omega) hwm1 h2wp
          have hok := List.all_eq_true.mp allCertsW_valid wc hwc_mem
          simp only [Bool.and_eq_true] at hok
          have hup := packing_no31_wcert_variant wc mode h3967S (hwc_eq.symm ▸ hSeq) hS_prime hother
            hz0_ne (hwc_eq.symm ▸ hw_ne) (hwc_eq.symm ▸ hzw_ne) hz0_m3 (hwc_eq.symm ▸ hwm1) hok.1 hz2M
            (fun h0 => by rcases hm with rfl | rfl <;> omega) hm1 hm2 (by rcases hm with rfl | rfl <;> omega)
            hP'_prop hP'_no31 hP'_div hP'_uniq hP'_sqf
          have hup' : ∏ p ∈ P', ((p : ℚ) + 1) / p ≤
              (1000354500 / 1000000000 : ℚ) * ((100000032 / 100000000 : ℚ) * (((evalW wc).1 : ℚ) / ((evalW wc).2 : ℚ))) := by
            refine hup.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by norm_num) (by positivity)))
            rcases hm with rfl | rfl <;> norm_num
          have hlt := ltFrac_sound (evalW_den_pos wc (by omega)) (by decide) hok.2
          have hup'' := hup'.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlt (by norm_num)) (by norm_num))
          have hcontra := hlo.trans (mul_le_mul hcQ0_le hup'' hP'_nn (by norm_num))
          norm_num at hcontra
        · have hup := hB_of_sin ((100000032 / 100000000 : ℚ) * ((3 * 15292 : ℚ) / (3 * 15292 - 1))) (by norm_num)
            (fun Fsingle hFsin => by
              set Fz := Fsingle.filter (fun s => ordCompl[2] (s + 1) = z0)
              set Fw := Fsingle \ Fz
              have hsplit : ∏ s ∈ Fsingle, ((s : ℚ) + 1) / ((s : ℚ) - 1) =
                  (∏ s ∈ Fz, ((s : ℚ) + 1) / ((s : ℚ) - 1)) * (∏ s ∈ Fw, ((s : ℚ) + 1) / ((s : ℚ) - 1)) := by
                rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
              rw [hsplit]
              have hBz : ∏ s ∈ Fz, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (100000032 / 100000000 : ℚ) := by
                have hfac := factor4_fiber_bound (F := Fz) (z0 := 2 * z0) (by omega) (fun s hs => by
                  have ⟨hsF, hoc⟩ := Finset.mem_filter.mp hs
                  have hsI := hP'_prop s (hFsin s hsF).1
                  have h2s : 2 ∣ s + 1 := by
                    obtain ⟨k, hk⟩ := hsI.1.odd_of_ne_two (ne_of_gt (lt_of_lt_of_le (by norm_num) hsI.2.1))
                    exact ⟨k + 1, by linarith only [hk]⟩
                  have he1 : 1 ≤ (s + 1).factorization 2 := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero s) h2s
                  have hpow : s + 1 = 2 ^ (s + 1).factorization 2 * z0 := by
                    have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2; rw [hoc] at this; exact this.symm
                  obtain ⟨t, ht⟩ := even_exp_of_mod_three hsI.2.2.1 hz0_m3 hpow
                  refine ⟨t - 1, ?_⟩; rw [hpow, ht]
                  have hexp : t + t = 2 * (t - 1) + 2 := by clear hpow hoc; omega
                  rw [hexp, pow_add, pow_mul]; norm_num; ring)
                refine hfac.trans ?_
                have hz0q : (2097153 : ℚ) ≤ (z0 : ℚ) := by exact_mod_cast hz2M
                push_cast; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
              have hBw : ∏ s ∈ Fw, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (3 * 15292 : ℚ) / (3 * 15292 - 1) := by
                refine (single_S_fiber_missing_2w hwp (by omega) hwm1 h2wp hP'_prop (fun s hs => by
                  have ⟨hsF, hsNz⟩ := Finset.mem_sdiff.mp hs
                  obtain ⟨hsP, u, huE, hoc⟩ := hFsin s hsF
                  rw [hE_eq, Finset.mem_insert, Finset.mem_singleton] at huE
                  rcases huE with rfl | rfl
                  · exact (hsNz (Finset.mem_filter.mpr ⟨hsF, hoc⟩)).elim
                  · exact ⟨hsP, hoc⟩)).trans ?_
                have hwq : (15292 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw15
                rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
              have hnnW : (0 : ℚ) ≤ ∏ s ∈ Fw, ((s : ℚ) + 1) / ((s : ℚ) - 1) := Finset.prod_nonneg (fun s hs => by
                have hsq : (2224 : ℚ) ≤ (s : ℚ) := by exact_mod_cast (hP'_prop s (hFsin s (Finset.sdiff_subset hs)).1).2.1
                have h1 : (0 : ℚ) < (s : ℚ) - 1 := by linarith only [hsq]
                exact div_nonneg (by linarith only [hsq]) h1.le)
              exact mul_le_mul hBz hBw hnnW (by norm_num))
          have hcontra := hlo.trans (mul_le_mul hcQ0_le hup hP'_nn (by norm_num))
          norm_num at hcontra
    · obtain ⟨hz65, hw19⟩ := h65_eq h65
      have hup := hB_of_sin (((3 * 65537 : ℚ) / (3 * 65537 - 2)) * ((3 * 19944 : ℚ) / (3 * 19944 - 4))) (by norm_num)
        (fun Fsingle hFsin => by
          refine (single_S_fiber_bound hS_prime hP'_prop hFsin
            (fBound := fun u => if u = z0 then (3 * 65537 : ℚ) / (3 * 65537 - 2) else (3 * 19944 : ℚ) / (3 * 19944 - 4))
            (fun u hu => ⟨fun hm2 => Or.inl (by
              by_cases huz : u = z0
              · rw [if_pos huz, huz, hz65]; norm_num
              · have huw : u = w := by rw [hE_eq, Finset.mem_insert, Finset.mem_singleton] at hu; exact hu.resolve_left huz
                rw [if_neg huz, huw]
                have hwq : (19944 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw19
                rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith),
            fun hm1 => by
              have huz : u ≠ z0 := fun h => by subst h; omega
              have huw : u = w := by rw [hE_eq, Finset.mem_insert, Finset.mem_singleton] at hu; exact hu.resolve_left huz
              rw [if_neg huz, huw]
              have hwq : (19944 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw19
              rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith⟩)).trans ?_
          rw [hE_eq, Finset.prod_pair hzw_ne]; simp [hzw_ne.symm])
      have hcontra := hlo.trans (mul_le_mul hcQ0_le hup hP'_nn (by norm_num))
      norm_num at hcontra
  have h16 : 16381 ∈ P' := by by_contra hno; exact h16_or_19 1 (Or.inl rfl) (fun _ => hno) (fun h => by cases h)
  have h19 : 19423 ∈ P' := by by_contra hno; exact h16_or_19 2 (Or.inr rfl) (fun h => by cases h) (fun _ => hno)
  exact ⟨h79, h81, h16, h19⟩

private lemma packing_no31_with_65537_std {S P' : Finset ℕ} {w : ℕ}
    (h3967S : 3967 ∈ S) (hSeq : S = {3967, 65537, w})
    (hS_prime : ∀ u ∈ S, u.Prime ∧ 3967 ≤ u)
    (hother : ∀ u ∈ S.erase 3967, 15292 ≤ u)
    (hw_ne : w ≠ 3967) (h65w : (65537 : ℕ) ≠ w)
    (hP'_prop : ∀ p ∈ P', p.Prime ∧ 2224 ≤ p ∧ p % 3 = 1 ∧ p ≠ 3967)
    (hP'_no31 : ∀ p ∈ P', ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 223 ≤ r)
    (hP'_div : ∀ p ∈ P', ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      r ∈ P' ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r ∈ S)
    (hP'_uniq : ∀ q : ℕ, (q ∈ P' ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p₁ ∈ P', ∀ p₂ ∈ P', q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂)
    (hP'_sqf : ∀ q : ℕ, (q ∈ P' ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p ∈ P', ¬ q ^ 2 ∣ p + 1)
    {Bw : ℚ} (hBw_nn : 0 ≤ Bw)
    (hBw_cond : ∀ Fw : Finset ℕ, (∀ s ∈ Fw, s ∈ P' ∧ ordCompl[2] (s + 1) = w) →
      ∏ s ∈ Fw, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ Bw) :
    ∏ p ∈ P', ((p : ℚ) + 1) / p ≤ (1000404926 / 1000000000 : ℚ) * ((100000404 / 100000000 : ℚ) * Bw) := by
  classical
  have hcard4 : S.card ≤ 4 := by
    rw [hSeq]; exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
  have h65E : 65537 ∈ S.erase 3967 := Finset.mem_erase.mpr ⟨by decide, by rw [hSeq]; simp⟩
  have hE_eq : S.erase 3967 = {65537, w} := erase_triple_eq hSeq (by decide) hw_ne
  let cap65 : ℕ → ℚ := fun s =>
    if s = 262147 then ((evalTree 262147 cert262147).1 : ℚ) / ((evalTree 262147 cert262147).2 : ℚ)
    else capFn true s
  have hcap65_ge1 : ∀ s ∈ P', 1 ≤ cap65 s := fun s hs => by
    dsimp only [cap65]; split_ifs
    · exact evalTree_ge_one cert262147 (by norm_num)
    · exact capFn_ge_one true (le_trans (by norm_num) (hP'_prop s hs).2.1)
  refine packing_no31_custom h3967S hcard4 hS_prime hother hP'_prop hP'_no31 hP'_div hP'_uniq hP'_sqf
    (cap := cap65) (B607 := capFn true 19423) (Bm13 := capFn true 8191) (Bc1 := capFn true 7933)
    (Bbase := 1000404926 / 1000000000) (Bsingle := (100000404 / 100000000 : ℚ) * Bw)
    (le_trans zero_le_one (capFn_ge_one true (by norm_num)))
    (le_trans zero_le_one (capFn_ge_one true (by norm_num)))
    (le_trans zero_le_one (capFn_ge_one true (by norm_num))) (by norm_num) (mul_nonneg (by norm_num) hBw_nn)
    hcap65_ge1
    (fun L hL hmem hstep => by
      dsimp only [cap65]; split_ifs with h1
      · have ht := chain_prod_le_treeCert hP'_prop hP'_no31 (fun q hq => hP'_sqf q (Or.inl hq))
          cert262147 L hL hmem hstep (by rw [h1]; exact valid_cert262147)
        simpa [h1] using ht
      · exact chain_cap_standard_no31 hP'_prop hP'_no31 (fun q hq => hP'_sqf q (Or.inl hq)) hL hmem hstep)
    (fun s _ _ _ hnsin => by
      have hne262 : s ≠ 262147 := fun h => by
        apply hnsin 65537 h65E; rw [h]; exact ordCompl_two_eq (k := 2) (by decide) (by norm_num)
      dsimp only [cap65]; simp [hne262])
    (fun s hs hd607 => by
      have hne262 : s ≠ 262147 := fun h => by subst h; norm_num at hd607
      dsimp only [cap65]; simp only [hne262, ↓reduceIte]
      exact start_607_cap true (hP'_prop s hs).1 (hP'_prop s hs).2.1 (hP'_prop s hs).2.2.1 hd607
        (hP'_sqf 607 (Or.inr (Or.inr (Or.inr rfl))) s hs)
        (fun r hrp hr2 hd => le_trans (by norm_num) (hP'_no31 s hs r hrp hr2 hd)))
    (capFn_ge_one true (by norm_num))
    (fun _ => by dsimp only [cap65]; simp) (capFn_ge_one true (by norm_num))
    (fun _ => by dsimp only [cap65]; simp) (capFn_ge_one true (by norm_num)) h1_base_full
    (fun Fsingle hFsin => by
      set Fz := Fsingle.filter (fun s => ordCompl[2] (s + 1) = 65537)
      set Fw := Fsingle \ Fz
      have hsplit : Fsingle.prod cap65 = Fz.prod cap65 * Fw.prod cap65 := by
        rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
      rw [hsplit]
      have hBz : Fz.prod cap65 ≤ (100000404 / 100000000 : ℚ) := by
        refine fiber_65537_bound hP'_prop (fun s hs => ⟨(hFsin s (Finset.mem_filter.mp hs).1).1,
          (Finset.mem_filter.mp hs).2⟩) cap65
          (fun s _ hs262 => by dsimp only [cap65]; simp [hs262])
          (fun s hs hne262 => by
            have ⟨_, hoc⟩ := Finset.mem_filter.mp hs
            dsimp only [cap65]; simp only [hne262, ↓reduceIte]
            exact capFn_eq_std_of_ordCompl_ge15292 (by rw [hoc]; norm_num))
          (fun s hs => le_trans zero_le_one (hcap65_ge1 s (hFsin s (Finset.mem_filter.mp hs).1).1))
      have hFw_spec : ∀ s ∈ Fw, s ∈ P' ∧ ordCompl[2] (s + 1) = w := fun s hs => by
        have ⟨hsF, hsNz⟩ := Finset.mem_sdiff.mp hs
        obtain ⟨hsP, u, huE, hoc⟩ := hFsin s hsF
        rw [hE_eq, Finset.mem_insert, Finset.mem_singleton] at huE
        rcases huE with rfl | rfl
        · exact (hsNz (Finset.mem_filter.mpr ⟨hsF, hoc⟩)).elim
        · exact ⟨hsP, hoc⟩
      have hcongr : Fw.prod cap65 = ∏ s ∈ Fw, ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
        refine Finset.prod_congr rfl (fun s hs => ?_)
        have ⟨hsP, hoc⟩ := hFw_spec s hs
        have hne262 : s ≠ 262147 := fun h => by
          rw [h, ordCompl_two_eq (m := 262147 + 1) (k := 2) (r := 65537) (by decide) (by norm_num)] at hoc
          exact h65w hoc
        dsimp only [cap65]; simp only [hne262, ↓reduceIte]
        exact capFn_eq_std_of_ordCompl_ge15292 (by rw [hoc]; exact hother w (Finset.mem_erase.mpr ⟨hw_ne, by rw [hSeq]; simp⟩))
      rw [hcongr]
      have hnnW : (0 : ℚ) ≤ ∏ s ∈ Fw, ((s : ℚ) + 1) / ((s : ℚ) - 1) := Finset.prod_nonneg (fun s hs => by
        have hsq : (2224 : ℚ) ≤ (s : ℚ) := by exact_mod_cast (hP'_prop s (hFw_spec s hs).1).2.1
        have h1 : (0 : ℚ) < (s : ℚ) - 1 := by linarith only [hsq]
        exact div_nonneg (by linarith only [hsq]) h1.le)
      exact mul_le_mul hBz (hBw_cond Fw hFw_spec) hnnW (by norm_num))

private lemma narrow_w_pure {S P' : Finset ℕ} {z0 w : ℕ} {cQ0 : ℚ} (use65 : Bool)
    (thrNum : ℕ) (survList : List ℕ) (allow16253 : Bool)
    (h3967S : 3967 ∈ S) (hSeq : S = {3967, z0, w})
    (hS_prime : ∀ u ∈ S, u.Prime ∧ 3967 ≤ u)
    (hother : ∀ u ∈ S.erase 3967, 15292 ≤ u)
    (hz0_ne : z0 ≠ 3967) (hw_ne : w ≠ 3967) (hzw_ne : z0 ≠ w)
    (hz0_m3 : z0 % 3 = 2)
    (h65_eq : use65 = true → z0 = 65537 ∧ 19944 ≤ w)
    (hz0_ge : use65 = false → 2097153 ≤ z0)
    (hP'_prop : ∀ p ∈ P', p.Prime ∧ 2224 ≤ p ∧ p % 3 = 1 ∧ p ≠ 3967)
    (hP'_no31 : ∀ p ∈ P', ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 223 ≤ r)
    (hP'_div : ∀ p ∈ P', ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      r ∈ P' ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r ∈ S)
    (hP'_uniq : ∀ q : ℕ, (q ∈ P' ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p₁ ∈ P', ∀ p₂ ∈ P', q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂)
    (hP'_sqf : ∀ q : ℕ, (q ∈ P' ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p ∈ P', ¬ q ^ 2 ∣ p + 1)
    (hcQ0_nn : 0 ≤ cQ0) (hcQ0_le : cQ0 ≤ (63488 / 63487 : ℚ) * (28315202 / 28315200 : ℚ))
    (hlo : (4196191 / 4194304 : ℚ) / (100000002 / 100000000 : ℚ) ≤ cQ0 * ∏ p ∈ P', ((p : ℚ) + 1) / p)
    (hthr_contra : cQ0 * ((1000404926 / 1000000000 : ℚ) *
      ((if use65 then (100000404 / 100000000 : ℚ) else (100000032 / 100000000 : ℚ)) *
        ((thrNum : ℚ) / 100000000))) < (4196191 / 4194304 : ℚ) / (100000002 / 100000000 : ℚ))
    (hcertsW_ok : certsW.all (fun c =>
      (if use65 then decide (c.w < 19944) else false) || survList.contains c.w ||
      ltFrac (evalW c) thrNum 100000000) = true)
    (hcertsW2_ok : certsW2.all (fun c =>
      (if use65 then decide (c.w < 19944) else false) ||
      (if allow16253 then (c.w == 16253) || (c.w == 18233) else false) ||
      ltFrac (evalW2 c) thrNum 100000000) = true) :
    survList.contains w = true ∨ (allow16253 = true ∧ (w = 16253 ∨ w = 18233)) := by
  have hcard4 : S.card ≤ 4 := by
    rw [hSeq]; exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
  have hE_eq : S.erase 3967 = {z0, w} := erase_triple_eq hSeq hz0_ne hw_ne
  have hwE : w ∈ S.erase 3967 := Finset.mem_erase.mpr ⟨hw_ne, by rw [hSeq]; simp⟩
  have hw15 : 15292 ≤ w := hother w hwE
  have hwp : w.Prime := (hS_prime w (Finset.mem_erase.mp hwE).2).1
  have hP'_nn : (0 : ℚ) ≤ ∏ p ∈ P', ((p : ℚ) + 1) / p := Finset.prod_nonneg (fun p hp => by
    have hp0 : (0 : ℚ) < (p : ℚ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) (hP'_prop p hp).2.1
    exact div_nonneg (by linarith) hp0.le)
  -- Helper: bound ∏ P' given a single-fiber bound Bw on Fw
  have hpack_Fw : ∀ (Bw : ℚ), 0 ≤ Bw →
      (∀ Fw : Finset ℕ, (∀ s ∈ Fw, s ∈ P' ∧ ordCompl[2] (s + 1) = w) →
        ∏ s ∈ Fw, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ Bw) →
      ∏ p ∈ P', ((p : ℚ) + 1) / p ≤ (1000404926 / 1000000000 : ℚ) *
        ((if use65 then (100000404 / 100000000 : ℚ) else (100000032 / 100000000 : ℚ)) * Bw) := by
    intro Bw hBw_nn hBw_cond
    cases h65 : use65
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hz2M := hz0_ge h65
      refine packing_no31_std h3967S hcard4 hS_prime hother hP'_prop hP'_no31 hP'_div hP'_uniq hP'_sqf
        (Bsingle := (100000032 / 100000000 : ℚ) * Bw) (mul_nonneg (by norm_num) hBw_nn)
        (fun Fsingle hFsin => by
          set Fz := Fsingle.filter (fun s => ordCompl[2] (s + 1) = z0)
          set Fw := Fsingle \ Fz
          have hsplit : ∏ s ∈ Fsingle, ((s : ℚ) + 1) / ((s : ℚ) - 1) =
              (∏ s ∈ Fz, ((s : ℚ) + 1) / ((s : ℚ) - 1)) * (∏ s ∈ Fw, ((s : ℚ) + 1) / ((s : ℚ) - 1)) := by
            rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
          rw [hsplit]
          have hBz : ∏ s ∈ Fz, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (100000032 / 100000000 : ℚ) := by
            have hfac := factor4_fiber_bound (F := Fz) (z0 := 2 * z0) (by omega) (fun s hs => by
              have ⟨hsF, hoc⟩ := Finset.mem_filter.mp hs
              have hsI := hP'_prop s (hFsin s hsF).1
              have h2s : 2 ∣ s + 1 := by
                obtain ⟨k, hk⟩ := hsI.1.odd_of_ne_two (ne_of_gt (lt_of_lt_of_le (by norm_num) hsI.2.1))
                exact ⟨k + 1, by linarith only [hk]⟩
              have he1 : 1 ≤ (s + 1).factorization 2 := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero s) h2s
              have hpow : s + 1 = 2 ^ (s + 1).factorization 2 * z0 := by
                have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2; rw [hoc] at this; exact this.symm
              obtain ⟨t, ht⟩ := even_exp_of_mod_three hsI.2.2.1 hz0_m3 hpow
              refine ⟨t - 1, ?_⟩; rw [hpow, ht]
              have hexp : t + t = 2 * (t - 1) + 2 := by clear hpow hoc; omega
              rw [hexp, pow_add, pow_mul]; norm_num; ring)
            refine hfac.trans ?_
            have hz0q : (2097153 : ℚ) ≤ (z0 : ℚ) := by exact_mod_cast hz2M
            push_cast; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          have hFw_spec : ∀ s ∈ Fw, s ∈ P' ∧ ordCompl[2] (s + 1) = w := fun s hs => by
            have ⟨hsF, hsNz⟩ := Finset.mem_sdiff.mp hs
            obtain ⟨hsP, u, huE, hoc⟩ := hFsin s hsF
            rw [hE_eq, Finset.mem_insert, Finset.mem_singleton] at huE
            rcases huE with rfl | rfl
            · exact (hsNz (Finset.mem_filter.mpr ⟨hsF, hoc⟩)).elim
            · exact ⟨hsP, hoc⟩
          have hnnW : (0 : ℚ) ≤ ∏ s ∈ Fw, ((s : ℚ) + 1) / ((s : ℚ) - 1) := Finset.prod_nonneg (fun s hs => by
            have hsq : (2224 : ℚ) ≤ (s : ℚ) := by exact_mod_cast (hP'_prop s (hFw_spec s hs).1).2.1
            have h1 : (0 : ℚ) < (s : ℚ) - 1 := by linarith only [hsq]
            exact div_nonneg (by linarith only [hsq]) h1.le)
          exact mul_le_mul hBz (hBw_cond Fw hFw_spec) hnnW (by norm_num))
    · simp only [↓reduceIte]
      have hz65 := (h65_eq h65).1
      exact packing_no31_with_65537_std h3967S (hz65 ▸ hSeq) hS_prime hother hw_ne (hz65 ▸ hzw_ne)
        hP'_prop hP'_no31 hP'_div hP'_uniq hP'_sqf hBw_nn hBw_cond
  have hwm_ne0 : w % 3 ≠ 0 := fun h0 => by
    have := (Nat.prime_dvd_prime_iff_eq prime_3 hwp).mp (Nat.dvd_of_mod_eq_zero h0); omega
  rcases (show w % 3 = 1 ∨ w % 3 = 2 by omega) with hwm1 | hwm2
  · -- Case w % 3 = 1
    have hw_lt : w < 53300 := by
      by_contra hge
      have hw53 : 53300 ≤ w := by omega
      have hup := hpack_Fw ((3 * 53300 : ℚ) / (3 * 53300 - 4)) (by norm_num) (fun Fw hFw => by
        have hfac := factor4_fiber_bound (F := Fw) (z0 := w) (by omega) (fun s hs => by
          obtain ⟨hsP, hoc⟩ := hFw s hs
          obtain ⟨t, ht⟩ := odd_pow_mul_ge (hP'_prop s hsP).2.2.1 hwm1 hoc
          exact ⟨t, by rw [ht, pow_succ', pow_mul]; norm_num⟩)
        refine hfac.trans ?_
        have hwq : (53300 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw53
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
      have hcontra := hlo.trans (mul_le_mul hcQ0_le hup hP'_nn (by norm_num))
      cases use65 <;> norm_num at hcontra
    have h2wp : (2 * w - 1).Prime := by
      by_contra hcomp
      have hup := hpack_Fw ((3 * 15292 : ℚ) / (3 * 15292 - 1)) (by norm_num) (fun Fw hFw => by
        refine (single_S_fiber_missing_2w hwp (by omega) hwm1 hcomp hP'_prop hFw).trans ?_
        have hwq : (15292 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw15
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
      have hcontra := hlo.trans (mul_le_mul hcQ0_le hup hP'_nn (by norm_num))
      cases use65 <;> norm_num at hcontra
    left
    by_contra hnsurv
    obtain ⟨wc, hwc_mem, hwc_eq⟩ := exists_certW hwp hw15 hw_lt hwm1 h2wp
    have hval := List.all_eq_true.mp allCertsW_valid wc hwc_mem
    simp only [Bool.and_eq_true] at hval
    have hchk := List.all_eq_true.mp hcertsW_ok wc hwc_mem
    simp only [Bool.or_eq_true] at hchk
    have hlt_b : ltFrac (evalW wc) thrNum 100000000 = true := by
      rcases hchk with (hlt19 | hmemS) | hlt_b
      · exfalso
        cases h65 : use65
        · simp [h65] at hlt19
        · simp only [h65, ↓reduceIte, decide_eq_true_eq] at hlt19
          have := (h65_eq h65).2; omega
      · exact (hnsurv (hwc_eq ▸ hmemS)).elim
      · exact hlt_b
    have hup := packing_no31_with_wcert wc use65 false h3967S (hwc_eq.symm ▸ hSeq) hS_prime hother
      hz0_ne (hwc_eq.symm ▸ hw_ne) (hwc_eq.symm ▸ hzw_ne) hz0_m3 (hwc_eq.symm ▸ hwm1) hval.1
      (fun h => (h65_eq h).1) hz0_ge (fun h => by cases h) hP'_prop hP'_no31 hP'_div hP'_uniq hP'_sqf
    simp only [Bool.false_eq_true, ↓reduceIte] at hup
    have hlt_q := ltFrac_sound (evalW_den_pos wc (by omega)) (by decide) hlt_b
    have hstep := hlo.trans (mul_le_mul_of_nonneg_left (hup.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlt_q (by cases use65 <;> norm_num)) (by norm_num))) hcQ0_nn)
    exact not_lt_of_ge hstep hthr_contra
  · -- Case w % 3 = 2
    have hw_lt : w < 26700 := by
      by_contra hge
      have hw26 : 26700 ≤ w := by omega
      have hup := hpack_Fw ((3 * 26700 : ℚ) / (3 * 26700 - 2)) (by norm_num) (fun Fw hFw => by
        have hfac := factor4_fiber_bound (F := Fw) (z0 := 2 * w) (by omega) (fun s hs => by
          obtain ⟨hsP, hoc⟩ := hFw s hs
          have hsI := hP'_prop s hsP
          have h2s : 2 ∣ s + 1 := by
            obtain ⟨k, hk⟩ := hsI.1.odd_of_ne_two (ne_of_gt (lt_of_lt_of_le (by norm_num) hsI.2.1))
            exact ⟨k + 1, by linarith only [hk]⟩
          have he1 : 1 ≤ (s + 1).factorization 2 := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero s) h2s
          have hpow : s + 1 = 2 ^ (s + 1).factorization 2 * w := by
            have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2; rw [hoc] at this; exact this.symm
          obtain ⟨t, ht⟩ := even_exp_of_mod_three hsI.2.2.1 hwm2 hpow
          refine ⟨t - 1, ?_⟩; rw [hpow, ht]
          have hexp : t + t = 2 * (t - 1) + 2 := by clear hpow hoc; omega
          rw [hexp, pow_add, pow_mul]; norm_num; ring)
        refine hfac.trans ?_
        have hwq : (26700 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw26
        push_cast; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
      have hcontra := hlo.trans (mul_le_mul hcQ0_le hup hP'_nn (by norm_num))
      cases use65 <;> norm_num at hcontra
    have h4wp : (4 * w - 1).Prime := by
      by_contra hcomp
      have hup := hpack_Fw ((6 * 15292 : ℚ) / (6 * 15292 - 1)) (by norm_num) (fun Fw hFw => by
        refine (single_S_fiber_missing_4w hwp (by omega) hwm2 hcomp hP'_prop hFw).trans ?_
        have hwq : (15292 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw15
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
      have hcontra := hlo.trans (mul_le_mul hcQ0_le hup hP'_nn (by norm_num))
      cases use65 <;> norm_num at hcontra
    right
    by_contra hnot_allow
    obtain ⟨wc, hwc_mem, hwc_eq⟩ := exists_certW2 hwp hw15 hw_lt hwm2 h4wp
    have hval := List.all_eq_true.mp allCertsW2_valid wc hwc_mem
    simp only [Bool.and_eq_true] at hval
    have hchk := List.all_eq_true.mp hcertsW2_ok wc hwc_mem
    simp only [Bool.or_eq_true] at hchk
    have hlt_b : ltFrac (evalW2 wc) thrNum 100000000 = true := by
      rcases hchk with (hlt19 | hall16) | hlt_b
      · exfalso
        cases h65 : use65
        · simp [h65] at hlt19
        · simp only [h65, ↓reduceIte, decide_eq_true_eq] at hlt19
          have := (h65_eq h65).2; omega
      · exfalso
        cases ha16 : allow16253
        · simp [ha16] at hall16
        · simp only [ha16, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hall16
          exact hnot_allow ⟨ha16, hwc_eq ▸ hall16⟩
      · exact hlt_b
    have hup := packing_no31_with_wcert2 wc use65 h3967S (hwc_eq.symm ▸ hSeq) hS_prime hother
      hz0_ne (hwc_eq.symm ▸ hw_ne) (hwc_eq.symm ▸ hzw_ne) hz0_m3 (hwc_eq.symm ▸ hwm2) hval.1
      (fun h => (h65_eq h).1) hz0_ge hP'_prop hP'_no31 hP'_div hP'_uniq hP'_sqf
    have hlt_q := ltFrac_sound (evalW2_den_pos wc (by omega)) (by decide) hlt_b
    have hstep := hlo.trans (mul_le_mul_of_nonneg_left (hup.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlt_q (by cases use65 <;> norm_num)) (by norm_num))) hcQ0_nn)
    exact not_lt_of_ge hstep hthr_contra

/- ### 19. Prime-31 non-residue & setup lemmas for `R3.H2.R1.H2` -/

private lemma odd_of_dvd_31_pow_add_one {q e : ℕ} (h31 : 31 ∣ 1 + q ^ e) : Odd e := by
  by_contra hnot
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hnot
  have hsq : 31 ∣ 1 + (q ^ k) * (q ^ k) := by
    rw [hk, ← two_mul, mul_comm 2 k, pow_mul, sq] at h31; exact h31
  have hmod : (1 + (q ^ k % 31) * (q ^ k % 31)) % 31 = 0 := by
    have h0 := Nat.dvd_iff_mod_eq_zero.mp hsq
    rw [Nat.add_mod, Nat.mul_mod] at h0
    simpa [Nat.add_mod, Nat.mul_mod] using h0
  have hlt : q ^ k % 31 < 31 := Nat.mod_lt _ (by decide)
  have hall : ∀ x : Fin 31, (1 + x.val * x.val) % 31 ≠ 0 := by decide
  exact hall ⟨q ^ k % 31, hlt⟩ hmod

private lemma pow15_mod31_of_dvd {w e : ℕ} (hwp : w.Prime) (hw31 : 31 < w)
    (h31 : 31 ∣ 1 + w ^ e) : w ^ 15 % 31 = 30 := by
  have hne0 : (w : ZMod 31) ≠ 0 := by
    intro h0
    have hd : 31 ∣ w := (ZMod.natCast_eq_zero_iff w 31).mp h0
    have h31eq := (Nat.prime_dvd_prime_iff_eq prime_31 hwp).mp hd
    exact ne_of_lt hw31 h31eq
  have hflt : (w : ZMod 31) ^ 30 = 1 := by
    have : Fact (Nat.Prime 31) := ⟨prime_31⟩
    exact ZMod.pow_card_sub_one_eq_one hne0
  have hsq1 : ((w : ZMod 31) ^ 15) ^ 2 = 1 := by rw [← pow_mul]; exact hflt
  have hpm : (w : ZMod 31) ^ 15 = 1 ∨ (w : ZMod 31) ^ 15 = -1 := by
    have : Fact (Nat.Prime 31) := ⟨prime_31⟩
    exact sq_eq_one_iff.mp hsq1
  have hwe : (w : ZMod 31) ^ e = -1 := by
    have h0 : ((1 + w ^ e : ℕ) : ZMod 31) = 0 := (ZMod.natCast_eq_zero_iff _ 31).mpr h31
    push_cast at h0
    exact eq_neg_of_add_eq_zero_right h0
  have h15_eq : (w : ZMod 31) ^ 15 = -1 := by
    rcases hpm with h1 | hm1
    · exfalso
      have hpow1 : ((w : ZMod 31) ^ e) ^ 15 = 1 := by
        rw [← pow_mul, mul_comm e 15, pow_mul, h1, one_pow]
      rw [hwe] at hpow1
      exact (by decide : ((-1 : ZMod 31) ^ 15) ≠ 1) hpow1
    · exact hm1
  have hcast : ((w ^ 15 : ℕ) : ZMod 31) = ((30 : ℕ) : ZMod 31) := by
    push_cast; rw [h15_eq]
    exact (by decide : (-1 : ZMod 31) = ((30 : ℕ) : ZMod 31))
  have hmod := (ZMod.natCast_eq_natCast_iff' (w ^ 15) 30 31).mp hcast
  simpa using hmod

private lemma setup_all2224_and_mod2 {n wlb : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hz2626 : ∀ z ∈ S, 2626 ≤ z ∧ S.card + 3 ≤ z)
    (h3n : 3 ∣ n) (h5n : 5 ∣ n) (h7n : 7 ∣ n) (h19n : 19 ∣ n)
    (h31n : 31 ∣ n) (h223n : 223 ∣ n) (h607n : 607 ∣ n)
    (hother : ∀ z ∈ S.erase 3967, wlb ≤ z) :
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2224 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) ∧
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n →
      q ∈ S ∧ Even (n.factorization q) ∧ wlb ≤ q) := by
  classical
  obtain ⟨hpos, hbal⟩ := up_balance_nat h
  let K0 : Finset ℕ := {3, 5, 7, 19, 31, 223, 607}
  have hK0_pf : K0 ⊆ n.primeFactors := by
    intro q hq; simp only [K0, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨prime_3, h3n, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨prime_5, h5n, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨prime_7, h7n, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨prime_19, h19n, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨prime_31, h31n, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨prime_223, h223n, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨prime_607, h607n, hpos.ne'⟩
  have hK0_v1 : ∀ q ∈ K0, n.factorization q = 1 := fun q hq => by
    have hqpf := hK0_pf hq
    have ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hqpf
    have hpos_v : 1 ≤ n.factorization q := hqp.factorization_pos_of_dvd hpos.ne' hqd
    have hqlt : q < 2626 := by
      simp only [K0, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hqne2 : q ≠ 2 := by
      simp only [K0, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hnot2 : ¬ 2 ≤ n.factorization q := fun h2 => by
      have hqS : q ∈ S := (hS q).mpr ⟨hqp, hqne2, (hqp.pow_dvd_iff_le_factorization hpos.ne').mpr h2⟩
      exact not_le_of_gt hqlt (hz2626 q hqS).1
    exact Nat.le_antisymm (Nat.lt_succ_iff.mp (lt_of_not_ge hnot2)) hpos_v
  have hall2224 : ∀ q : ℕ, q.Prime → q ∣ n → q < 2224 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 := by
    intro q hqp hqn hqlt
    by_contra hnot
    push Not at hnot
    obtain ⟨hq2, hq3, hq5, hq7, hq19, hq31, hq223, hq607⟩ := hnot
    have hqNS : q ∉ S := fun hqS => not_le_of_gt (lt_trans hqlt (by norm_num)) (hz2626 q hqS).1
    have hqv1 : n.factorization q = 1 := by
      have hpos_v : 1 ≤ n.factorization q := hqp.factorization_pos_of_dvd hpos.ne' hqn
      have hnot2 : ¬ 2 ≤ n.factorization q := fun h2 =>
        hqNS ((hS q).mpr ⟨hqp, hq2, (hqp.pow_dvd_iff_le_factorization hpos.ne').mpr h2⟩)
      exact Nat.le_antisymm (Nat.lt_succ_iff.mp (lt_of_not_ge hnot2)) hpos_v
    have hqNK0 : q ∉ K0 := by simp [K0, hq3, hq5, hq7, hq19, hq31, hq223, hq607]
    have hsub : insert q K0 ⊆ n.primeFactors :=
      Finset.insert_subset (Nat.mem_primeFactors.mpr ⟨hqp, hqn, hpos.ne'⟩) hK0_pf
    have hge1 : ∀ p ∈ n.primeFactors, (1 : ℚ) ≤ (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p := by
      intro p hp
      have hp0 : (0 : ℚ) < (p : ℚ) ^ n.factorization p := by
        have : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos
        positivity
      rw [one_le_div hp0]; linarith
    have hle := prod_le_prod_of_subset_ge_one hsub hge1
    rw [up_prod_rat h, Finset.prod_insert hqNK0] at hle
    have hK0_eq : ∏ r ∈ K0, (1 + (r : ℚ) ^ n.factorization r) / (r : ℚ) ^ n.factorization r = (8388608 / 4196191 : ℚ) := by
      simp only [K0]
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
          Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
          Finset.prod_singleton,
          hK0_v1 3 (by simp [K0]), hK0_v1 5 (by simp [K0]), hK0_v1 7 (by simp [K0]),
          hK0_v1 19 (by simp [K0]), hK0_v1 31 (by simp [K0]), hK0_v1 223 (by simp [K0]),
          hK0_v1 607 (by simp [K0])]
      norm_num
    rw [hK0_eq, hqv1, pow_one] at hle
    have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hqp.pos
    have hq_le2222 : q ≤ 2222 := by
      by_contra hgt
      have hq2223 : q = 2223 := Nat.le_antisymm (Nat.lt_succ_iff.mp hqlt) (lt_of_not_ge hgt)
      have hcomp : ¬ (2223 : ℕ).Prime := not_prime_of_isCompWit (d := 3) (by decide)
      exact hcomp (hq2223 ▸ hqp)
    have hqq : (q : ℚ) ≤ 2222 := by exact_mod_cast hq_le2222
    have hstep : (1 + (q : ℚ)) / (q : ℚ) ≤ (4196191 / 4194304 : ℚ) := by linarith
    rw [div_le_iff₀ hq_pos] at hstep
    linarith
  have hmod2 : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n →
      q ∈ S ∧ Even (n.factorization q) ∧ wlb ≤ q := by
    intro q hqp hq2 hq5 hqm3 hqn
    have hv3 : n.factorization 3 = 1 := hK0_v1 3 (by simp [K0])
    have hv5 : n.factorization 5 = 1 := hK0_v1 5 (by simp [K0])
    have hev : Even (n.factorization q) := by
      by_contra hnot
      have hodd := Nat.not_even_iff_odd.mp hnot
      have h3d : 3 ∣ 1 + q ^ n.factorization q := by
        have h1 : q + 1 ∣ q ^ n.factorization q + 1 := by simpa using hodd.nat_add_dvd_pow_add_pow q 1
        have h3q : 3 ∣ q + 1 := Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hqm3])
        simpa [add_comm] using dvd_trans h3q h1
      have hqeq5 := simple_unique_supplier h prime_3 (by norm_num) hv3
        (Nat.mem_primeFactors.mpr ⟨hqp, hqn, hpos.ne'⟩) (hK0_pf (by simp [K0] : 5 ∈ K0)) h3d
        (by rw [hv5]; decide)
      exact hq5 hqeq5
    have hv_ge2 : 2 ≤ n.factorization q := by
      have hv_pos : 1 ≤ n.factorization q := hqp.factorization_pos_of_dvd hpos.ne' hqn
      obtain ⟨k, hk⟩ := hev
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [hk] at hv_pos; norm_num at hv_pos
      · rw [hk]; exact Nat.add_le_add hkpos hkpos
    have hqS : q ∈ S := (hS q).mpr ⟨hqp, hq2, (hqp.pow_dvd_iff_le_factorization hpos.ne').mpr hv_ge2⟩
    have hqne39 : q ≠ 3967 := fun heq => by rw [heq] at hqm3; exact absurd hqm3 (by decide)
    exact ⟨hqS, hev, hother q (Finset.mem_erase.mpr ⟨hqne39, hqS⟩)⟩
  exact ⟨hall2224, hmod2⟩

private lemma setup_P_div_even3967 {n : ℕ} {S P : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hall2224 : ∀ q : ℕ, q.Prime → q ∣ n → q < 2224 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hpos : 0 < n)
    (hK0_pf : ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) ⊆ n.primeFactors)
    (hK0_v1 : ∀ q ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), n.factorization q = 1)
    (hP_def : P = n.primeFactors \ insert 2 (({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) ∪ S))
    (hP_sub : P ⊆ n.primeFactors)
    (hP_v1 : ∀ p ∈ P, n.factorization p = 1)
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 2224 ≤ p ∧ p % 3 = 1 ∧ p ≠ 3967) :
    (∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 31 ≤ r) ∧
    (∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      r ∈ P ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r ∈ S) ∧
    (∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂) ∧
    (∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1) := by
  have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := (up_balance_nat h).2
  have hv31 : n.factorization 31 = 1 := hK0_v1 31 (by simp)
  have hv5 : n.factorization 5 = 1 := hK0_v1 5 (by simp)
  have hv7 : n.factorization 7 = 1 := hK0_v1 7 (by simp)
  have hv19 : n.factorization 19 = 1 := hK0_v1 19 (by simp)
  have hv223 : n.factorization 223 = 1 := hK0_v1 223 (by simp)
  have hv607 : n.factorization 607 = 1 := hK0_v1 607 (by simp)
  have hP_odd31 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 31 ≤ r := by
    intro p hp r hrp hr2 hrdvd
    have hpI := hP_prop p hp
    have hpv1 := hP_v1 p hp
    have hpdvd2n : p + 1 ∣ 2 * n := by
      have := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) (hP_sub hp)
      rw [hbal, hpv1, pow_one, add_comm] at this; exact this
    have hrn : r ∣ n := by
      rcases hrp.dvd_mul.mp (dvd_trans hrdvd hpdvd2n) with hr2' | hrn
      · exact (hr2 ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp hr2')).elim
      · exact hrn
    by_contra hlt
    have hr31 : r < 31 := lt_of_not_ge hlt
    rcases hall2224 r hrp hrn (lt_trans hr31 (by norm_num)) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hr2 rfl
    · have h3p : (p + 1) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp hrdvd
      have h2 : (p + 1) % 3 = 2 := by rw [Nat.add_mod, hpI.2.2.1]
      rw [h3p] at h2; norm_num at h2
    · have h5 := simple_unique_supplier h prime_5 (by norm_num) hv5 (hP_sub hp)
        (hK0_pf (by simp : 19 ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ)))
        (by rw [hpv1, pow_one, add_comm]; exact hrdvd) (by rw [hv19]; decide)
      have h22 := hpI.2.1; rw [h5] at h22; norm_num at h22
    · have h7 := simple_unique_supplier h prime_7 (by norm_num) hv7 (hP_sub hp)
        (hK0_pf (by simp : 223 ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ)))
        (by rw [hpv1, pow_one, add_comm]; exact hrdvd) (by rw [hv223]; decide)
      have h22 := hpI.2.1; rw [h7] at h22; norm_num at h22
    · have h19 := simple_unique_supplier h prime_19 (by norm_num) hv19 (hP_sub hp)
        (hK0_pf (by simp : 607 ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ)))
        (by rw [hpv1, pow_one, add_comm]; exact hrdvd) (by rw [hv607]; decide)
      have h22 := hpI.2.1; rw [h19] at h22; norm_num at h22
    · exact absurd hr31 (by decide)
    · exact absurd hr31 (by decide)
    · exact absurd hr31 (by decide)
  have hP_div : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      r ∈ P ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r ∈ S := by
    intro p hp r hrp hr2 hrdvd
    have hpv1 := hP_v1 p hp
    have hpdvd2n : p + 1 ∣ 2 * n := by
      have := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) (hP_sub hp)
      rw [hbal, hpv1, pow_one, add_comm] at this; exact this
    have hrn : r ∣ n := by
      rcases hrp.dvd_mul.mp (dvd_trans hrdvd hpdvd2n) with hr2' | hrn
      · exact (hr2 ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp hr2')).elim
      · exact hrn
    have hr31 := hP_odd31 p hp r hrp hr2 hrdvd
    by_cases hrS : r ∈ S
    · exact Or.inr (Or.inr (Or.inr (Or.inr hrS)))
    · by_cases hr31' : r = 31
      · exact Or.inr (Or.inl hr31')
      · by_cases hr223' : r = 223
        · exact Or.inr (Or.inr (Or.inl hr223'))
        · by_cases hr607' : r = 607
          · exact Or.inr (Or.inr (Or.inr (Or.inl hr607')))
          · left
            rw [hP_def]
            refine Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hrp, hrn, hpos.ne'⟩, ?_⟩
            intro hmem
            simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hmem
            rcases hmem with rfl | (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hS'
            · exact hr2 rfl
            · norm_num at hr31
            · norm_num at hr31
            · norm_num at hr31
            · norm_num at hr31
            · exact hr31' rfl
            · exact hr223' rfl
            · exact hr607' rfl
            · exact hrS hS'
  have hP_uniq : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂ := by
    intro q hq p₁ hp₁ p₂ hp₂ hd₁ hd₂
    have ⟨hqp, hq2, hqv1⟩ : q.Prime ∧ q ≠ 2 ∧ n.factorization q = 1 := by
      rcases hq with hqP | rfl | rfl | rfl
      · exact ⟨(hP_prop q hqP).1, ne_of_gt (lt_of_lt_of_le (by norm_num) (hP_prop q hqP).2.1), hP_v1 q hqP⟩
      · exact ⟨prime_31, by norm_num, hv31⟩
      · exact ⟨prime_223, by norm_num, hv223⟩
      · exact ⟨prime_607, by norm_num, hv607⟩
    exact simple_unique_supplier h hqp hq2 hqv1 (hP_sub hp₁) (hP_sub hp₂)
      (by rw [hP_v1 p₁ hp₁, pow_one, add_comm]; exact hd₁)
      (by rw [hP_v1 p₂ hp₂, pow_one, add_comm]; exact hd₂)
  have hP_sqf : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1 := by
    intro q hq p hp hq2d
    have ⟨hqp, hq2, hqv1⟩ : q.Prime ∧ q ≠ 2 ∧ n.factorization q = 1 := by
      rcases hq with hqP | rfl | rfl | rfl
      · exact ⟨(hP_prop q hqP).1, ne_of_gt (lt_of_lt_of_le (by norm_num) (hP_prop q hqP).2.1), hP_v1 q hqP⟩
      · exact ⟨prime_31, by norm_num, hv31⟩
      · exact ⟨prime_223, by norm_num, hv223⟩
      · exact ⟨prime_607, by norm_num, hv607⟩
    have hpdvd2n : p + 1 ∣ 2 * n := by
      have := Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) (hP_sub hp)
      rw [hbal, hP_v1 p hp, pow_one, add_comm] at this; exact this
    have hq2n : q ^ 2 ∣ n := by
      have hcop : Nat.Coprime (q ^ 2) 2 := (Nat.coprime_two_right.mpr (hqp.odd_of_ne_two hq2)).pow_left 2
      exact hcop.dvd_of_dvd_mul_left (dvd_trans hq2d hpdvd2n)
    have hle := (hqp.pow_dvd_iff_le_factorization hpos.ne').mp hq2n
    rw [hqv1] at hle; norm_num at hle
  exact ⟨hP_odd31, hP_div, hP_uniq, hP_sqf⟩

private lemma mod3_eq_one_of_ne {p : ℕ} (h0 : p % 3 ≠ 0) (h2 : p % 3 ≠ 2) : p % 3 = 1 := by omega

private lemma hv3967_ge4_nat {v : ℕ} (hv2 : 2 ≤ v)
    (hc : v % 8 = 4 ∨ v % 1024 = 512 ∨ 2048 ∣ v) : 4 ≤ v := by
  rcases hc with h8 | h1024 | ⟨k, hk⟩
  · omega
  · omega
  · rcases Nat.eq_zero_or_pos k with rfl | hkpos <;> omega

private lemma ha_split_nat {a : ℕ} (h16 : 16 ∣ a) (hne : a % 64 ≠ 32) :
    (a % 32 = 16 ∧ ∃ m : ℕ, a = 16 * m ∧ Odd m) ∨ 64 ∣ a := by
  obtain ⟨m, hm⟩ := h16
  have h4 : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases h4 with hm0 | hm1 | hm2 | hm3
  · right; exact ⟨m / 4, by omega⟩
  · left; exact ⟨by omega, m, hm, Nat.odd_iff.mpr (by omega)⟩
  · exfalso; apply hne; omega
  · left; exact ⟨by omega, m, hm, Nat.odd_iff.mpr (by omega)⟩

private lemma ltFrac_mono {p : ℕ × ℕ} {a b d : ℕ} (hab : a ≤ b) (h : ltFrac p a d = true) :
    ltFrac p b d = true := by
  simp only [ltFrac, decide_eq_true_eq] at h ⊢
  exact lt_of_lt_of_le h (Nat.mul_le_mul_right p.2 hab)

private lemma card_234_cases {c : ℕ} (h2 : 2 ≤ c) (h4 : c ≤ 4) : c = 2 ∨ c = 3 ∨ c = 4 := by omega

private lemma r3h2r1h2_core {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hz2626 : ∀ z ∈ S, 2626 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h16a : 16 ∣ padicValNat 2 n) (ha64ne : padicValNat 2 n % 64 ≠ 32)
    (h3n : 3 ∣ n) (h5n : 5 ∣ n) (h7n : 7 ∣ n) (h19n : 19 ∣ n)
    (h31n : 31 ∣ n) (h223n : 223 ∣ n) (h607n : 607 ∣ n)
    (h3967S : 3967 ∈ S) (hcard2 : 2 ≤ S.card) (hcard4 : S.card ≤ 4)
    (hother7 : ∀ z ∈ S.erase 3967, 7756 ≤ z)
    (hother15 : 3 ≤ S.card → ∀ z ∈ S.erase 3967, 15292 ≤ z)
    (hv3967_ge4 : 4 ≤ n.factorization 3967)
    (hq0_ex : ∃ q ∈ n.primeFactors, q ∉ ({2, 3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ) ∧
      31 ∣ 1 + q ^ n.factorization q)
    (ha65 : 65 ≤ padicValNat 2 n) :
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2224 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) ∧
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n →
      q ∈ S ∧ Even (n.factorization q) ∧ 15292 ≤ q) ∧
    (-- Case 1: w in S supplies 31 (6 exact cases!)
    (S.card = 3 ∧ 7933 ∣ n ∧ 8191 ∣ n ∧ 16381 ∣ n ∧ 19423 ∣ n ∧
      n.factorization 7933 = 1 ∧ n.factorization 8191 = 1 ∧ n.factorization 16381 = 1 ∧ n.factorization 19423 = 1 ∧
      ((padicValNat 2 n % 32 = 16 ∧ 65537 ∈ S ∧ Even (n.factorization 65537) ∧
        S = {3967, 65537, 21031} ∧ Odd (n.factorization 21031) ∧ 31 ∣ 1 + 21031 ^ n.factorization 21031) ∨
       (64 ∣ padicValNat 2 n ∧ padicValNat 2 n % 4096 ≠ 2048 ∧ padicValNat 2 n % 8192 ≠ 4096 ∧
        ∃ z0 w : ℕ, S = {3967, z0, w} ∧ z0 % 3 = 2 ∧ z0 ∣ 2 ^ padicValNat 2 n + 1 ∧
          Even (n.factorization z0) ∧ 2097153 ≤ z0 ∧ Odd (n.factorization w) ∧ 31 ∣ 1 + w ^ n.factorization w ∧
          w ∈ ({15391, 15619, 16519, 18121, 21031} : Finset ℕ)))) ∨
    -- Case 2: q0 in P, q0 != 63487 supplies 31
    (S.card = 3 ∧ 7933 ∣ n ∧ 8191 ∣ n ∧ 16381 ∣ n ∧ 19423 ∣ n ∧
      n.factorization 7933 = 1 ∧ n.factorization 8191 = 1 ∧ n.factorization 16381 = 1 ∧ n.factorization 19423 = 1 ∧
      (∃ q0 ∈ n.primeFactors, n.factorization q0 = 1 ∧ q0 ≠ 63487 ∧ 31 ∣ q0 + 1) ∧
      ((padicValNat 2 n % 32 = 16 ∧ 65537 ∈ S ∧ Even (n.factorization 65537) ∧
        ∃ w ∈ S, S = {3967, 65537, w} ∧ w ∈ ({20089, 20509, 20641, 20809, 21031, 21169, 21589, 21601, 21859, 22129, 22531, 23011, 23509, 23581, 23929, 24391, 25609, 26029, 27361, 29671, 30781, 35311} : Finset ℕ)) ∨
       (64 ∣ padicValNat 2 n ∧ padicValNat 2 n % 4096 ≠ 2048 ∧ padicValNat 2 n % 8192 ≠ 4096 ∧
        ∃ z0 w : ℕ, S = {3967, z0, w} ∧ z0 % 3 = 2 ∧ z0 ∣ 2 ^ padicValNat 2 n + 1 ∧
          Even (n.factorization z0) ∧ 2097153 ≤ z0 ∧ w ∈ ({15319, 15331, 15349, 15391, 15619, 15661, 15667, 15739, 15787, 15991, 16087, 16189, 16519, 16651, 16729, 17029, 17191, 17449, 17839, 18121, 18451, 18679, 18979, 19141, 20641, 20809, 21031, 21169, 21859, 22531, 23011, 23509, 24391, 25609, 26029} : Finset ℕ)))) ∨
    -- Case 3: 63487 in P supplies 31, a % 32 = 16
    (S.card = 3 ∧ padicValNat 2 n % 32 = 16 ∧ 65537 ∈ S ∧ Even (n.factorization 65537) ∧
      7933 ∣ n ∧ 8191 ∣ n ∧ 16381 ∣ n ∧ 19423 ∣ n ∧ 63487 ∣ n ∧
      n.factorization 7933 = 1 ∧ n.factorization 8191 = 1 ∧ n.factorization 16381 = 1 ∧
      n.factorization 19423 = 1 ∧ n.factorization 63487 = 1 ∧
      ∃ w ∈ S, S = {3967, 65537, w} ∧ w ∈ ({20047, 20089, 20107, 20347, 20407, 20509, 20611, 20641, 20707, 20809, 20947, 21031, 21169, 21187, 21397, 21481, 21589, 21601, 21661, 21787, 21859, 22027, 22051, 22111, 22129, 22147, 22447, 22531, 22717, 22741, 22777, 22921, 23011, 23071, 23131, 23431, 23509, 23581, 23929, 24391, 24517, 24799, 24979, 25189, 25411, 25609, 25621, 25819, 26029, 26041, 26119, 26479, 26701, 27361, 27751, 28549, 28729, 29209, 29221, 29671, 30319, 30781, 30859, 31771, 32191, 32779, 33301, 34939, 35149, 35311} : Finset ℕ)) ∨
    -- Case 4: 63487 in P supplies 31, 64 | a
    (S.card = 3 ∧ 64 ∣ padicValNat 2 n ∧ padicValNat 2 n % 4096 ≠ 2048 ∧ padicValNat 2 n % 8192 ≠ 4096 ∧
      7933 ∣ n ∧ 8191 ∣ n ∧ 16381 ∣ n ∧ 19423 ∣ n ∧ 63487 ∣ n ∧
      n.factorization 7933 = 1 ∧ n.factorization 8191 = 1 ∧ n.factorization 16381 = 1 ∧
      n.factorization 19423 = 1 ∧ n.factorization 63487 = 1 ∧
      ∃ z0 w : ℕ, S = {3967, z0, w} ∧ z0 % 3 = 2 ∧ z0 ∣ 2 ^ padicValNat 2 n + 1 ∧
        Even (n.factorization z0) ∧ 2097153 ≤ z0 ∧ w ∈ ({15319, 15331, 15349, 15391, 15427, 15541, 15619, 15661, 15667, 15679, 15739, 15787, 15937, 15991, 16087, 16189, 16249, 16253, 16267, 16417, 16519, 16651, 16729, 16747, 16879, 16981, 17029, 17107, 17137, 17191, 17257, 17449, 17491, 17659, 17761, 17839, 17989, 18049, 18121, 18217, 18229, 18233, 18397, 18451, 18661, 18679, 18787, 18859, 18979, 19141, 19231, 19417, 19477, 19687, 20089, 20347, 20509, 20641, 20809, 21031, 21169, 21589, 21601, 21859, 22027, 22111, 22129, 22447, 22531, 22741, 23011, 23071, 23509, 23581, 23929, 24391, 25411, 25609, 25621, 26029, 26041, 26119, 26479, 26701, 27361, 29671, 30781, 33301, 35311} : Finset ℕ))) := by
  classical
  have ha_pos : 0 < padicValNat 2 n := lt_of_lt_of_le (by norm_num) ha65
  have h2n : 2 ∣ n := dvd_of_one_le_padicValNat ha_pos
  obtain ⟨hall2224, hmod2_7⟩ := setup_all2224_and_mod2 h hS hz2626 h3n h5n h7n h19n h31n h223n h607n hother7
  have ha_split : (padicValNat 2 n % 32 = 16 ∧ 65537 ∈ S ∧ Even (n.factorization 65537)) ∨
      64 ∣ padicValNat 2 n := by
    rcases ha_split_nat h16a ha64ne with ⟨ha16, m, hm, hodd⟩ | h64
    · left
      have h65d2a : 65537 ∣ 2 ^ padicValNat 2 n + 1 := by
        have h1 : 2 ^ 16 + 1 ∣ (2 ^ 16) ^ m + 1 := by
          have h0 := hodd.nat_add_dvd_pow_add_pow (2 ^ 16) 1
          rwa [one_pow] at h0
        rw [hm, pow_mul]
        exact (show (65537 : ℕ) = 2 ^ 16 + 1 by norm_num) ▸ h1
      have h65n : 65537 ∣ n := by
        rcases prime_65537.dvd_mul.mp (dvd_trans h65d2a (unitary_two_pow_add_one_dvd h ha_pos)) with h2 | hn
        · exact absurd h2 (by decide)
        · exact hn
      have hm65 := hmod2_7 65537 prime_65537 (by decide) (by decide) (by decide) h65n
      exact ⟨ha16, hm65.1, hm65.2.1⟩
    · exact Or.inr h64
  have hcard2_struct : S.card = 2 →
      ∃ z0 : ℕ, S = {3967, z0} ∧ z0 ≠ 3967 ∧ z0 % 3 = 2 ∧ 65537 ≤ z0 := by
    intro h2
    rcases ha_split with ⟨_, h65S, _⟩ | h64
    · have hSeq : S = {3967, 65537} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset h3967S (Finset.singleton_subset_iff.mpr h65S))
        (by rw [Finset.card_pair (by decide : (3967 : ℕ) ≠ 65537), h2])).symm
      exact ⟨65537, hSeq, by decide, by decide, le_rfl⟩
    · obtain ⟨z0, hz0S, hz0m3, hz0_2M, _, _, _⟩ :=
        fermat_z0_ge_2M_of_ferm_uniq h ha_pos h64 (fun q hqp hq2 hq5 hqm3 hqn => (hmod2_7 q hqp hq2 hq5 hqm3 hqn).1)
          (fun q₁ q₂ h1S h1m _ h2S h2m _ => by
            have h1ne : q₁ ≠ 3967 := fun heq => by rw [heq] at h1m; exact absurd h1m (by decide)
            have h2ne : q₂ ≠ 3967 := fun heq => by rw [heq] at h2m; exact absurd h2m (by decide)
            have hE1 : (S.erase 3967).card ≤ 1 := by rw [Finset.card_erase_of_mem h3967S, h2]
            exact Finset.card_le_one.mp hE1 q₁ (Finset.mem_erase.mpr ⟨h1ne, h1S⟩) q₂ (Finset.mem_erase.mpr ⟨h2ne, h2S⟩))
      have hz39 : z0 ≠ 3967 := fun heq => by rw [heq] at hz0m3; exact absurd hz0m3 (by decide)
      have hSeq : S = {3967, z0} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset h3967S (Finset.singleton_subset_iff.mpr hz0S))
        (by rw [Finset.card_pair hz39.symm, h2])).symm
      exact ⟨z0, hSeq, hz39, hz0m3, le_trans (by norm_num) hz0_2M⟩
  have hother : ∀ z ∈ S.erase 3967, 15292 ≤ z := by
    by_cases h3 : 3 ≤ S.card
    · exact hother15 h3
    · have h2 : S.card = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (lt_of_not_ge h3)) hcard2
      obtain ⟨z0, hSeq, hz39, _, hz65⟩ := hcard2_struct h2
      intro z hz
      rw [hSeq, Finset.erase_insert (by simp [hz39.symm]), Finset.mem_singleton] at hz
      subst hz
      exact le_trans (by norm_num) hz65
  have hmod2 : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n →
      q ∈ S ∧ Even (n.factorization q) ∧ 15292 ≤ q := by
    intro q hqp hq2 hq5 hqm3 hqn
    obtain ⟨hqS, hev, _⟩ := hmod2_7 q hqp hq2 hq5 hqm3 hqn
    have hqne39 : q ≠ 3967 := fun heq => by rw [heq] at hqm3; exact absurd hqm3 (by decide)
    exact ⟨hqS, hev, hother q (Finset.mem_erase.mpr ⟨hqne39, hqS⟩)⟩
  refine ⟨hall2224, hmod2, ?_⟩
  obtain ⟨hpos, hbal⟩ := up_balance_nat h
  have hS_prime : ∀ u ∈ S, u.Prime ∧ 3967 ≤ u := fun u hu => by
    refine ⟨((hS u).mp hu).1, ?_⟩
    by_cases h39 : u = 3967
    · rw [h39]
    · exact le_trans (by norm_num) (hother u (Finset.mem_erase.mpr ⟨h39, hu⟩))
  have hS_pf : S ⊆ n.primeFactors := fun u hu => by
    have ⟨hup, _, hu2⟩ := (hS u).mp hu
    exact Nat.mem_primeFactors.mpr ⟨hup, dvd_trans (dvd_pow_self u (by norm_num)) hu2, hpos.ne'⟩
  have hS_v2 : ∀ u ∈ S, 2 ≤ n.factorization u := fun u hu =>
    (((hS u).mp hu).1.pow_dvd_iff_le_factorization hpos.ne').mp ((hS u).mp hu).2.2
  have hS_ne2 : 2 ∉ S := fun h2 => ((hS 2).mp h2).2.1 rfl
  let K0 : Finset ℕ := {3, 5, 7, 19, 31, 223, 607}
  have hK0_pf : K0 ⊆ n.primeFactors := by
    intro q hq; simp only [K0, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨prime_3, h3n, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨prime_5, h5n, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨prime_7, h7n, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨prime_19, h19n, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨prime_31, h31n, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨prime_223, h223n, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨prime_607, h607n, hpos.ne'⟩
  have hK0_disjS : Disjoint K0 S := by
    rw [Finset.disjoint_left]; intro q hq hqS
    have hqge := (hS_prime q hqS).2
    simp only [K0, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hqge
  have hK0_v1 : ∀ q ∈ K0, n.factorization q = 1 := fun q hq => by
    have ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp (hK0_pf hq)
    have hpos_v : 1 ≤ n.factorization q := hqp.factorization_pos_of_dvd hpos.ne' hqd
    have hqNS : q ∉ S := Finset.disjoint_left.mp hK0_disjS hq
    have hqne2 : q ≠ 2 := by
      simp only [K0, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hnot2 : ¬ 2 ≤ n.factorization q := fun h2 =>
      hqNS ((hS q).mpr ⟨hqp, hqne2, (hqp.pow_dvd_iff_le_factorization hpos.ne').mpr h2⟩)
    exact Nat.le_antisymm (Nat.lt_succ_iff.mp (lt_of_not_ge hnot2)) hpos_v
  let P : Finset ℕ := n.primeFactors \ insert 2 (K0 ∪ S)
  have hP_sub : P ⊆ n.primeFactors := Finset.sdiff_subset
  have hP_v1 : ∀ p ∈ P, n.factorization p = 1 := fun p hp => by
    have ⟨hppf, hpN⟩ := Finset.mem_sdiff.mp hp
    have ⟨hpp, hpdvd, _⟩ := Nat.mem_primeFactors.mp hppf
    have hpos_v : 1 ≤ n.factorization p := hpp.factorization_pos_of_dvd hpos.ne' hpdvd
    have hpne2 : p ≠ 2 := fun h2 => hpN (Finset.mem_insert.mpr (Or.inl h2))
    have hpNS : p ∉ S := fun hS' => hpN (Finset.mem_insert.mpr (Or.inr (Finset.mem_union_right _ hS')))
    have hnot2 : ¬ 2 ≤ n.factorization p := fun h2 =>
      hpNS ((hS p).mpr ⟨hpp, hpne2, (hpp.pow_dvd_iff_le_factorization hpos.ne').mpr h2⟩)
    exact Nat.le_antisymm (Nat.lt_succ_iff.mp (lt_of_not_ge hnot2)) hpos_v
  have hP_prop : ∀ p ∈ P, p.Prime ∧ 2224 ≤ p ∧ p % 3 = 1 ∧ p ≠ 3967 := fun p hp => by
    have ⟨hppf, hpN⟩ := Finset.mem_sdiff.mp hp
    have ⟨hpp, hpdvd, _⟩ := Nat.mem_primeFactors.mp hppf
    have hpne2 : p ≠ 2 := fun h2 => hpN (Finset.mem_insert.mpr (Or.inl h2))
    have hpNK0 : p ∉ K0 := fun hK => hpN (Finset.mem_insert.mpr (Or.inr (Finset.mem_union_left _ hK)))
    have hpNS : p ∉ S := fun hS' => hpN (Finset.mem_insert.mpr (Or.inr (Finset.mem_union_right _ hS')))
    have hp2224 : 2224 ≤ p := by
      by_contra hlt
      rcases hall2224 p hpp hpdvd (lt_of_not_ge hlt) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hpne2 rfl
      · exact hpNK0 (by simp [K0])
      · exact hpNK0 (by simp [K0])
      · exact hpNK0 (by simp [K0])
      · exact hpNK0 (by simp [K0])
      · exact hpNK0 (by simp [K0])
      · exact hpNK0 (by simp [K0])
      · exact hpNK0 (by simp [K0])
    have hpm3 : p % 3 = 1 := by
      have hne0 : p % 3 ≠ 0 := fun h0 => by
        have h3 := (Nat.prime_dvd_prime_iff_eq prime_3 hpp).mp (Nat.dvd_of_mod_eq_zero h0)
        rw [← h3] at hp2224; norm_num at hp2224
      have hne2 : p % 3 ≠ 2 := fun h2 => hpNS (hmod2 p hpp
        (ne_of_gt (lt_of_lt_of_le (by norm_num) hp2224))
        (ne_of_gt (lt_of_lt_of_le (by norm_num) hp2224)) h2 hpdvd).1
      exact mod3_eq_one_of_ne hne0 hne2
    exact ⟨hpp, hp2224, hpm3, fun h => hpNS (h ▸ h3967S)⟩
  obtain ⟨hP_odd31, hP_div, hP_uniq, hP_sqf⟩ :=
    setup_P_div_even3967 h hall2224 hpos hK0_pf hK0_v1 rfl hP_sub hP_v1 hP_prop
  -- Prove lower bound on ∏ P using v(3967) >= 4
  have hloP : (4196191 / 4194304 : ℚ) / (100000002 / 100000000 : ℚ) ≤ ∏ p ∈ P, ((p : ℚ) + 1) / p := by
    have hup_rat := up_prod_rat h
    have h2_not : 2 ∉ K0 ∪ S := by
      rw [Finset.mem_union]; rintro (hK | hS')
      · norm_num [K0] at hK
      · exact hS_ne2 hS'
    have hsub_all : insert 2 (K0 ∪ S) ⊆ n.primeFactors := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hKS
      · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hpos.ne'⟩
      · rcases Finset.mem_union.mp hKS with hK | hS'
        · exact hK0_pf hK
        · exact hS_pf hS'
    have hunion : P ∪ insert 2 (K0 ∪ S) = n.primeFactors := Finset.sdiff_union_of_subset hsub_all
    have hdisjP : Disjoint P (insert 2 (K0 ∪ S)) := Finset.sdiff_disjoint
    rw [← hunion, Finset.prod_union hdisjP, Finset.prod_insert h2_not, Finset.prod_union hK0_disjS] at hup_rat
    have hP_eq : ∏ p ∈ P, (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p =
        ∏ p ∈ P, ((p : ℚ) + 1) / p :=
      Finset.prod_congr rfl (fun p hp => by rw [hP_v1 p hp, pow_one, add_comm])
    have hK0_eq : ∏ q ∈ K0, (1 + (q : ℚ) ^ n.factorization q) / (q : ℚ) ^ n.factorization q =
        (8388608 / 4196191 : ℚ) := by
      simp only [K0]
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
          Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
          Finset.prod_singleton,
          hK0_v1 3 (by simp [K0]), hK0_v1 5 (by simp [K0]), hK0_v1 7 (by simp [K0]),
          hK0_v1 19 (by simp [K0]), hK0_v1 31 (by simp [K0]), hK0_v1 223 (by simp [K0]),
          hK0_v1 607 (by simp [K0])]
      norm_num
    have h2_eq : (1 + ((2 : ℕ) : ℚ) ^ n.factorization 2) / ((2 : ℕ) : ℚ) ^ n.factorization 2 =
        (1 + (2 : ℚ) ^ padicValNat 2 n) / (2 : ℚ) ^ padicValNat 2 n := by
      rw [Nat.factorization_def n Nat.prime_two]; norm_num
    rw [hP_eq, hK0_eq, h2_eq] at hup_rat
    have hown := s_own_power_bound_ge4 h3967S hcard4 (le_trans (by norm_num : 64 ≤ 65) ha65) hother hS_v2 hv3967_ge4
    have hP_eq2 : (∏ p ∈ P, ((p : ℚ) + 1) / p) *
        (((1 + (2 : ℚ) ^ padicValNat 2 n) / (2 : ℚ) ^ padicValNat 2 n) *
          ∏ w ∈ S, ((1 + (w : ℚ) ^ n.factorization w) / (w : ℚ) ^ n.factorization w)) =
        (4196191 / 4194304 : ℚ) := by
      linear_combination (4196191 / 8388608 : ℚ) * hup_rat
    rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 100000002 / 100000000)]
    have hP_nn : (0 : ℚ) ≤ ∏ p ∈ P, ((p : ℚ) + 1) / p := Finset.prod_nonneg (fun p hp => by
      have hp0 : (0 : ℚ) < (p : ℚ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) (hP_prop p hp).2.1
      exact div_nonneg (by linarith) hp0.le)
    calc (4196191 / 4194304 : ℚ)
        = (∏ p ∈ P, ((p : ℚ) + 1) / p) * (((1 + (2 : ℚ) ^ padicValNat 2 n) / (2 : ℚ) ^ padicValNat 2 n) *
            ∏ w ∈ S, ((1 + (w : ℚ) ^ n.factorization w) / (w : ℚ) ^ n.factorization w)) := hP_eq2.symm
      _ ≤ (∏ p ∈ P, ((p : ℚ) + 1) / p) * (100000002 / 100000000 : ℚ) :=
          mul_le_mul_of_nonneg_left hown hP_nn
  -- Analyze the unique external supplier q0 of 31
  obtain ⟨q0, hq0_pf, hq0_not, hq0_d31⟩ := hq0_ex
  have hv31 : n.factorization 31 = 1 := hK0_v1 31 (by simp [K0])
  have hq0_odd : Odd (n.factorization q0) := odd_of_dvd_31_pow_add_one hq0_d31
  have hq0_uniq_P : ∀ p ∈ P, 31 ∣ p + 1 → p = q0 := fun p hp hd =>
    simple_unique_supplier h prime_31 (by norm_num) hv31 (hP_sub hp) hq0_pf
      (by rw [hP_v1 p hp, pow_one, add_comm]; exact hd) hq0_d31
  -- Helper to extract (z0, w) and handle both a%32=16 and 64|a given a clean no31 subset P' and cQ0!
  have hS_split_case : ∀ (P' : Finset ℕ) (cQ0 : ℚ) (no607 : Bool),
      P' ⊆ P →
      (∀ p ∈ P', p.Prime ∧ 2224 ≤ p ∧ p % 3 = 1 ∧ p ≠ 3967) →
      (∀ p ∈ P', ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 223 ≤ r) →
      (no607 = true → ∀ p ∈ P', ¬ 607 ∣ p + 1) →
      (∀ p ∈ P', ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r ∈ P' ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r ∈ S) →
      (∀ q : ℕ, (q ∈ P' ∨ q = 31 ∨ q = 223 ∨ q = 607) → ∀ p₁ ∈ P', ∀ p₂ ∈ P', q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂) →
      (∀ q : ℕ, (q ∈ P' ∨ q = 31 ∨ q = 223 ∨ q = 607) → ∀ p ∈ P', ¬ q ^ 2 ∣ p + 1) →
      cQ0 ≤ (if no607 then (37634 / 37633 : ℚ) * (4817024 / 4817022 : ℚ)
        else (63488 / 63487 : ℚ) * (28315202 / 28315200 : ℚ)) →
      (4196191 / 4194304 : ℚ) / (100000002 / 100000000 : ℚ) ≤ cQ0 * ∏ p ∈ P', ((p : ℚ) + 1) / p →
      S.card = 3 ∧
      ((padicValNat 2 n % 32 = 16 ∧ 65537 ∈ S ∧ Even (n.factorization 65537) ∧
        ∃ w ∈ S, S = {3967, 65537, w} ∧ w ≠ 3967 ∧ (65537 : ℕ) ≠ w ∧ 19944 ≤ w) ∨
       (64 ∣ padicValNat 2 n ∧ padicValNat 2 n % 4096 ≠ 2048 ∧ padicValNat 2 n % 8192 ≠ 4096 ∧
        ∃ z0 w : ℕ, S = {3967, z0, w} ∧ z0 ≠ 3967 ∧ w ≠ 3967 ∧ z0 ≠ w ∧
          z0 % 3 = 2 ∧ z0 ∣ 2 ^ padicValNat 2 n + 1 ∧ Even (n.factorization z0) ∧ 2097153 ≤ z0)) := by
    intro P' cQ0 no607 _ hP'_prop hP'_no31 hP'_no607 hP'_div hP'_uniq hP'_sqf hcle hlo'
    have hcard3 : S.card = 3 := by
      rcases card_234_cases hcard2 hcard4 with h2 | h3 | h4
      · obtain ⟨z0, hSeq, hz39, hz0m3, hz65⟩ := hcard2_struct h2
        exact (elim_card2_pure no607 h3967S hSeq hz39 hz0m3 hz65 hS_prime hother hP'_prop hP'_no31 hP'_no607 hP'_div hP'_uniq hP'_sqf hcle hlo').elim
      · exact h3
      · exact (elim_card4_pure no607 h3967S h4 hS_prime hother hprod hP'_prop hP'_no31 hP'_no607 hP'_div hP'_uniq hP'_sqf hcle hlo').elim
    refine ⟨hcard3, ?_⟩
    rcases ha_split with ⟨ha16, h65S, h65ev⟩ | h64
    · left
      have hE_card : (S.erase 3967).card = 2 := by rw [Finset.card_erase_of_mem h3967S, hcard3]
      have h65E : 65537 ∈ S.erase 3967 := Finset.mem_erase.mpr ⟨by decide, h65S⟩
      have hE2_card : ((S.erase 3967).erase 65537).card = 1 := by rw [Finset.card_erase_of_mem h65E, hE_card]
      obtain ⟨w, hw_sing⟩ := Finset.card_eq_one.mp hE2_card
      have hw_mem : w ∈ (S.erase 3967).erase 65537 := by rw [hw_sing]; simp
      have h65w : (65537 : ℕ) ≠ w := (Finset.mem_erase.mp hw_mem).1.symm
      have hwE : w ∈ S.erase 3967 := (Finset.mem_erase.mp hw_mem).2
      have hw39 : w ≠ 3967 := (Finset.mem_erase.mp hwE).1
      have hwS : w ∈ S := (Finset.mem_erase.mp hwE).2
      have hSeq : S = {3967, 65537, w} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset h3967S (Finset.insert_subset h65S (Finset.singleton_subset_iff.mpr hwS)))
        (by rw [Finset.card_insert_of_notMem (by simp [hw39.symm]), Finset.card_pair h65w, hcard3])).symm
      have hw19944 : 19944 ≤ w := by
        have h1 := hprod
        rw [hcard3, hSeq, Finset.prod_insert (by simp [hw39.symm]), Finset.prod_pair h65w] at h1
        push_cast at h1
        have hsub5 : ∀ x : ℚ, x - 2 - 3 = x - 5 := fun x => by ring
        have h1' : (((3967 : ℚ) + 1) / ((3967 : ℚ) - 5)) *
            ((((65537 : ℚ) + 1) / ((65537 : ℚ) - 5)) * (((w : ℚ) + 1) / ((w : ℚ) - 5))) ≤ 2101 / 2097 := by
          simpa only [hsub5] using h1
        exact w_ge_19944_of_65537 (le_trans (by norm_num) (hother w hwE)) h1'
      exact ⟨ha16, h65S, h65ev, w, hwS, hSeq, hw39, h65w, hw19944⟩
    · right
      have hs6 : 6 ≤ padicValNat 2 (padicValNat 2 n) := by
        have h64' : 2 ^ 6 ∣ padicValNat 2 n := by simpa using h64
        have hle := (Nat.prime_two.pow_dvd_iff_le_factorization ha_pos.ne').mp h64'
        rwa [Nat.factorization_def (padicValNat 2 n) Nat.prime_two] at hle
      obtain ⟨z0, hz0S, hz0m3, hz0_2M, hz0_2a, ha4096, ha8192⟩ :=
        fermat_z0_ge_2M_of_ferm_uniq h ha_pos h64 (fun q hqp hq2 hq5 hqm3 hqn => (hmod2 q hqp hq2 hq5 hqm3 hqn).1)
          (fun q₁ q₂ h1S h1m h1F h2S h2m h2F =>
            elim_ferm_two_pure no607 h3967S hcard3 hS_prime hother hP'_prop hP'_no31 hP'_no607 hP'_div hP'_uniq hP'_sqf hcle hlo' hs6 h1S h1m h1F h2S h2m h2F)
      have hz39 : z0 ≠ 3967 := fun heq => by rw [heq] at hz0m3; exact absurd hz0m3 (by decide)
      have hE_card : (S.erase 3967).card = 2 := by rw [Finset.card_erase_of_mem h3967S, hcard3]
      have hzE : z0 ∈ S.erase 3967 := Finset.mem_erase.mpr ⟨hz39, hz0S⟩
      have hE2_card : ((S.erase 3967).erase z0).card = 1 := by rw [Finset.card_erase_of_mem hzE, hE_card]
      obtain ⟨w, hw_sing⟩ := Finset.card_eq_one.mp hE2_card
      have hw_mem : w ∈ (S.erase 3967).erase z0 := by rw [hw_sing]; simp
      have hzw : z0 ≠ w := (Finset.mem_erase.mp hw_mem).1.symm
      have hwE : w ∈ S.erase 3967 := (Finset.mem_erase.mp hw_mem).2
      have hw39 : w ≠ 3967 := (Finset.mem_erase.mp hwE).1
      have hwS : w ∈ S := (Finset.mem_erase.mp hwE).2
      have hSeq : S = {3967, z0, w} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset h3967S (Finset.insert_subset hz0S (Finset.singleton_subset_iff.mpr hwS)))
        (by rw [Finset.card_insert_of_notMem (by simp [hz39.symm, hw39.symm]), Finset.card_pair hzw, hcard3])).symm
      have hz0_ev : Even (n.factorization z0) := by
        have hz0n := (Nat.mem_primeFactors.mp (hS_pf hz0S)).2.1
        exact (hmod2 z0 (hS_prime z0 hz0S).1
          (ne_of_gt (lt_of_lt_of_le (by norm_num) hz0_2M))
          (ne_of_gt (lt_of_lt_of_le (by norm_num) hz0_2M)) hz0m3 hz0n).2.1
      exact ⟨h64, ha4096, ha8192, z0, w, hSeq, hz39, hw39, hzw, hz0m3, hz0_2a, hz0_ev, hz0_2M⟩
  -- NOW SPLIT ON q0 ∈ S vs q0 ∈ P!
  by_cases hq0P : q0 ∈ P
  · -- q0 ∈ P (simple supplier of 31!)
    have hq0_v1 : n.factorization q0 = 1 := hP_v1 q0 hq0P
    have hq0_31 : 31 ∣ q0 + 1 := by rw [hq0_v1, pow_one, add_comm] at hq0_d31; exact hq0_d31
    obtain ⟨L, P', _, hP'_sub, _, hP'_prop, hP'_no31, hP'_div, hP'_uniq, hP'_sqf,
      hprod_split, hcase607, hcase_ne63, hcase_63⟩ :=
      split_at_q0 hS_prime hP_prop hP_odd31 hq0_uniq_P hP_div hP_uniq hP_sqf hq0P hq0_31
    have hP'_nn : (0 : ℚ) ≤ ∏ p ∈ P', ((p : ℚ) + 1) / p := Finset.prod_nonneg (fun p hp => by
      have hp0 : (0 : ℚ) < (p : ℚ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) (hP'_prop p hp).2.1
      exact div_nonneg (by linarith) hp0.le)
    by_cases hd607 : 607 ∣ q0 + 1
    · exfalso
      obtain ⟨hL_le, hP'_no607⟩ := hcase607 hd607
      have hlo' : (4196191 / 4194304 : ℚ) / (100000002 / 100000000 : ℚ) ≤
          ((37634 / 37633 : ℚ) * (4817024 / 4817022 : ℚ)) * ∏ p ∈ P', ((p : ℚ) + 1) / p := by
        rw [hprod_split] at hloP
        exact hloP.trans (mul_le_mul_of_nonneg_right hL_le hP'_nn)
      have ⟨_, hcases⟩ := hS_split_case P' ((37634 / 37633 : ℚ) * (4817024 / 4817022 : ℚ)) true
        hP'_sub hP'_prop hP'_no31 (fun _ => hP'_no607) hP'_div hP'_uniq hP'_sqf (by norm_num) hlo'
      rcases hcases with ⟨_, _, _, w, _, hSeq, hw39, h65w, hw19⟩ | ⟨_, _, _, z0, w, hSeq, hz39, hw39, hzw, hz0m3, _, _, hz0_2M⟩
      · exact elim_no607_pure true h3967S hSeq hS_prime hother (by decide) hw39 h65w (by decide)
          (fun _ => ⟨rfl, hw19⟩) (fun h => by cases h) hP'_prop hP'_no31 hP'_no607 hP'_div hP'_uniq hP'_sqf hlo'
      · exact elim_no607_pure false h3967S hSeq hS_prime hother hz39 hw39 hzw hz0m3
          (fun h => by cases h) (fun _ => hz0_2M) hP'_prop hP'_no31 hP'_no607 hP'_div hP'_uniq hP'_sqf hlo'
    · by_cases hq63 : q0 = 63487
      · -- Case 3 or Case 4: q0 = 63487 ∈ P!
        have hL_le := hcase_63 hq63
        have hlo' : (4196191 / 4194304 : ℚ) / (100000002 / 100000000 : ℚ) ≤
            ((63488 / 63487 : ℚ) * (28315202 / 28315200 : ℚ)) * ∏ p ∈ P', ((p : ℚ) + 1) / p := by
          rw [hprod_split] at hloP; exact hloP.trans (mul_le_mul_of_nonneg_right hL_le hP'_nn)
        have h63d : 63487 ∣ n := (Nat.mem_primeFactors.mp (hq63 ▸ hq0_pf)).2.1
        have h63v1 : n.factorization 63487 = 1 := hq63 ▸ hq0_v1
        obtain ⟨hcard3, hcases⟩ := hS_split_case P' ((63488 / 63487 : ℚ) * (28315202 / 28315200 : ℚ)) false
          hP'_sub hP'_prop hP'_no31 (fun h => by cases h) hP'_div hP'_uniq hP'_sqf (by norm_num) hlo'
        rcases hcases with ⟨ha16, h65S, h65ev, w, hwS, hSeq, hw39, h65w, hw19⟩ |
            ⟨h64, ha4096, ha8192, z0, w, hSeq, hz39, hw39, hzw, hz0m3, hz0_2a, hz0_ev, hz0_2M⟩
        · -- Case 3: 63487, a % 32 = 16
          obtain ⟨h79, h81, h16, h19⟩ := forced_primes_pure true h3967S hSeq hS_prime hother
            (by decide) hw39 h65w (by decide) (fun _ => ⟨rfl, hw19⟩) (fun h => by cases h)
            hP'_prop hP'_no31 hP'_div hP'_uniq hP'_sqf (by norm_num) le_rfl hlo'
          have hw_res := narrow_w_pure true 100002506 surv63A false h3967S hSeq hS_prime hother
            (by decide) hw39 h65w (by decide) (fun _ => ⟨rfl, hw19⟩) (fun h => by cases h)
            hP'_prop hP'_no31 hP'_div hP'_uniq hP'_sqf (by norm_num) le_rfl hlo' (by norm_num)
            certsW_63A_ok (by simpa using certsW2_63A_ok)
          have hw_in : w ∈ ({20047, 20089, 20107, 20347, 20407, 20509, 20611, 20641, 20707, 20809, 20947, 21031, 21169, 21187, 21397, 21481, 21589, 21601, 21661, 21787, 21859, 22027, 22051, 22111, 22129, 22147, 22447, 22531, 22717, 22741, 22777, 22921, 23011, 23071, 23131, 23431, 23509, 23581, 23929, 24391, 24517, 24799, 24979, 25189, 25411, 25609, 25621, 25819, 26029, 26041, 26119, 26479, 26701, 27361, 27751, 28549, 28729, 29209, 29221, 29671, 30319, 30781, 30859, 31771, 32191, 32779, 33301, 34939, 35149, 35311} : Finset ℕ) := by
            rcases hw_res with hmem | ⟨hf, _⟩
            · simp only [surv63A, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false] at hmem
              simp only [Finset.mem_insert, Finset.mem_singleton]
              exact of_decide_eq_true hmem
            · cases hf
          exact Or.inr (Or.inr (Or.inl ⟨hcard3, ha16, h65S, h65ev,
            (Nat.mem_primeFactors.mp (hP_sub (hP'_sub h79))).2.1,
            (Nat.mem_primeFactors.mp (hP_sub (hP'_sub h81))).2.1,
            (Nat.mem_primeFactors.mp (hP_sub (hP'_sub h16))).2.1,
            (Nat.mem_primeFactors.mp (hP_sub (hP'_sub h19))).2.1, h63d,
            hP_v1 7933 (hP'_sub h79), hP_v1 8191 (hP'_sub h81),
            hP_v1 16381 (hP'_sub h16), hP_v1 19423 (hP'_sub h19), h63v1,
            w, hwS, hSeq, hw_in⟩))
        · -- Case 4: 63487, 64 | a
          obtain ⟨h79, h81, h16, h19⟩ := forced_primes_pure false h3967S hSeq hS_prime hother
            hz39 hw39 hzw hz0m3 (fun h => by cases h) (fun _ => hz0_2M)
            hP'_prop hP'_no31 hP'_div hP'_uniq hP'_sqf (by norm_num) le_rfl hlo'
          have hw_res := narrow_w_pure false 100002878 surv63Bm1 true h3967S hSeq hS_prime hother
            hz39 hw39 hzw hz0m3 (fun h => by cases h) (fun _ => hz0_2M)
            hP'_prop hP'_no31 hP'_div hP'_uniq hP'_sqf (by norm_num) le_rfl hlo' (by norm_num)
            (by simpa using certsW_63B_ok) (by simpa using certsW2_63B_ok)
          have hw_in : w ∈ ({15319, 15331, 15349, 15391, 15427, 15541, 15619, 15661, 15667, 15679, 15739, 15787, 15937, 15991, 16087, 16189, 16249, 16253, 16267, 16417, 16519, 16651, 16729, 16747, 16879, 16981, 17029, 17107, 17137, 17191, 17257, 17449, 17491, 17659, 17761, 17839, 17989, 18049, 18121, 18217, 18229, 18233, 18397, 18451, 18661, 18679, 18787, 18859, 18979, 19141, 19231, 19417, 19477, 19687, 20089, 20347, 20509, 20641, 20809, 21031, 21169, 21589, 21601, 21859, 22027, 22111, 22129, 22447, 22531, 22741, 23011, 23071, 23509, 23581, 23929, 24391, 25411, 25609, 25621, 26029, 26041, 26119, 26479, 26701, 27361, 29671, 30781, 33301, 35311} : Finset ℕ) := by
            rcases hw_res with hmem | ⟨_, h162 | h182⟩
            · have hw_m : w ∈ surv63Bm1 := of_decide_eq_true (by simpa [List.contains_eq_mem] using hmem)
              have hmemB : surv63B.contains w = true := List.all_eq_true.mp surv63Bm1_sub_B w hw_m
              simp only [surv63B, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false] at hmemB
              simp only [Finset.mem_insert, Finset.mem_singleton]
              exact of_decide_eq_true hmemB
            · rw [h162]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
            · rw [h182]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
          exact Or.inr (Or.inr (Or.inr ⟨hcard3, h64, ha4096, ha8192,
            (Nat.mem_primeFactors.mp (hP_sub (hP'_sub h79))).2.1,
            (Nat.mem_primeFactors.mp (hP_sub (hP'_sub h81))).2.1,
            (Nat.mem_primeFactors.mp (hP_sub (hP'_sub h16))).2.1,
            (Nat.mem_primeFactors.mp (hP_sub (hP'_sub h19))).2.1, h63d,
            hP_v1 7933 (hP'_sub h79), hP_v1 8191 (hP'_sub h81),
            hP_v1 16381 (hP'_sub h16), hP_v1 19423 (hP'_sub h19), h63v1,
            z0, w, hSeq, hz0m3, hz0_2a, hz0_ev, hz0_2M, hw_in⟩))
      · -- Case 2: q0 ∈ P, q0 ≠ 63487, ¬ 607 ∣ q0 + 1
        have hL_le := hcase_ne63 hd607 hq63
        have hlo' : (4196191 / 4194304 : ℚ) / (100000002 / 100000000 : ℚ) ≤
            (245954 / 245952 : ℚ) * ∏ p ∈ P', ((p : ℚ) + 1) / p := by
          rw [hprod_split] at hloP; exact hloP.trans (mul_le_mul_of_nonneg_right hL_le hP'_nn)
        obtain ⟨hcard3, hcases⟩ := hS_split_case P' (245954 / 245952 : ℚ) false
          hP'_sub hP'_prop hP'_no31 (fun h => by cases h) hP'_div hP'_uniq hP'_sqf (by norm_num) hlo'
        have hq0_wit : ∃ q ∈ n.primeFactors, n.factorization q = 1 ∧ q ≠ 63487 ∧ 31 ∣ q + 1 :=
          ⟨q0, hq0_pf, hq0_v1, hq63, hq0_31⟩
        have hW2_lt : ∀ thr : ℕ, 100003100 ≤ thr →
            certsW2.all (fun c => ltFrac (evalW2 c) thr 100000000) = true := by
          intro thr hthr
          rw [List.all_eq_true]; intro c hc
          exact ltFrac_mono hthr ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp allCertsW2_valid c hc)).2
        rcases hcases with ⟨ha16, h65S, h65ev, w, hwS, hSeq, hw39, h65w, hw19⟩ |
            ⟨h64, ha4096, ha8192, z0, w, hSeq, hz39, hw39, hzw, hz0m3, hz0_2a, hz0_ev, hz0_2M⟩
        · obtain ⟨h79, h81, h16, h19⟩ := forced_primes_pure true h3967S hSeq hS_prime hother
            (by decide) hw39 h65w (by decide) (fun _ => ⟨rfl, hw19⟩) (fun h => by cases h)
            hP'_prop hP'_no31 hP'_div hP'_uniq hP'_sqf (by norm_num) (by norm_num) hlo'
          have hw_res := narrow_w_pure true 100003275 survNe63A false h3967S hSeq hS_prime hother
            (by decide) hw39 h65w (by decide) (fun _ => ⟨rfl, hw19⟩) (fun h => by cases h)
            hP'_prop hP'_no31 hP'_div hP'_uniq hP'_sqf (by norm_num) (by norm_num) hlo' (by norm_num)
            certsW_ne63A_ok (by
              rw [List.all_eq_true]; intro c hc
              have hlt := List.all_eq_true.mp (hW2_lt 100003275 (by decide)) c hc
              simp [hlt])
          have hw_in : w ∈ ({20089, 20509, 20641, 20809, 21031, 21169, 21589, 21601, 21859, 22129, 22531, 23011, 23509, 23581, 23929, 24391, 25609, 26029, 27361, 29671, 30781, 35311} : Finset ℕ) := by
            rcases hw_res with hmem | ⟨hf, _⟩
            · simp only [survNe63A, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false] at hmem
              simp only [Finset.mem_insert, Finset.mem_singleton]
              exact of_decide_eq_true hmem
            · cases hf
          exact Or.inr (Or.inl ⟨hcard3,
            (Nat.mem_primeFactors.mp (hP_sub (hP'_sub h79))).2.1,
            (Nat.mem_primeFactors.mp (hP_sub (hP'_sub h81))).2.1,
            (Nat.mem_primeFactors.mp (hP_sub (hP'_sub h16))).2.1,
            (Nat.mem_primeFactors.mp (hP_sub (hP'_sub h19))).2.1,
            hP_v1 7933 (hP'_sub h79), hP_v1 8191 (hP'_sub h81),
            hP_v1 16381 (hP'_sub h16), hP_v1 19423 (hP'_sub h19),
            hq0_wit, Or.inl ⟨ha16, h65S, h65ev, w, hwS, hSeq, hw_in⟩⟩)
        · obtain ⟨h79, h81, h16, h19⟩ := forced_primes_pure false h3967S hSeq hS_prime hother
            hz39 hw39 hzw hz0m3 (fun h => by cases h) (fun _ => hz0_2M)
            hP'_prop hP'_no31 hP'_div hP'_uniq hP'_sqf (by norm_num) (by norm_num) hlo'
          have hw_res := narrow_w_pure false 100003647 survNe63B false h3967S hSeq hS_prime hother
            hz39 hw39 hzw hz0m3 (fun h => by cases h) (fun _ => hz0_2M)
            hP'_prop hP'_no31 hP'_div hP'_uniq hP'_sqf (by norm_num) (by norm_num) hlo' (by norm_num)
            (by simpa using certsW_ne63B_ok) (by simpa using hW2_lt 100003647 (by decide))
          have hw_in : w ∈ ({15319, 15331, 15349, 15391, 15619, 15661, 15667, 15739, 15787, 15991, 16087, 16189, 16519, 16651, 16729, 17029, 17191, 17449, 17839, 18121, 18451, 18679, 18979, 19141, 20641, 20809, 21031, 21169, 21859, 22531, 23011, 23509, 24391, 25609, 26029} : Finset ℕ) := by
            rcases hw_res with hmem | ⟨hf, _⟩
            · simp only [survNe63B, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false] at hmem
              simp only [Finset.mem_insert, Finset.mem_singleton]
              exact of_decide_eq_true hmem
            · cases hf
          exact Or.inr (Or.inl ⟨hcard3,
            (Nat.mem_primeFactors.mp (hP_sub (hP'_sub h79))).2.1,
            (Nat.mem_primeFactors.mp (hP_sub (hP'_sub h81))).2.1,
            (Nat.mem_primeFactors.mp (hP_sub (hP'_sub h16))).2.1,
            (Nat.mem_primeFactors.mp (hP_sub (hP'_sub h19))).2.1,
            hP_v1 7933 (hP'_sub h79), hP_v1 8191 (hP'_sub h81),
            hP_v1 16381 (hP'_sub h16), hP_v1 19423 (hP'_sub h19),
            hq0_wit, Or.inr ⟨h64, ha4096, ha8192, z0, w, hSeq, hz0m3, hz0_2a, hz0_ev, hz0_2M, hw_in⟩⟩)
  · -- Case 1: q0 ∉ P => q0 ∈ S! (no31 = true on ALL of P!)
    have hq0S : q0 ∈ S := by
      by_contra hNS
      apply hq0P
      refine Finset.mem_sdiff.mpr ⟨hq0_pf, fun hmem => ?_⟩
      simp only [K0, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hmem
      rcases hmem with rfl | (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hS'
      · exact hq0_not (by simp)
      · exact hq0_not (by simp)
      · exact hq0_not (by simp)
      · exact hq0_not (by simp)
      · exact hq0_not (by simp)
      · exact hq0_not (by simp)
      · exact hq0_not (by simp)
      · exact hq0_not (by simp)
      · exact hNS hS'
    have hP_no31 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 223 ≤ r := by
      intro p hp r hrp hr2 hrd
      rcases hP_div p hp r hrp hr2 hrd with hP' | rfl | rfl | rfl | hS'
      · exact le_trans (by norm_num) (hP_prop r hP').2.1
      · exact (hq0P (hq0_uniq_P p hp hrd ▸ hp)).elim
      · exact le_rfl
      · norm_num
      · exact le_trans (by norm_num) (hS_prime r hS').2
    have hlo1 : (4196191 / 4194304 : ℚ) / (100000002 / 100000000 : ℚ) ≤ (1 : ℚ) * ∏ p ∈ P, ((p : ℚ) + 1) / p := by
      simpa using hloP
    obtain ⟨hcard3, hcases⟩ := hS_split_case P 1 false (Subset.refl P) hP_prop hP_no31 (fun h => by cases h) hP_div hP_uniq hP_sqf
      (by norm_num) hlo1
    have hW2_lt : ∀ thr : ℕ, 100003100 ≤ thr →
        certsW2.all (fun c => ltFrac (evalW2 c) thr 100000000) = true := by
      intro thr hthr
      rw [List.all_eq_true]; intro c hc
      exact ltFrac_mono hthr ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp allCertsW2_valid c hc)).2
    rcases hcases with ⟨ha16, h65S, h65ev, w, hwS, hSeq, hw39, h65w, hw19⟩ |
        ⟨h64, ha4096, ha8192, z0, w, hSeq, hz39, hw39, hzw, hz0m3, hz0_2a, hz0_ev, hz0_2M⟩
    · -- Case 1A: a % 32 = 16, q0 = w ∈ {20809, 21031, 22531, 23011, 24391} -> w = 21031!
      have hq0_eq_w : q0 = w := by
        rw [hSeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hq0S
        rcases hq0S with rfl | rfl | rfl
        · exact (hq0_not (by simp)).elim
        · exact (Nat.not_odd_iff_even.mpr h65ev hq0_odd).elim
        · rfl
      obtain ⟨h79, h81, h16, h19⟩ := forced_primes_pure true h3967S hSeq hS_prime hother
        (by decide) hw39 h65w (by decide) (fun _ => ⟨rfl, hw19⟩) (fun h => by cases h)
        hP_prop hP_no31 hP_div hP_uniq hP_sqf (by norm_num) (by norm_num) hlo1
      have hw_res := narrow_w_pure true 100004088 survNo31A false h3967S hSeq hS_prime hother
        (by decide) hw39 h65w (by decide) (fun _ => ⟨rfl, hw19⟩) (fun h => by cases h)
        hP_prop hP_no31 hP_div hP_uniq hP_sqf (by norm_num) (by norm_num) hlo1 (by norm_num)
        certsW_no31A_ok (by
          rw [List.all_eq_true]; intro c hc
          have hlt := List.all_eq_true.mp (hW2_lt 100004088 (by decide)) c hc
          simp [hlt])
      have hw_5 : w ∈ ({20809, 21031, 22531, 23011, 24391} : Finset ℕ) := by
        rcases hw_res with hmem | ⟨hf, _⟩
        · simp only [survNo31A, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false] at hmem
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact of_decide_eq_true hmem
        · cases hf
      have hw_odd : Odd (n.factorization w) := hq0_eq_w ▸ hq0_odd
      have hw_31 : 31 ∣ 1 + w ^ n.factorization w := hq0_eq_w ▸ hq0_d31
      have hw15m := pow15_mod31_of_dvd (hS_prime w hwS).1 (lt_of_lt_of_le (by norm_num) (hS_prime w hwS).2) hw_31
      have hw_21031 : w = 21031 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_5
        rcases hw_5 with rfl | rfl | rfl | rfl | rfl
        · exact absurd hw15m (by decide)
        · rfl
        · exact absurd hw15m (by decide)
        · exact absurd hw15m (by decide)
        · exact absurd hw15m (by decide)
      exact Or.inl ⟨hcard3,
        (Nat.mem_primeFactors.mp (hP_sub h79)).2.1,
        (Nat.mem_primeFactors.mp (hP_sub h81)).2.1,
        (Nat.mem_primeFactors.mp (hP_sub h16)).2.1,
        (Nat.mem_primeFactors.mp (hP_sub h19)).2.1,
        hP_v1 7933 h79, hP_v1 8191 h81, hP_v1 16381 h16, hP_v1 19423 h19,
        Or.inl ⟨ha16, h65S, h65ev, hw_21031 ▸ hSeq, hw_21031 ▸ hw_odd, hw_21031 ▸ hw_31⟩⟩
    · -- Case 1B: 64 | a, q0 = w ∈ {15391, 15619, 16519, 18121, 21031}!
      have hq0_eq_w : q0 = w := by
        rw [hSeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hq0S
        rcases hq0S with rfl | rfl | rfl
        · exact (hq0_not (by simp)).elim
        · exact (Nat.not_odd_iff_even.mpr hz0_ev hq0_odd).elim
        · rfl
      obtain ⟨h79, h81, h16, h19⟩ := forced_primes_pure false h3967S hSeq hS_prime hother
        hz39 hw39 hzw hz0m3 (fun h => by cases h) (fun _ => hz0_2M)
        hP_prop hP_no31 hP_div hP_uniq hP_sqf (by norm_num) (by norm_num) hlo1
      have hw_res := narrow_w_pure false 100004460 survNo31B false h3967S hSeq hS_prime hother
        hz39 hw39 hzw hz0m3 (fun h => by cases h) (fun _ => hz0_2M)
        hP_prop hP_no31 hP_div hP_uniq hP_sqf (by norm_num) (by norm_num) hlo1 (by norm_num)
        (by simpa using certsW_no31B_ok) (by simpa using hW2_lt 100004460 (by decide))
      have hw_9 : w ∈ ({15391, 15619, 16519, 16651, 17029, 17839, 18121, 21031, 22531} : Finset ℕ) := by
        rcases hw_res with hmem | ⟨hf, _⟩
        · simp only [survNo31B, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false] at hmem
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact of_decide_eq_true hmem
        · cases hf
      have hw_odd : Odd (n.factorization w) := hq0_eq_w ▸ hq0_odd
      have hw_31 : 31 ∣ 1 + w ^ n.factorization w := hq0_eq_w ▸ hq0_d31
      have hw15m := pow15_mod31_of_dvd (hS_prime w (by rw [hSeq]; simp)).1
        (lt_of_lt_of_le (by norm_num) (hS_prime w (by rw [hSeq]; simp)).2) hw_31
      have hw_5 : w ∈ ({15391, 15619, 16519, 18121, 21031} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_9 ⊢
        rcases hw_9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact absurd hw15m (by decide)
        · exact absurd hw15m (by decide)
        · exact absurd hw15m (by decide)
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        · exact absurd hw15m (by decide)
      exact Or.inl ⟨hcard3,
        (Nat.mem_primeFactors.mp (hP_sub h79)).2.1,
        (Nat.mem_primeFactors.mp (hP_sub h81)).2.1,
        (Nat.mem_primeFactors.mp (hP_sub h16)).2.1,
        (Nat.mem_primeFactors.mp (hP_sub h19)).2.1,
        hP_v1 7933 h79, hP_v1 8191 h81, hP_v1 16381 h16, hP_v1 19423 h19,
        Or.inr ⟨h64, ha4096, ha8192, z0, w, hSeq, hz0m3, hz0_2a, hz0_ev, hz0_2M, hw_odd, hw_31, hw_5⟩⟩


/- ### Bridge from R2.H2 to r3h2r1h2_core -/

private lemma r2h2_ge2_of_pos_even {e : ℕ} (hp : 0 < e) (hev : Even e) : 2 ≤ e := by
  obtain ⟨k, hk⟩ := hev
  omega

private lemma r2h2_card_and_2626 {S : Finset ℕ}
    (h3967S : 3967 ∈ S) (hcard2 : 2 ≤ S.card)
    (hA : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    S.card ≤ 4 ∧ ∀ z ∈ S, 2626 ≤ z ∧ S.card + 3 ≤ z := by
  have hbd : ∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z := by
    intro z hz
    have hden (u : ℕ) (hu : u ∈ S) : (0 : ℚ) < (u : ℚ) - 2 - (S.card : ℚ) := by
      have h : (S.card : ℚ) + 3 ≤ u := by exact_mod_cast (hA u hu).2
      linarith
    have hge1 (u : ℕ) (hu : u ∈ S) : (1 : ℚ) ≤ ((u : ℚ) + 1) / ((u : ℚ) - 2 - (S.card : ℚ)) := by
      rw [le_div_iff₀ (hden u hu)]
      have hc : (0 : ℚ) ≤ S.card := Nat.cast_nonneg _
      linarith
    have hsub : ({z} : Finset ℕ) ⊆ S := Finset.singleton_subset_iff.mpr hz
    have h1 := Finset.prod_le_prod_of_subset_of_one_le
      (f := fun u : ℕ => ((u : ℚ) + 1) / ((u : ℚ) - 2 - (S.card : ℚ))) hsub
      (fun u hu => zero_le_one.trans (hge1 u (hsub hu))) (fun u hu _ => hge1 u hu)
    rw [Finset.prod_singleton] at h1
    have h2 := (div_le_iff₀ (hden z hz)).mp (h1.trans hprod)
    exact_mod_cast (show (2101 : ℚ) * (S.card : ℚ) + 6299 ≤ 4 * (z : ℚ) by linarith)
  have hc4 : S.card ≤ 4 := by
    have := hbd 3967 h3967S
    omega
  refine ⟨hc4, fun z hz => ⟨?_, (hA z hz).2⟩⟩
  have := hbd z hz
  omega

private lemma r2h2_pair_floor {S : Finset ℕ} {m z : ℕ}
    (h3967S : 3967 ∈ S) (hz : z ∈ S.erase 3967) (hm : m ≤ S.card)
    (hA : ∀ u ∈ S, 128 ≤ u ∧ S.card + 3 ≤ u)
    (hprod : ∏ u ∈ S, (((u : ℚ) + 1) / ((u : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    (((3967 : ℚ) + 1) / ((3967 : ℚ) - 2 - (m : ℚ))) *
      (((z : ℚ) + 1) / ((z : ℚ) - 2 - (m : ℚ))) ≤ 2101 / 2097 := by
  obtain ⟨hzne, hzS⟩ := Finset.mem_erase.mp hz
  have hden (u : ℕ) (hu : u ∈ S) : (0 : ℚ) < (u : ℚ) - 2 - (S.card : ℚ) := by
    have h : (S.card : ℚ) + 3 ≤ u := by exact_mod_cast (hA u hu).2
    linarith
  have hge1 (u : ℕ) (hu : u ∈ S) : (1 : ℚ) ≤ ((u : ℚ) + 1) / ((u : ℚ) - 2 - (S.card : ℚ)) := by
    rw [le_div_iff₀ (hden u hu)]
    have hc : (0 : ℚ) ≤ S.card := Nat.cast_nonneg _
    linarith
  have hgrow (u : ℕ) (hu : u ∈ S) :
      ((u : ℚ) + 1) / ((u : ℚ) - 2 - (m : ℚ)) ≤ ((u : ℚ) + 1) / ((u : ℚ) - 2 - (S.card : ℚ)) := by
    apply div_le_div_of_nonneg_left (by positivity) (hden u hu)
    have hmq : (m : ℚ) ≤ S.card := by exact_mod_cast hm
    linarith
  have hnn : (0 : ℚ) ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - (m : ℚ)) := by
    have hmq : (m : ℚ) ≤ S.card := by exact_mod_cast hm
    exact div_nonneg (by positivity) (by linarith [hden z hzS])
  have hsub : ({3967, z} : Finset ℕ) ⊆ S :=
    Finset.insert_subset h3967S (Finset.singleton_subset_iff.mpr hzS)
  have hb := Finset.prod_le_prod_of_subset_of_one_le
    (f := fun u : ℕ => ((u : ℚ) + 1) / ((u : ℚ) - 2 - (S.card : ℚ))) hsub
    (fun u hu => zero_le_one.trans (hge1 u (hsub hu))) (fun u hu _ => hge1 u hu)
  rw [Finset.prod_pair hzne.symm] at hb
  exact (mul_le_mul (hgrow 3967 h3967S) (hgrow z hzS) hnn
    (zero_le_one.trans (hge1 3967 h3967S))).trans (hb.trans hprod)

private lemma r2h2_other_floors {S : Finset ℕ}
    (h3967S : 3967 ∈ S) (hcard2 : 2 ≤ S.card)
    (hA : ∀ u ∈ S, 128 ≤ u ∧ S.card + 3 ≤ u)
    (hprod : ∏ u ∈ S, (((u : ℚ) + 1) / ((u : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    (∀ z ∈ S.erase 3967, 7756 ≤ z) ∧ (3 ≤ S.card → ∀ z ∈ S.erase 3967, 15292 ≤ z) := by
  refine ⟨fun z hz => ?_, fun h3 z hz => ?_⟩
  · have h1 := r2h2_pair_floor h3967S hz hcard2 hA hprod
    have hz128 : (128 : ℚ) ≤ (z : ℚ) := by exact_mod_cast (hA z (Finset.mem_erase.mp hz).2).1
    have hp : (0 : ℚ) < (z : ℚ) - 2 - ((2 : ℕ) : ℚ) := by norm_num; linarith
    rw [← mul_div_assoc, div_le_iff₀ hp] at h1
    by_contra hlt
    have hle : (z : ℚ) ≤ 7755 := by exact_mod_cast (show z ≤ 7755 by omega)
    norm_num at h1
    linarith
  · have h1 := r2h2_pair_floor h3967S hz h3 hA hprod
    have hz128 : (128 : ℚ) ≤ (z : ℚ) := by exact_mod_cast (hA z (Finset.mem_erase.mp hz).2).1
    have hp : (0 : ℚ) < (z : ℚ) - 2 - ((3 : ℕ) : ℚ) := by norm_num; linarith
    rw [← mul_div_assoc, div_le_iff₀ hp] at h1
    by_contra hlt
    have hle : (z : ℚ) ≤ 15291 := by exact_mod_cast (show z ≤ 15291 by omega)
    norm_num at h1
    linarith

private lemma r2h2_dvd4_of_even_ne2 {e : ℕ} (hev : Even e) (hne : e % 4 ≠ 2) : 4 ∣ e := by
  obtain ⟨k, hk⟩ := hev
  omega

private lemma r2h2_ge4_of_pos_dvd4 {e : ℕ} (hp : 0 < e) (hd : 4 ∣ e) : 4 ≤ e := by
  obtain ⟨k, hk⟩ := hd
  omega

private lemma r2h2_simple_lt_2626 {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hz2626 : ∀ z ∈ S, 2626 ≤ z ∧ S.card + 3 ≤ z)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ n) (hlt : p < 2626) :
    n.factorization p = 1 := by
  have hpos := hp.factorization_pos_of_dvd h.2.ne' hd
  by_contra hne
  have hge2 : 2 ≤ n.factorization p := by omega
  have hpS : p ∈ S := (hS p).mpr ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization h.2.ne').mpr hge2⟩
  exact absurd (hz2626 p hpS).1 (not_le_of_gt hlt)

private lemma r2h2_dvd4_v3967 {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hz2626 : ∀ z ∈ S, 2626 ≤ z ∧ S.card + 3 ≤ z)
    (h5n : 5 ∣ n) (h19n : 19 ∣ n) (h3967n : 3967 ∣ n)
    (hev : Even (n.factorization 3967)) :
    4 ∣ n.factorization 3967 ∧ 4 ≤ n.factorization 3967 := by
  have hne2 : n.factorization 3967 % 4 ≠ 2 := by
    intro hm2
    have h5d : 5 ∣ 1 + 3967 ^ n.factorization 3967 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      have he : n.factorization 3967 = 2 + 4 * (n.factorization 3967 / 4) := by
        rw [← hm2, Nat.mod_add_div]
      rw [he, pow_add, pow_mul, (by decide : (3967 : ZMod 5) ^ 4 = 1), one_pow, mul_one]
      decide
    have hv5 := r2h2_simple_lt_2626 h hS hz2626 prime_5 (by decide) h5n (by decide)
    have hv19 := r2h2_simple_lt_2626 h hS hz2626 prime_19 (by decide) h19n (by decide)
    have hsub : ({19, 3967} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Nat.mem_primeFactors.mpr ⟨prime_19, h19n, h.2.ne'⟩
      · exact Nat.mem_primeFactors.mpr ⟨prime_3967, h3967n, h.2.ne'⟩
    have H := Finset.prod_dvd_prod_of_subset _ _ (fun r => 1 + r ^ n.factorization r) hsub
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h,
        Finset.prod_insert (by decide), Finset.prod_singleton, hv19] at H
    have h25 : 25 ∣ 2 * n := (Nat.mul_dvd_mul (by decide : 5 ∣ 1 + 19 ^ 1) h5d).trans H
    have hn25 : 5 ^ 2 ∣ n := (by decide : Nat.Coprime 25 2).dvd_of_dvd_mul_left h25
    have hle := (prime_5.pow_dvd_iff_le_factorization h.2.ne').mp hn25
    rw [hv5] at hle
    exact absurd hle (by decide)
  have hd4 := r2h2_dvd4_of_even_ne2 hev hne2
  exact ⟨hd4, r2h2_ge4_of_pos_dvd4 (prime_3967.factorization_pos_of_dvd h.2.ne' h3967n) hd4⟩

private lemma r2h2_not_dvd31_two_pow (m : ℕ) : ¬ 31 ∣ 1 + 2 ^ m := by
  intro hd
  have hz : ((1 + 2 ^ m : ℕ) : ZMod 31) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hm : m = m % 5 + 5 * (m / 5) := (Nat.mod_add_div m 5).symm
  rw [hm, pow_add, pow_mul, (by decide : (2 : ZMod 31) ^ 5 = 1), one_pow, mul_one] at hz
  have hlt : m % 5 < 5 := Nat.mod_lt m (by decide)
  generalize m % 5 = r at hlt hz
  interval_cases r <;> revert hz <;> decide

private lemma r2h2_clean_q0 {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hz2626 : ∀ z ∈ S, 2626 ≤ z ∧ S.card + 3 ≤ z)
    (hq0_raw : ∃ q ∈ n.primeFactors, q ≠ 3967 ∧ 31 ∣ 1 + q ^ n.factorization q) :
    ∃ q ∈ n.primeFactors, q ∉ ({2, 3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ) ∧
      31 ∣ 1 + q ^ n.factorization q := by
  obtain ⟨q, hqpf, hq39, hq31⟩ := hq0_raw
  refine ⟨q, hqpf, ?_, hq31⟩
  have hqn := (Nat.mem_primeFactors.mp hqpf).2.1
  intro hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact r2h2_not_dvd31_two_pow (n.factorization 2) hq31
  · rw [r2h2_simple_lt_2626 h hS hz2626 prime_3 (by decide) hqn (by decide)] at hq31; exact absurd hq31 (by decide)
  · rw [r2h2_simple_lt_2626 h hS hz2626 prime_5 (by decide) hqn (by decide)] at hq31; exact absurd hq31 (by decide)
  · rw [r2h2_simple_lt_2626 h hS hz2626 prime_7 (by decide) hqn (by decide)] at hq31; exact absurd hq31 (by decide)
  · rw [r2h2_simple_lt_2626 h hS hz2626 prime_19 (by decide) hqn (by decide)] at hq31; exact absurd hq31 (by decide)
  · rw [r2h2_simple_lt_2626 h hS hz2626 prime_31 (by decide) hqn (by decide)] at hq31; exact absurd hq31 (by decide)
  · rw [r2h2_simple_lt_2626 h hS hz2626 prime_223 (by decide) hqn (by decide)] at hq31; exact absurd hq31 (by decide)
  · rw [r2h2_simple_lt_2626 h hS hz2626 prime_607 (by decide) hqn (by decide)] at hq31; exact absurd hq31 (by decide)
  · exact hq39 rfl

end Erdos1052R2H2R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∈ S → S.card = 3 →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2224 → q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n → q ∈ S ∧ Even (n.factorization q) ∧ 15292 ≤ q) →
    4 ∣ n.factorization 3967 → n.factorization 3967 % 128 ≠ 64 → n.factorization 3967 % 512 ≠ 256 →
    7933 ∣ n → 8191 ∣ n → 16381 ∣ n → 19423 ∣ n →
    n.factorization 7933 = 1 → n.factorization 8191 = 1 → n.factorization 16381 = 1 → n.factorization 19423 = 1 →
    ((padicValNat 2 n % 32 = 16 ∧ 65537 ∈ S ∧ Even (n.factorization 65537) ∧
      S = {3967, 65537, 21031} ∧ Odd (n.factorization 21031) ∧ 31 ∣ 1 + 21031 ^ n.factorization 21031) ∨
     (64 ∣ padicValNat 2 n ∧ padicValNat 2 n % 4096 ≠ 2048 ∧ padicValNat 2 n % 8192 ≠ 4096 ∧
      ∃ z0 w : ℕ, S = {3967, z0, w} ∧ z0 % 3 = 2 ∧ z0 ∣ 2 ^ padicValNat 2 n + 1 ∧
        Even (n.factorization z0) ∧ 2097153 ≤ z0 ∧ Odd (n.factorization w) ∧ 31 ∣ 1 + w ^ n.factorization w ∧
        w ∈ ({15391, 15619, 16519, 18121, 21031} : Finset ℕ))) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∈ S → S.card = 3 →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2224 → q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n → q ∈ S ∧ Even (n.factorization q) ∧ 15292 ≤ q) →
    4 ∣ n.factorization 3967 → n.factorization 3967 % 128 ≠ 64 → n.factorization 3967 % 512 ≠ 256 →
    7933 ∣ n → 8191 ∣ n → 16381 ∣ n → 19423 ∣ n →
    n.factorization 7933 = 1 → n.factorization 8191 = 1 → n.factorization 16381 = 1 → n.factorization 19423 = 1 →
    (∃ q0 ∈ n.primeFactors, n.factorization q0 = 1 ∧ q0 ≠ 63487 ∧ 31 ∣ q0 + 1) →
    ((padicValNat 2 n % 32 = 16 ∧ 65537 ∈ S ∧ Even (n.factorization 65537) ∧
      ∃ w ∈ S, S = {3967, 65537, w} ∧ w ∈ ({20089, 20509, 20641, 20809, 21031, 21169, 21589, 21601, 21859, 22129, 22531, 23011, 23509, 23581, 23929, 24391, 25609, 26029, 27361, 29671, 30781, 35311} : Finset ℕ)) ∨
     (64 ∣ padicValNat 2 n ∧ padicValNat 2 n % 4096 ≠ 2048 ∧ padicValNat 2 n % 8192 ≠ 4096 ∧
      ∃ z0 w : ℕ, S = {3967, z0, w} ∧ z0 % 3 = 2 ∧ z0 ∣ 2 ^ padicValNat 2 n + 1 ∧
        Even (n.factorization z0) ∧ 2097153 ≤ z0 ∧ w ∈ ({15319, 15331, 15349, 15391, 15619, 15661, 15667, 15739, 15787, 15991, 16087, 16189, 16519, 16651, 16729, 17029, 17191, 17449, 17839, 18121, 18451, 18679, 18979, 19141, 20641, 20809, 21031, 21169, 21859, 22531, 23011, 23509, 24391, 25609, 26029} : Finset ℕ))) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∈ S → S.card = 3 →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2224 → q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n → q ∈ S ∧ Even (n.factorization q) ∧ 15292 ≤ q) →
    4 ∣ n.factorization 3967 → n.factorization 3967 % 128 ≠ 64 → n.factorization 3967 % 512 ≠ 256 →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S → Even (n.factorization 65537) →
    7933 ∣ n → 8191 ∣ n → 16381 ∣ n → 19423 ∣ n → 63487 ∣ n →
    n.factorization 7933 = 1 → n.factorization 8191 = 1 → n.factorization 16381 = 1 →
    n.factorization 19423 = 1 → n.factorization 63487 = 1 →
    (∃ w ∈ S, S = {3967, 65537, w} ∧ w ∈ ({20047, 20089, 20107, 20347, 20407, 20509, 20611, 20641, 20707, 20809, 20947, 21031, 21169, 21187, 21397, 21481, 21589, 21601, 21661, 21787, 21859, 22027, 22051, 22111, 22129, 22147, 22447, 22531, 22717, 22741, 22777, 22921, 23011, 23071, 23131, 23431, 23509, 23581, 23929, 24391, 24517, 24799, 24979, 25189, 25411, 25609, 25621, 25819, 26029, 26041, 26119, 26479, 26701, 27361, 27751, 28549, 28729, 29209, 29221, 29671, 30319, 30781, 30859, 31771, 32191, 32779, 33301, 34939, 35149, 35311} : Finset ℕ)) →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∈ S → S.card = 3 →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2224 → q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n → q ∈ S ∧ Even (n.factorization q) ∧ 15292 ≤ q) →
    4 ∣ n.factorization 3967 → n.factorization 3967 % 128 ≠ 64 → n.factorization 3967 % 512 ≠ 256 →
    64 ∣ padicValNat 2 n → padicValNat 2 n % 4096 ≠ 2048 → padicValNat 2 n % 8192 ≠ 4096 →
    7933 ∣ n → 8191 ∣ n → 16381 ∣ n → 19423 ∣ n → 63487 ∣ n →
    n.factorization 7933 = 1 → n.factorization 8191 = 1 → n.factorization 16381 = 1 →
    n.factorization 19423 = 1 → n.factorization 63487 = 1 →
    (∃ z0 w : ℕ, S = {3967, z0, w} ∧ z0 % 3 = 2 ∧ z0 ∣ 2 ^ padicValNat 2 n + 1 ∧
      Even (n.factorization z0) ∧ 2097153 ≤ z0 ∧ w ∈ ({15319, 15331, 15349, 15391, 15427, 15541, 15619, 15661, 15667, 15679, 15739, 15787, 15937, 15991, 16087, 16189, 16249, 16253, 16267, 16417, 16519, 16651, 16729, 16747, 16879, 16981, 17029, 17107, 17137, 17191, 17257, 17449, 17491, 17659, 17761, 17839, 17989, 18049, 18121, 18217, 18229, 18233, 18397, 18451, 18661, 18679, 18787, 18859, 18979, 19141, 19231, 19417, 19477, 19687, 20089, 20347, 20509, 20641, 20809, 21031, 21169, 21589, 21601, 21859, 22027, 22111, 22129, 22447, 22531, 22741, 23011, 23071, 23509, 23581, 23929, 24391, 25411, 25609, 25621, 26029, 26041, 26119, 26479, 26701, 27361, 29671, 30781, 33301, 35311} : Finset ℕ)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max (max (max A1 A2) (max A3 A4)) 64, ?_⟩
  intro n h _ S hS hA hprod _ h3n h5n h7n h19n hres h16a ha64ne h31n _
    h607n h223n _ _ _ _ h3967n hev3967 hnd128 hnd512 hq0_raw _
  rcases le_or_gt (padicValNat 2 n) 64 with hle64 | hgt64
  · exact hle64.trans (le_max_right _ _)
  · have hp3967 : Nat.Prime 3967 := by norm_num
    have h3967S : 3967 ∈ S := (hS 3967).mpr ⟨hp3967, by decide,
      (hp3967.pow_dvd_iff_le_factorization h.2.ne').mpr
        (Erdos1052R2H2R1.r2h2_ge2_of_pos_even (hp3967.factorization_pos_of_dvd h.2.ne' h3967n) hev3967)⟩
    obtain ⟨s, hsS, _, hsm3⟩ :=
      (hres S (Finset.Subset.refl S) (fun z hz => ⟨((hS z).mp hz).1, hA z hz⟩) hprod).1
    have hcard2 : 2 ≤ S.card := by
      have hne : (3967 : ℕ) ≠ s := fun heq => by rw [← heq] at hsm3; exact absurd hsm3 (by decide)
      have hsub : ({3967, s} : Finset ℕ) ⊆ S :=
        Finset.insert_subset h3967S (Finset.singleton_subset_iff.mpr hsS)
      exact (Finset.card_pair hne) ▸ Finset.card_le_card hsub
    obtain ⟨hcard4, hz2626⟩ := Erdos1052R2H2R1.r2h2_card_and_2626 h3967S hcard2 hA hprod
    obtain ⟨hother7, hother15⟩ := Erdos1052R2H2R1.r2h2_other_floors h3967S hcard2 hA hprod
    obtain ⟨hd4, hge4⟩ := Erdos1052R2H2R1.r2h2_dvd4_v3967 h hS hz2626 h5n h19n h3967n hev3967
    have hq0_ex := Erdos1052R2H2R1.r2h2_clean_q0 h hS hz2626 hq0_raw
    obtain ⟨hall2224, hmod2, hres'⟩ := Erdos1052R2H2R1.r3h2r1h2_core h hS hz2626 hprod h16a ha64ne
      h3n h5n h7n h19n h31n h223n h607n h3967S hcard2 hcard4 hother7 hother15 hge4 hq0_ex
      (Nat.succ_le_of_lt hgt64)
    have hallF : ∀ q : ℕ, q.Prime → q ∣ n → q < 2224 → q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ) :=
      fun q hqp hqn hlt => by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact hall2224 q hqp hqn hlt
    rcases hres' with
      ⟨hc3, h79, h81, h16, h19, hv79, hv81, hv16, hv19, hwin⟩ |
      ⟨hc3, h79, h81, h16, h19, hv79, hv81, hv16, hv19, hq0w, hwin⟩ |
      ⟨hc3, ha16, h65S, h65ev, h79, h81, h16, h19, h63, hv79, hv81, hv16, hv19, hv63, hwin⟩ |
      ⟨hc3, h64, ha4096, ha8192, h79, h81, h16, h19, h63, hv79, hv81, hv16, hv19, hv63, hwin⟩
    · exact (h1 n h S hS h3n h5n h7n h19n h31n h223n h607n h3967S hc3 hallF hmod2 hd4 hnd128 hnd512
        h79 h81 h16 h19 hv79 hv81 hv16 hv19 hwin).trans
        (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
    · exact (h2 n h S hS h3n h5n h7n h19n h31n h223n h607n h3967S hc3 hallF hmod2 hd4 hnd128 hnd512
        h79 h81 h16 h19 hv79 hv81 hv16 hv19 hq0w hwin).trans
        (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
    · exact (h3 n h S hS h3n h5n h7n h19n h31n h223n h607n h3967S hc3 hallF hmod2 hd4 hnd128 hnd512
        ha16 h65S h65ev h79 h81 h16 h19 h63 hv79 hv81 hv16 hv19 hv63 hwin).trans
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
    · exact (h4 n h S hS h3n h5n h7n h19n h31n h223n h607n h3967S hc3 hallF hmod2 hd4 hnd128 hnd512
        h64 ha4096 ha8192 h79 h81 h16 h19 h63 hv79 hv81 hv16 hv19 hv63 hwin).trans
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1
