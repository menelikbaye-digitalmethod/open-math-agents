import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R1

-- Proof of CollatzConjecture.collatz_conjecture.R3.H1.R2.H2.R1.H1 (Korec's 1994 theorem)
-- Credit: @Twalways

/-!
# Korec's 1994 Power-Law Contraction Theorem (`collatzStep^[i] n < n^(4/5)` for natural density 1)

We prove unconditionally that the set of integers `n >= 2` whose Collatz orbit never drops
strictly below `n^(4/5)` (i.e. `∀ i, n^4 <= (collatzStep^[i] n)^5`) has natural density `0`:

1. **Exact sharp iterate bound**: for every `k, n : ℕ`,
   `2 ^ k * T^[k] n <= 3 ^ ocount k n * n + 2 ^ k * 3 ^ ocount k n * k`,
   hence `T^[k] n <= (k + 1) * 3 ^ ocount k n` whenever `n < 2 ^ k`.
2. **Terras's parity-vector bijection**: `pcode k : Finset.range (2 ^ k) -> Finset.range (2 ^ k)`
   is bijective, so `ocount k` has the exact binomial distribution of `popcount k`.
3. **Exact integer variance & Chebyshev concentration**:
   `∑ w < 2^k, (2 * popcount k w - k)^2 = k * 2^k` implies
   `k * #{n < 2^k | 251 * k < 500 * ocount k n} <= 62500 * 2^k`.
4. **Power-law contraction at `4/5 > log_4 3`**: since `3 ^ 251 < 2 ^ 398 < 2 ^ 400`, setting
   `k = Nat.log 2 X + 1` makes `(T^[k] n)^5 < n^4` for all `n >= X / (4 * d)` outside the
   vanishing exceptional set `251 * k < 500 * ocount k n`.
-/

open CollatzConjecture

private def T (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

private lemma T_is_collatz_iter (n : ℕ) : ∃ s : ℕ, collatzStep^[s] n = T n := by
  unfold T
  by_cases h : n % 2 = 0
  · refine ⟨1, ?_⟩
    have he : Even n := Nat.even_iff.mpr h
    simp [collatzStep, he, h]
  · refine ⟨2, ?_⟩
    have ho : ¬ Even n := by rw [Nat.even_iff]; exact h
    have hs1 : collatzStep n = 3 * n + 1 := by simp [collatzStep, ho]
    have he1 : Even (3 * n + 1) := Nat.even_iff.mpr (by omega)
    have hs2 : collatzStep (3 * n + 1) = (3 * n + 1) / 2 := by simp [collatzStep, he1]
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, hs1, hs2, if_neg h]

private lemma T_iter_is_collatz_iter (k : ℕ) : ∀ n : ℕ, ∃ s : ℕ, collatzStep^[s] n = T^[k] n := by
  induction k with
  | zero => intro n; exact ⟨0, rfl⟩
  | succ k ih =>
    intro n
    obtain ⟨s1, hs1⟩ := T_is_collatz_iter n
    obtain ⟨s2, hs2⟩ := ih (T n)
    refine ⟨s2 + s1, ?_⟩
    rw [Function.iterate_add_apply, hs1, hs2, Function.iterate_succ_apply]

private def pcode : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => n % 2 + 2 * pcode k (T n)

private def ocount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => n % 2 + ocount k (T n)

private def popcount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, w => w % 2 + popcount k (w / 2)

private lemma pcode_lt : ∀ k n : ℕ, pcode k n < 2 ^ k
  | 0, _ => by simp [pcode]
  | k + 1, n => by
    simp only [pcode]
    have ih := pcode_lt k (T n)
    rw [pow_succ']
    omega

private lemma popcount_pcode : ∀ k n : ℕ, popcount k (pcode k n) = ocount k n
  | 0, _ => rfl
  | k + 1, n => by
    simp only [pcode, popcount, ocount]
    have hmod : (n % 2 + 2 * pcode k (T n)) % 2 = n % 2 := by omega
    have hdiv : (n % 2 + 2 * pcode k (T n)) / 2 = pcode k (T n) := by omega
    rw [hmod, hdiv, popcount_pcode k (T n)]

private lemma T_iter_bound : ∀ k n : ℕ,
    2 ^ k * T^[k] n ≤ 3 ^ ocount k n * n + 2 ^ k * 3 ^ ocount k n * k
  | 0, n => by simp [ocount]
  | k + 1, n => by
    rw [Function.iterate_succ_apply]
    have ih := T_iter_bound k (T n)
    have h2ih : 2 ^ (k + 1) * T^[k] (T n) ≤
        3 ^ ocount k (T n) * (2 * T n) + 2 ^ (k + 1) * 3 ^ ocount k (T n) * k := by
      have hmul := Nat.mul_le_mul_left 2 ih
      have hL : 2 * (2 ^ k * T^[k] (T n)) = 2 ^ (k + 1) * T^[k] (T n) := by
        rw [pow_succ']; ring
      have hR : 2 * (3 ^ ocount k (T n) * T n + 2 ^ k * 3 ^ ocount k (T n) * k) =
          3 ^ ocount k (T n) * (2 * T n) + 2 ^ (k + 1) * 3 ^ ocount k (T n) * k := by
        rw [pow_succ']; ring
      omega
    by_cases he : n % 2 = 0
    · have hTn : 2 * T n = n := by simp [T, he]; omega
      have hoc : ocount (k + 1) n = ocount k (T n) := by simp [ocount, he]
      rw [hTn, ← hoc] at h2ih
      have hinc : 2 ^ (k + 1) * 3 ^ ocount (k + 1) n * k ≤
          2 ^ (k + 1) * 3 ^ ocount (k + 1) n * (k + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    · have ho1 : n % 2 = 1 := by omega
      have hTn : 2 * T n = 3 * n + 1 := by simp [T, he]; omega
      have hoc : ocount (k + 1) n = 1 + ocount k (T n) := by simp [ocount, ho1]
      have h3pow : 3 ^ ocount (k + 1) n = 3 * 3 ^ ocount k (T n) := by
        rw [hoc, pow_add, pow_one]
      have hpow_le : 3 ^ ocount k (T n) ≤ 3 ^ ocount (k + 1) n := by
        rw [h3pow]; omega
      have hterm1 : 3 ^ ocount k (T n) ≤ 2 ^ (k + 1) * 3 ^ ocount (k + 1) n := by
        have h2pos : 1 ≤ 2 ^ (k + 1) := pow_pos (by decide : 0 < 2) (k + 1)
        calc 3 ^ ocount k (T n) ≤ 3 ^ ocount (k + 1) n := hpow_le
          _ = 1 * 3 ^ ocount (k + 1) n := (one_mul _).symm
          _ ≤ 2 ^ (k + 1) * 3 ^ ocount (k + 1) n := Nat.mul_le_mul_right _ h2pos
      have hterm2 : 2 ^ (k + 1) * 3 ^ ocount k (T n) * k ≤
          2 ^ (k + 1) * 3 ^ ocount (k + 1) n * k :=
        Nat.mul_le_mul_right k (Nat.mul_le_mul_left _ hpow_le)
      have hexp : 3 ^ ocount k (T n) * (3 * n + 1) =
          3 ^ ocount (k + 1) n * n + 3 ^ ocount k (T n) := by
        rw [h3pow]; ring
      have hfin : 2 ^ (k + 1) * 3 ^ ocount (k + 1) n +
          2 ^ (k + 1) * 3 ^ ocount (k + 1) n * k =
          2 ^ (k + 1) * 3 ^ ocount (k + 1) n * (k + 1) := by ring
      rw [hTn, hexp] at h2ih
      omega

private lemma T_iter_le_of_lt_two_pow {k n : ℕ} (hn : n < 2 ^ k) :
    T^[k] n ≤ (k + 1) * 3 ^ ocount k n := by
  have hb := T_iter_bound k n
  have h1 : 3 ^ ocount k n * n ≤ 3 ^ ocount k n * 2 ^ k := Nat.mul_le_mul_left _ (le_of_lt hn)
  have h2 : 2 ^ k * T^[k] n ≤ 2 ^ k * ((k + 1) * 3 ^ ocount k n) := by
    have hr : 3 ^ ocount k n * 2 ^ k + 2 ^ k * 3 ^ ocount k n * k =
        2 ^ k * ((k + 1) * 3 ^ ocount k n) := by ring
    omega
  exact Nat.le_of_mul_le_mul_left h2 (pow_pos (by omega) k)

private lemma pcode_add_two_pow_mul (k n q : ℕ) :
    pcode k (n + 2 ^ k * q) = pcode k n := by
  induction k generalizing n q with
  | zero => rfl
  | succ k ih =>
    have hmod : (n + 2 ^ (k + 1) * q) % 2 = n % 2 := by
      rw [pow_succ', mul_assoc]; omega
    by_cases he : n % 2 = 0
    · have he' : (n + 2 ^ (k + 1) * q) % 2 = 0 := by omega
      have hT : T (n + 2 ^ (k + 1) * q) = T n + 2 ^ k * q := by
        simp only [T, if_pos he', if_pos he]
        rw [pow_succ', mul_assoc]; omega
      simp only [pcode, hmod, hT, ih]
    · have hT : T (n + 2 ^ (k + 1) * q) = T n + 2 ^ k * (3 * q) := by
        simp only [T, if_neg (show (n + 2 ^ (k + 1) * q) % 2 ≠ 0 by omega), if_neg he]
        have hrew : 3 * (n + 2 ^ (k + 1) * q) + 1 = (3 * n + 1) + 2 * (2 ^ k * (3 * q)) := by
          rw [pow_succ']; ring
        rw [hrew]; omega
      simp only [pcode, hmod, hT, ih]

private lemma pcode_mod (k n : ℕ) : pcode k (n % 2 ^ k) = pcode k n := by
  have h := pcode_add_two_pow_mul k (n % 2 ^ k) (n / 2 ^ k)
  have hdiv : n % 2 ^ k + 2 ^ k * (n / 2 ^ k) = n := by
    have := Nat.div_add_mod n (2 ^ k); omega
  rw [hdiv] at h
  exact h.symm

private lemma dvd_sub_of_mod_eq {m x y : ℕ} (hxy : y ≤ x) (hmod : x % m = y % m) :
    m ∣ x - y := by
  have hx : x = m * (x / m) + x % m := (Nat.div_add_mod x m).symm
  have hy : y = m * (y / m) + y % m := (Nat.div_add_mod y m).symm
  have hq : y / m ≤ x / m := Nat.div_le_div_right hxy
  refine ⟨x / m - y / m, ?_⟩
  rw [Nat.mul_sub]
  omega

private lemma pcode_inj : ∀ k a b : ℕ, a < 2 ^ k → b < 2 ^ k → pcode k a = pcode k b → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | k + 1, a, b, ha, hb, heq => by
    simp only [pcode] at heq
    have hpar : a % 2 = b % 2 := by omega
    have htail : pcode k (T a) = pcode k (T b) := by omega
    have htail_mod : pcode k (T a % 2 ^ k) = pcode k (T b % 2 ^ k) := by
      rw [pcode_mod, pcode_mod, htail]
    have hTmod : T a % 2 ^ k = T b % 2 ^ k :=
      pcode_inj k (T a % 2 ^ k) (T b % 2 ^ k)
        (Nat.mod_lt _ (pow_pos (by omega) k))
        (Nat.mod_lt _ (pow_pos (by omega) k)) htail_mod
    by_cases h0 : a % 2 = 0
    · have hb0 : b % 2 = 0 := by omega
      have hTa : T a = a / 2 := by simp [T, h0]
      have hTb : T b = b / 2 := by simp [T, hb0]
      rw [hTa, hTb] at hTmod
      have ha' : a / 2 < 2 ^ k := by rw [pow_succ'] at ha; omega
      have hb' : b / 2 < 2 ^ k := by rw [pow_succ'] at hb; omega
      rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hTmod
      omega
    · have ha1 : a % 2 = 1 := by omega
      have hb1 : b % 2 = 1 := by omega
      have hTa : T a = (3 * a + 1) / 2 := by simp [T, h0]
      have hTb : T b = (3 * b + 1) / 2 := by simp [T, show b % 2 ≠ 0 by omega]
      rw [hTa, hTb] at hTmod
      have hcop : Nat.Coprime (2 ^ (k + 1)) 3 := (by decide : Nat.Coprime 2 3).pow_left (k + 1)
      by_cases hab : b ≤ a
      · have hdvd1 : 2 ^ k ∣ (3 * a + 1) / 2 - (3 * b + 1) / 2 :=
          dvd_sub_of_mod_eq (by omega) hTmod
        have hdvd2 : 2 ^ (k + 1) ∣ 3 * (a - b) := by
          obtain ⟨t, ht⟩ := hdvd1
          refine ⟨t, ?_⟩
          have h2 : 3 * (a - b) = 2 * ((3 * a + 1) / 2 - (3 * b + 1) / 2) := by omega
          rw [h2, ht, pow_succ', mul_assoc]
        have hdvd3 : 2 ^ (k + 1) ∣ (a - b) := hcop.dvd_of_dvd_mul_left hdvd2
        have hsub0 : a - b = 0 := by
          by_contra hne
          have hle := Nat.le_of_dvd (by omega) hdvd3
          omega
        omega
      · have hba : a ≤ b := by omega
        have hdvd1 : 2 ^ k ∣ (3 * b + 1) / 2 - (3 * a + 1) / 2 :=
          dvd_sub_of_mod_eq (by omega) hTmod.symm
        have hdvd2 : 2 ^ (k + 1) ∣ 3 * (b - a) := by
          obtain ⟨t, ht⟩ := hdvd1
          refine ⟨t, ?_⟩
          have h2 : 3 * (b - a) = 2 * ((3 * b + 1) / 2 - (3 * a + 1) / 2) := by omega
          rw [h2, ht, pow_succ', mul_assoc]
        have hdvd3 : 2 ^ (k + 1) ∣ (b - a) := hcop.dvd_of_dvd_mul_left hdvd2
        have hsub0 : b - a = 0 := by
          by_contra hne
          have hle := Nat.le_of_dvd (by omega) hdvd3
          omega
        omega

private lemma card_ocount_eq_popcount (k : ℕ) :
    ((Finset.range (2 ^ k)).filter (fun r => 251 * k < 500 * ocount k r)).card =
    ((Finset.range (2 ^ k)).filter (fun w => 251 * k < 500 * popcount k w)).card := by
  have himg_eq : (Finset.range (2 ^ k)).image (pcode k) = Finset.range (2 ^ k) := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_range.mpr (pcode_lt k r)
    · rw [Finset.card_image_of_injOn]
      intro a ha b hb hab
      exact pcode_inj k a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
  apply Finset.card_bij (fun r _ => pcode k r)
  · intro r hr
    obtain ⟨_, hoc⟩ := Finset.mem_filter.mp hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (pcode_lt k r), ?_⟩
    rw [popcount_pcode]
    exact hoc
  · intro a ha b hb hab
    exact pcode_inj k a b
      (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hb).1) hab
  · intro w hw
    obtain ⟨hwlt, hpop⟩ := Finset.mem_filter.mp hw
    have hwmem : w ∈ (Finset.range (2 ^ k)).image (pcode k) := by rw [himg_eq]; exact hwlt
    obtain ⟨r, hr, hpr⟩ := Finset.mem_image.mp hwmem
    refine ⟨r, Finset.mem_filter.mpr ⟨hr, ?_⟩, hpr⟩
    rw [← popcount_pcode, hpr]
    exact hpop

private lemma sum_range_two_mul (f : ℕ → ℤ) (m : ℕ) :
    ∑ w ∈ Finset.range (2 * m), f w = ∑ w ∈ Finset.range m, (f (2 * w) + f (2 * w + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

private lemma popcount_variance : ∀ k : ℕ,
    ∑ w ∈ Finset.range (2 ^ k), ((2 * (popcount k w : ℤ) - k) ^ 2) = (k : ℤ) * (2 ^ k : ℤ)
  | 0 => by simp [popcount]
  | k + 1 => by
    rw [pow_succ', sum_range_two_mul]
    have hstep : ∀ w : ℕ,
        ((2 * (popcount (k + 1) (2 * w) : ℤ) - ((k + 1 : ℕ) : ℤ)) ^ 2 +
         (2 * (popcount (k + 1) (2 * w + 1) : ℤ) - ((k + 1 : ℕ) : ℤ)) ^ 2) =
        2 * ((2 * (popcount k w : ℤ) - (k : ℤ)) ^ 2) + 2 := by
      intro w
      have h0 : popcount (k + 1) (2 * w) = popcount k w := by
        simp only [popcount]
        have hm : (2 * w) % 2 = 0 := by omega
        have hd : (2 * w) / 2 = w := by omega
        rw [hm, hd, zero_add]
      have h1 : popcount (k + 1) (2 * w + 1) = 1 + popcount k w := by
        simp only [popcount]
        have hm : (2 * w + 1) % 2 = 1 := by omega
        have hd : (2 * w + 1) / 2 = w := by omega
        rw [hm, hd]
      rw [h0, h1]
      push_cast
      ring
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [popcount_variance k]
    push_cast
    ring

private lemma bad_ocount_bound (k : ℕ) (hk : 0 < k) :
    k * ((Finset.range (2 ^ k)).filter (fun n => 251 * k < 500 * ocount k n)).card ≤
      62500 * 2 ^ k := by
  rw [card_ocount_eq_popcount k]
  let S := (Finset.range (2 ^ k)).filter (fun w => 251 * k < 500 * popcount k w)
  have hterm : ∀ w ∈ S, ((k : ℤ) ^ 2) ≤ 62500 * ((2 * (popcount k w : ℤ) - (k : ℤ)) ^ 2) := by
    intro w hw
    have hgt : 251 * k < 500 * popcount k w := (Finset.mem_filter.mp hw).2
    have hlin : (k : ℤ) ≤ 250 * (2 * (popcount k w : ℤ) - (k : ℤ)) := by omega
    have hsq : (k : ℤ) ^ 2 ≤ (250 * (2 * (popcount k w : ℤ) - (k : ℤ))) ^ 2 := by nlinarith
    linarith
  have hsum_le :
      (S.card : ℤ) * (k : ℤ) ^ 2 ≤
        ∑ w ∈ Finset.range (2 ^ k), 62500 * ((2 * (popcount k w : ℤ) - (k : ℤ)) ^ 2) := by
    calc (S.card : ℤ) * (k : ℤ) ^ 2
        = ∑ _w ∈ S, ((k : ℤ) ^ 2) := by simp [Finset.sum_const]
      _ ≤ ∑ w ∈ S, 62500 * ((2 * (popcount k w : ℤ) - (k : ℤ)) ^ 2) := Finset.sum_le_sum hterm
      _ ≤ ∑ w ∈ Finset.range (2 ^ k), 62500 * ((2 * (popcount k w : ℤ) - (k : ℤ)) ^ 2) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro w _ _
          positivity
  rw [← Finset.mul_sum, popcount_variance k] at hsum_le
  have hnat : S.card * k ^ 2 ≤ 62500 * k * 2 ^ k := by
    have : ((S.card * k ^ 2 : ℕ) : ℤ) ≤ ((62500 * k * 2 ^ k : ℕ) : ℤ) := by
      push_cast
      linarith
    exact Int.ofNat_le.mp this
  have hmul : k * (k * S.card) ≤ k * (62500 * 2 ^ k) := by
    calc k * (k * S.card) = S.card * k ^ 2 := by ring
      _ ≤ 62500 * k * 2 ^ k := hnat
      _ = k * (62500 * 2 ^ k) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hk

private lemma pow_three_251_lt : (3 : ℕ) ^ 251 < 2 ^ 398 := by decide +kernel

private lemma nat_lt_two_pow : ∀ n : ℕ, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := nat_lt_two_pow n
    rw [pow_succ']
    omega

private lemma lin500_lt_two_pow (m : ℕ) (hm : 20 ≤ m) : 500 * m + 500 < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h20 : 500 < 2 ^ m := by
      have h1 : (2 : ℕ) ^ 20 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
      have h2 : 500 < 2 ^ 20 := by norm_num
      omega
    rw [pow_succ']
    omega

private lemma poly500_lt_two_pow {k : ℕ} (hk : 10000 ≤ k) : (k + 1) ^ 500 < 2 ^ k := by
  set m := k / 500
  have hm : 20 ≤ m := by omega
  have hbase : k + 1 < 2 ^ m := by
    have h1 : k + 1 ≤ 500 * m + 500 := by omega
    have h2 := lin500_lt_two_pow m hm
    omega
  calc (k + 1) ^ 500 < (2 ^ m) ^ 500 := Nat.pow_lt_pow_left hbase (by omega)
    _ = 2 ^ (m * 500) := (pow_mul 2 m 500).symm
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)

private lemma const400_lt_two_pow {d k : ℕ} (hk : 400 * (16 * d) ≤ k) :
    (16 * d) ^ 400 < 2 ^ k := by
  calc (16 * d) ^ 400 < (2 ^ (16 * d)) ^ 400 := Nat.pow_lt_pow_left (nat_lt_two_pow _) (by omega)
    _ = 2 ^ (16 * d * 400) := (pow_mul 2 (16 * d) 400).symm
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R1.H1 := by
  classical
  intro d hd
  set k0 := max 10000 (max (400 * (16 * d)) (500000 * d))
  set N := 2 ^ k0 + 4 * d
  refine ⟨N, ?_⟩
  intro X hX
  have hXpos : 0 < X := by
    have : 1 ≤ 2 ^ k0 := pow_pos (by decide : 0 < 2) k0
    omega
  set k := Nat.log 2 X + 1
  have hk_gt : k0 < k := by
    have hle : k0 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by omega) (by omega : 2 ^ k0 ≤ X)
    omega
  have hk_pos : 0 < k := by omega
  have hk10k : 10000 ≤ k := le_trans (le_max_left _ _) (le_of_lt hk_gt)
  have hk400 : 400 * (16 * d) ≤ k :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_of_lt hk_gt)
  have hk500k : 500000 * d ≤ k :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_of_lt hk_gt)
  have hX_lt : X < 2 ^ k := Nat.lt_pow_succ_log_self (by omega) X
  have h2k_le : 2 ^ k ≤ 2 * X := by
    have hlog := Nat.pow_log_le_self 2 (Nat.ne_of_gt hXpos)
    dsimp [k]
    rw [pow_succ']
    omega
  let Fail := (Finset.range X).filter (fun n => 2 ≤ n ∧ ∀ i : ℕ, n ^ 4 ≤ (collatzStep^[i] n) ^ 5)
  let Bad := (Finset.range (2 ^ k)).filter (fun n => 251 * k < 500 * ocount k n)
  have hcov : Fail ⊆ Finset.range (X / (4 * d)) ∪ Bad := by
    intro n hn
    obtain ⟨hnX, hn2, hfail⟩ := Finset.mem_filter.mp hn
    have hn_ltX : n < X := Finset.mem_range.mp hnX
    have hn_lt2k : n < 2 ^ k := lt_trans hn_ltX hX_lt
    by_cases hsmall : n < X / (4 * d)
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hsmall)
    · apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn_lt2k, ?_⟩
      by_contra hgood
      have hratio : 500 * ocount k n ≤ 251 * k := by omega
      have hTn_le : T^[k] n ≤ (k + 1) * 3 ^ ocount k n := T_iter_le_of_lt_two_pow hn_lt2k
      have h2k_le_n : 2 ^ k ≤ 16 * d * n := by
        have hdiv_le : X / (4 * d) ≤ n := by omega
        have hX_le : X < 4 * d * (n + 1) := by
          have hdm := Nat.div_add_mod X (4 * d)
          have hmod := Nat.mod_lt X (by omega : 0 < 4 * d)
          have hmul := Nat.mul_le_mul_left (4 * d) hdiv_le
          have hexp : 4 * d * (n + 1) = 4 * d * n + 4 * d := by ring
          omega
        have h2X : 2 * X ≤ 16 * d * n := by
          have h1 : 2 * (4 * d * (n + 1)) = 8 * d * n + 8 * d := by ring
          have h2 : 8 * d ≤ 8 * d * n := by nlinarith
          have h3 : 16 * d * n = 8 * d * n + 8 * d * n := by ring
          omega
        omega
      have hLHS : (T^[k] n) ^ 500 ≤ (k + 1) ^ 500 * 2 ^ (398 * k) := by
        calc (T^[k] n) ^ 500
            ≤ ((k + 1) * 3 ^ ocount k n) ^ 500 := Nat.pow_le_pow_left hTn_le 500
          _ = (k + 1) ^ 500 * (3 ^ ocount k n) ^ 500 := mul_pow _ _ _
          _ = (k + 1) ^ 500 * 3 ^ (500 * ocount k n) := by rw [← pow_mul, mul_comm (ocount k n) 500]
          _ ≤ (k + 1) ^ 500 * 3 ^ (251 * k) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hratio)
          _ = (k + 1) ^ 500 * (3 ^ 251) ^ k := by rw [pow_mul]
          _ ≤ (k + 1) ^ 500 * (2 ^ 398) ^ k :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_of_lt pow_three_251_lt) k)
          _ = (k + 1) ^ 500 * 2 ^ (398 * k) := by rw [← pow_mul]
      have hcoef : (k + 1) ^ 500 * (16 * d) ^ 400 < 2 ^ (2 * k) := by
        have h1 := poly500_lt_two_pow hk10k
        have h2 := const400_lt_two_pow hk400
        have hmul := Nat.mul_lt_mul'' h1 h2
        rw [← pow_add, show k + k = 2 * k by ring] at hmul
        exact hmul
      have hstrict : (16 * d) ^ 400 * (T^[k] n) ^ 500 < (16 * d) ^ 400 * (n ^ 4) ^ 100 := by
        calc (16 * d) ^ 400 * (T^[k] n) ^ 500
            ≤ (16 * d) ^ 400 * ((k + 1) ^ 500 * 2 ^ (398 * k)) :=
              Nat.mul_le_mul_left _ hLHS
          _ = ((k + 1) ^ 500 * (16 * d) ^ 400) * 2 ^ (398 * k) := by
              rw [← mul_assoc, mul_comm ((16 * d) ^ 400) ((k + 1) ^ 500)]
          _ < 2 ^ (2 * k) * 2 ^ (398 * k) :=
              Nat.mul_lt_mul_of_pos_right hcoef (pow_pos (by decide : 0 < 2) _)
          _ = 2 ^ (400 * k) := by rw [← pow_add, show 2 * k + 398 * k = 400 * k by ring]
          _ = (2 ^ k) ^ 400 := by rw [← pow_mul, mul_comm k 400]
          _ ≤ (16 * d * n) ^ 400 := Nat.pow_le_pow_left h2k_le_n 400
          _ = (16 * d) ^ 400 * (n ^ 4) ^ 100 := by
              rw [mul_pow (16 * d) n 400, ← pow_mul n 4 100]
      have hpow500 : ((T^[k] n) ^ 5) ^ 100 < (n ^ 4) ^ 100 := by
        have hlt := Nat.lt_of_mul_lt_mul_left hstrict
        rw [← pow_mul (T^[k] n) 5 100]
        exact hlt
      have hdrop5 : (T^[k] n) ^ 5 < n ^ 4 := by
        by_contra hge
        exact not_le_of_gt hpow500 (Nat.pow_le_pow_left (by omega) 100)
      obtain ⟨s, hs⟩ := T_iter_is_collatz_iter k n
      have hge := hfail s
      rw [hs] at hge
      omega
  have hcard_le : Fail.card ≤ X / (4 * d) + Bad.card := by
    calc Fail.card
        ≤ (Finset.range (X / (4 * d)) ∪ Bad).card := Finset.card_le_card hcov
      _ ≤ (Finset.range (X / (4 * d))).card + Bad.card := Finset.card_union_le _ _
      _ = X / (4 * d) + Bad.card := by rw [Finset.card_range]
  have h4d_small : 4 * d * (X / (4 * d)) ≤ X := Nat.mul_div_le X (4 * d)
  have h4d_bad : 4 * d * Bad.card ≤ X := by
    have hb := bad_ocount_bound k hk_pos
    have h8d : 8 * d * Bad.card ≤ 2 ^ k := by
      have hmul : 62500 * (8 * d * Bad.card) ≤ 62500 * 2 ^ k := by
        calc 62500 * (8 * d * Bad.card)
            = (500000 * d) * Bad.card := by ring
          _ ≤ k * Bad.card := Nat.mul_le_mul_right _ hk500k
          _ ≤ 62500 * 2 ^ k := hb
      exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < 62500)
    have h2 : 2 * (4 * d * Bad.card) ≤ 2 * X := by
      have : 2 * (4 * d * Bad.card) = 8 * d * Bad.card := by ring
      omega
    omega
  have h4d_all : 4 * (d * Fail.card) < 4 * X := by
    have hmul := Nat.mul_le_mul_left (4 * d) hcard_le
    have hexp : 4 * d * (X / (4 * d) + Bad.card) = 4 * d * (X / (4 * d)) + 4 * d * Bad.card := by ring
    have hassoc : 4 * (d * Fail.card) = 4 * d * Fail.card := by ring
    omega
  exact Nat.lt_of_mul_lt_mul_left h4d_all
