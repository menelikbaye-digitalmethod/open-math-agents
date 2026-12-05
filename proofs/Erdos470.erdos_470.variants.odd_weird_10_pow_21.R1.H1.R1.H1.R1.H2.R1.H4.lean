import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1

/-!
# Large powers of three in primitive abundant numbers

An abundant integer below 10^21 whose proper divisors are all deficient
has three-adic valuation at most 22.
-/

open Finset ArithmeticFunction

private lemma sigma_three_power (k : ℕ) :
    2 * sigma 1 (3 ^ k) + 1 = 3 ^ (k + 1) := by
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
  induction k with
  | zero => norm_num
  | succ k ih =>
    change 2 * (∑ i ∈ range (k + 1 + 1), (3 : ℕ) ^ i) + 1 = 3 ^ (k + 1 + 1)
    rw [Finset.sum_range_succ, pow_succ (3 : ℕ) (k + 1)]
    omega

private lemma deficient_sigma {d : ℕ} (hd : d ≠ 0) (h : d.Deficient) :
    sigma 1 d < 2 * d := by
  have hn : d ∉ d.properDivisors := fun hm =>
    (lt_irrefl d) (Nat.mem_properDivisors.mp hm).2
  unfold Nat.Deficient at h
  rw [sigma_one_apply, ← Nat.insert_self_properDivisors hd, Finset.sum_insert hn]
  omega

private lemma numerical_obstruction (x c s t u : ℕ)
    (hx : 30000000000 ≤ x)
    (ht : 2 * t + 1 = 3 * x) (hu : 2 * u + 1 = 9 * x)
    (ha : 2 * (3 * (x * c)) < u * s)
    (hd : t * s < 2 * (x * c)) (hs : s < 2 * c)
    (hbound : 3 * (x * c) < 10 ^ 21) : False := by
  have htu : (2 * u + 1) * s = (9 * x) * s :=
    congrArg (fun z : ℕ => z * s) hu
  have htt : (2 * t + 1) * s = (3 * x) * s :=
    congrArg (fun z : ℕ => z * s) ht
  have hratio : 4 * c < 3 * s := by
    by_contra! h
    have hm := Nat.mul_le_mul_left (3 * x) h
    nlinarith only [ha, htu, hm, Nat.zero_le s]
  have hm := Nat.mul_le_mul_left x (show 4 * c + 1 ≤ 3 * s by omega)
  have hxs : x < s := by
    nlinarith only [hd, htt, hm]
  have hc : 15000000000 ≤ c := by omega
  have hp := Nat.mul_le_mul hx hc
  norm_num at hp hbound
  omega

private lemma large_three_impossible (n : ℕ) (hn : n ≠ 0)
    (h23 : 23 ≤ n.factorization 3) (hbound : n < 10 ^ 21)
    (ha : n.Abundant) (hd : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have p3 : Nat.Prime 3 := by decide
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n.factorization 3 = k + 1 :=
    ⟨n.factorization 3 - 1, by omega⟩
  let c : ℕ := n / 3 ^ n.factorization 3
  have hc : 0 < c := Nat.ordCompl_pos 3 hn
  have hcop : Nat.Coprime 3 c := Nat.coprime_ordCompl p3 hn
  have hnc : n = (3 : ℕ) ^ (k + 1) * c := by
    have h : (3 : ℕ) ^ n.factorization 3 * c = n :=
      Nat.ordProj_mul_ordCompl_eq_self n 3
    rw [hk] at h
    exact h.symm
  have hnx : n = 3 * ((3 : ℕ) ^ k * c) := by
    rw [hnc, pow_succ]
    ring
  have hx : 30000000000 ≤ (3 : ℕ) ^ k :=
    (by norm_num : 30000000000 ≤ (3 : ℕ) ^ 22).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hdp : 0 < (3 : ℕ) ^ k * c := by positivity
  have hcm : c ∈ n.properDivisors := by
    apply Nat.mem_properDivisors.mpr
    constructor
    · refine ⟨3 * (3 : ℕ) ^ k, ?_⟩
      rw [hnx]
      ring
    · have hle := Nat.mul_le_mul_right c (show 1 ≤ (3 : ℕ) ^ k by omega)
      simp only [one_mul] at hle
      rw [hnx]
      omega
  have hdm : (3 : ℕ) ^ k * c ∈ n.properDivisors := by
    apply Nat.mem_properDivisors.mpr
    constructor
    · refine ⟨3, ?_⟩
      rw [hnx, mul_comm 3 ((3 : ℕ) ^ k * c)]
    · rw [hnx]
      omega
  have hs : sigma 1 c < 2 * c := deficient_sigma hc.ne' (hd c hcm)
  have hdef := deficient_sigma hdp.ne' (hd _ hdm)
  rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left k)] at hdef
  have hAb : 2 * n < sigma 1 n := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp ha
  have hm : sigma 1 n = sigma 1 (3 ^ (k + 1)) * sigma 1 c := by
    rw [hnc]
    exact isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left (k + 1))
  rw [hm, hnx] at hAb
  rw [hnx] at hbound
  have ht : 2 * sigma 1 (3 ^ k) + 1 = 3 * (3 : ℕ) ^ k := by
    calc
      _ = 3 ^ (k + 1) := sigma_three_power k
      _ = _ := by rw [pow_succ]; ring
  have hu : 2 * sigma 1 (3 ^ (k + 1)) + 1 = 9 * (3 : ℕ) ^ k := by
    calc
      _ = 3 ^ (k + 1 + 1) := sigma_three_power (k + 1)
      _ = _ := by rw [pow_succ, pow_succ (3 : ℕ) k]; ring
  exact numerical_obstruction (3 ^ k) c (sigma 1 c) (sigma 1 (3 ^ k))
    (sigma 1 (3 ^ (k + 1))) hx ht hu hAb hdef hs hbound

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1.H4 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1.H4
  intro b q h27 hb hq _ _ _
  dsimp only
  intro hbound _ ha hd
  have hb0 : b ≠ 0 := by omega
  have hq0 : q ≠ 0 := hq.ne_zero
  have hn : b * q ≠ 0 := mul_ne_zero hb0 hq0
  have p3 : Nat.Prime 3 := by decide
  have hpow : (3 : ℕ) ^ 27 ∣ b := (p3.pow_dvd_iff_le_factorization hb0).2 h27
  have hdvd : b ∣ b * q := ⟨q, rfl⟩
  have h27n : 27 ≤ (b * q).factorization 3 :=
    (p3.pow_dvd_iff_le_factorization hn).1 (hpow.trans hdvd)
  exact False.elim (large_three_impossible (b * q) hn (by omega) hbound ha hd)
