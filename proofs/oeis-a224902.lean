import OMAStatements.S_oeis_a224902
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic

namespace OMA.P_oeis_a224902

open OMA.S_oeis_a224902

private def convQ (f g : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (n + 1), f i * g (n - i)

private def convN (f g : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), f i * g (n - i)

private lemma convQ_cast (f g : ℕ → ℕ) (n : ℕ) :
    convQ (fun k => (f k : ℚ)) (fun k => (g k : ℚ)) n = (convN f g n : ℚ) := by
  unfold convQ convN; push_cast; rfl

private lemma convQ_comm (f g : ℕ → ℚ) (n : ℕ) : convQ f g n = convQ g f n := by
  unfold convQ
  apply Finset.sum_bij (fun i _ => n - i)
  · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
  · intro i1 h1 i2 h2 heq; rw [Finset.mem_range] at h1 h2; omega
  · intro j hj; rw [Finset.mem_range] at hj
    exact ⟨n - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi; rw [Finset.mem_range] at hi
    rw [show n - (n - i) = i by omega, mul_comm]

private lemma expLogSeq_succ_Icc (u : ℕ → ℚ) (n : ℕ) :
    expLogSeq u (n + 1) =
      (∑ k ∈ Finset.Icc 1 (n + 1), u k * expLogSeq u (n + 1 - k)) / ((n + 1 : ℕ) : ℚ) := by
  rw [expLogSeq]
  congr 1
  apply Finset.sum_bij (fun k _ => k + 1)
  · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
  · intro k1 _ k2 _ heq; omega
  · intro j hj; rw [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k _; rw [show n + 1 - (k + 1) = n - k by omega]

private lemma expLogSeq_congr {u v : ℕ → ℚ} (n : ℕ)
    (h : ∀ k, 1 ≤ k → k ≤ n → u k = v k) :
    expLogSeq u n = expLogSeq v n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [expLogSeq]
    | succ m =>
      rw [expLogSeq_succ_Icc, expLogSeq_succ_Icc]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [h k hk.1 hk.2, ih (m + 1 - k) (by omega) (fun j hj1 hj2 => h j hj1 (by omega))]

private lemma sum_weighted_conv (u : ℕ → ℚ) (g : ℕ → ℚ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), ((i : ℚ) * expLogSeq u i) * g (n - i) =
      ∑ k ∈ Finset.Icc 1 n, u k * convQ (expLogSeq u) g (n - k) := by
  have h1 : ∑ i ∈ Finset.range (n + 1), ((i : ℚ) * expLogSeq u i) * g (n - i) =
      ∑ i ∈ Finset.Icc 1 n,
        (∑ k ∈ Finset.Icc 1 i, u k * expLogSeq u (i - k)) * g (n - i) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    symm
    apply Finset.sum_bij (fun i _ => i - 1)
    · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
    · intro i1 h1 i2 h2 heq; rw [Finset.mem_Icc] at h1 h2; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      rw [Finset.mem_Icc] at hi
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
      have hmul : ((m + 1 : ℕ) : ℚ) * expLogSeq u (m + 1) =
          ∑ k ∈ Finset.Icc 1 (m + 1), u k * expLogSeq u (m + 1 - k) := by
        rw [expLogSeq_succ_Icc]
        have hnz : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp
      rw [hmul]
  rw [h1]
  have h2 : ∑ i ∈ Finset.Icc 1 n,
        (∑ k ∈ Finset.Icc 1 i, u k * expLogSeq u (i - k)) * g (n - i) =
      ∑ i ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
        if k ≤ i then u k * expLogSeq u (i - k) * g (n - i) else 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Finset.sum_mul, ← Finset.sum_filter]
    congr 1; ext k; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
  rw [h2, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_Icc] at hk
  rw [← Finset.sum_filter]
  have hfilt : (Finset.Icc 1 n).filter (fun i => k ≤ i) = Finset.Icc k n := by
    ext i; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [hfilt]
  unfold convQ
  rw [Finset.mul_sum]
  symm
  apply Finset.sum_bij (fun r _ => k + r)
  · intro r hr; rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega
  · intro r1 _ r2 _ heq; omega
  · intro i hi; rw [Finset.mem_Icc] at hi
    exact ⟨i - k, Finset.mem_range.mpr (by omega), by omega⟩
  · intro r hr
    rw [Finset.mem_range] at hr
    rw [show k + r - k = r by omega, show n - (k + r) = n - k - r by omega]
    ring

private lemma expLogSeq_conv (u v : ℕ → ℚ) :
    ∀ n : ℕ, convQ (expLogSeq u) (expLogSeq v) n = expLogSeq (fun k => u k + v k) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [convQ, expLogSeq]
    | succ m =>
      have hnz : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      suffices hmul : ((m + 1 : ℕ) : ℚ) * convQ (expLogSeq u) (expLogSeq v) (m + 1) =
          ∑ k ∈ Finset.Icc 1 (m + 1), (u k + v k) * expLogSeq (fun j => u j + v j) (m + 1 - k) by
        rw [expLogSeq_succ_Icc, eq_div_iff hnz, mul_comm]; exact hmul
      have hsplit : ((m + 1 : ℕ) : ℚ) * convQ (expLogSeq u) (expLogSeq v) (m + 1) =
          (∑ i ∈ Finset.range (m + 2), ((i : ℚ) * expLogSeq u i) * expLogSeq v (m + 1 - i)) +
          (∑ i ∈ Finset.range (m + 2), ((i : ℚ) * expLogSeq v i) * expLogSeq u (m + 1 - i)) := by
        have hrev : ∑ i ∈ Finset.range (m + 2), ((i : ℚ) * expLogSeq v i) * expLogSeq u (m + 1 - i) =
            ∑ i ∈ Finset.range (m + 2), expLogSeq u i * (((m + 1 - i : ℕ) : ℚ) * expLogSeq v (m + 1 - i)) := by
          apply Finset.sum_bij (fun i _ => m + 1 - i)
          · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
          · intro i1 h1 i2 h2 heq; rw [Finset.mem_range] at h1 h2; omega
          · intro j hj; rw [Finset.mem_range] at hj
            exact ⟨m + 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
          · intro i hi; rw [Finset.mem_range] at hi
            rw [show m + 1 - (m + 1 - i) = i by omega]; ring
        rw [hrev, ← Finset.sum_add_distrib]
        unfold convQ
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        have hadd : ((i : ℕ) : ℚ) + ((m + 1 - i : ℕ) : ℚ) = ((m + 1 : ℕ) : ℚ) := by
          exact_mod_cast (show i + (m + 1 - i) = m + 1 by omega)
        calc ((m + 1 : ℕ) : ℚ) * (expLogSeq u i * expLogSeq v (m + 1 - i))
            = (((i : ℕ) : ℚ) + ((m + 1 - i : ℕ) : ℚ)) * (expLogSeq u i * expLogSeq v (m + 1 - i)) := by rw [hadd]
          _ = ((i : ℚ) * expLogSeq u i) * expLogSeq v (m + 1 - i) +
                expLogSeq u i * (((m + 1 - i : ℕ) : ℚ) * expLogSeq v (m + 1 - i)) := by ring
      rw [hsplit, sum_weighted_conv u (expLogSeq v) (m + 1), sum_weighted_conv v (expLogSeq u) (m + 1)]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [convQ_comm (expLogSeq v) (expLogSeq u) (m + 1 - k), ih (m + 1 - k) (by omega)]
      ring

private lemma expLogSeq_dvd_ind (d : ℕ) (hd : 1 ≤ d) :
    ∀ n : ℕ, expLogSeq (fun k => if d ∣ k then (d : ℚ) else 0) n = if d ∣ n then 1 else 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [expLogSeq]
    | succ m =>
      rw [expLogSeq_succ_Icc]
      have hnz : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [div_eq_iff hnz]
      have hsub : ∑ k ∈ Finset.Icc 1 (m + 1),
            (if d ∣ k then (d : ℚ) else 0) * expLogSeq (fun j => if d ∣ j then (d : ℚ) else 0) (m + 1 - k) =
          ∑ k ∈ Finset.Icc 1 (m + 1),
            (if d ∣ k then (d : ℚ) else 0) * (if d ∣ (m + 1 - k) then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_Icc] at hk
        rw [ih (m + 1 - k) (by omega)]
      rw [hsub]
      by_cases hdiv : d ∣ m + 1
      · rw [if_pos hdiv, one_mul]
        rcases hdiv with ⟨q, hq⟩
        have hsum : ∑ k ∈ Finset.Icc 1 (m + 1),
              (if d ∣ k then (d : ℚ) else 0) * (if d ∣ (m + 1 - k) then 1 else 0) =
            ∑ _j ∈ Finset.Icc 1 q, (d : ℚ) := by
          have hite : ∀ k : ℕ,
              (if d ∣ k then (d : ℚ) else 0) * (if d ∣ (m + 1 - k) then 1 else 0) =
                if d ∣ k then ((d : ℚ) * if d ∣ (m + 1 - k) then 1 else 0) else 0 := by
            intro k; by_cases hdk : d ∣ k <;> simp [hdk]
          rw [Finset.sum_congr rfl (fun k _ => hite k), ← Finset.sum_filter (p := fun k => d ∣ k)]
          have hfilt_eq : ∑ k ∈ (Finset.Icc 1 (m + 1)).filter (fun k => d ∣ k),
                ((d : ℚ) * if d ∣ (m + 1 - k) then 1 else 0) =
              ∑ _k ∈ (Finset.Icc 1 (m + 1)).filter (fun k => d ∣ k), (d : ℚ) := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [Finset.mem_filter, Finset.mem_Icc] at hk
            have hdsub : d ∣ m + 1 - k := Nat.dvd_sub (⟨q, hq⟩) hk.2
            simp [hdsub]
          rw [hfilt_eq]
          symm
          apply Finset.sum_bij (fun j _ => d * j)
          · intro j hj; rw [Finset.mem_Icc] at hj
            rw [Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨by nlinarith, by nlinarith⟩, dvd_mul_right d j⟩
          · intro j1 _ j2 _ heq; exact Nat.eq_of_mul_eq_mul_left (by omega) heq
          · intro k hk; rw [Finset.mem_filter, Finset.mem_Icc] at hk
            rcases hk.2 with ⟨j, rfl⟩
            exact ⟨j, Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩, rfl⟩
          · intro _ _; rfl
        rw [hsum, Finset.sum_const, Nat.card_Icc, show q + 1 - 1 = q by omega, nsmul_eq_mul]
        exact_mod_cast (show (q * d : ℕ) = m + 1 by nlinarith)
      · rw [if_neg hdiv, zero_mul]
        apply Finset.sum_eq_zero
        intro k hk
        rw [Finset.mem_Icc] at hk
        by_cases hdk : d ∣ k
        · have hnd : ¬ d ∣ m + 1 - k := fun hsub_dvd => by
            have hadd := Nat.dvd_add hdk hsub_dvd
            rw [show k + (m + 1 - k) = m + 1 by omega] at hadd
            exact hdiv hadd
          simp [hdk, hnd]
        · simp [hdk]

private lemma expLogSeq_nat_single (d c : ℕ) (hd : 1 ≤ d) :
    ∃ f : ℕ → ℕ, ∀ n, expLogSeq (fun k => if d ∣ k then ((d * c : ℕ) : ℚ) else 0) n = (f n : ℚ) := by
  induction c with
  | zero =>
    refine ⟨fun n => if n = 0 then 1 else 0, ?_⟩
    intro n
    cases n with
    | zero => simp [expLogSeq]
    | succ m => simp [expLogSeq]
  | succ c ih =>
    rcases ih with ⟨f, hf⟩
    refine ⟨convN f (fun n => if d ∣ n then 1 else 0), ?_⟩
    intro n
    rw [← convQ_cast]
    have h1 : convQ (fun k => (f k : ℚ)) (fun k => ((if d ∣ k then 1 else 0 : ℕ) : ℚ)) n =
        convQ (expLogSeq (fun k => if d ∣ k then ((d * c : ℕ) : ℚ) else 0))
              (expLogSeq (fun k => if d ∣ k then (d : ℚ) else 0)) n := by
      unfold convQ
      apply Finset.sum_congr rfl
      intro i _
      rw [hf i, expLogSeq_dvd_ind d hd (n - i)]
      dsimp only
      by_cases hdk : d ∣ n - i
      · rw [if_pos hdk, if_pos hdk]; push_cast; ring
      · rw [if_neg hdk, if_neg hdk]; simp
    rw [h1, expLogSeq_conv]
    apply expLogSeq_congr
    intro k _ _
    split_ifs with hdk
    · push_cast; ring
    · simp

private lemma expLogSeq_euler_nat (c : ℕ → ℕ) :
    ∀ M : ℕ, ∃ f : ℕ → ℕ, ∀ n,
      expLogSeq (fun k => ∑ d ∈ Finset.Icc 1 M, if d ∣ k then ((d * c d : ℕ) : ℚ) else 0) n = (f n : ℚ) := by
  intro M
  induction M with
  | zero =>
    refine ⟨fun n => if n = 0 then 1 else 0, ?_⟩
    intro n; cases n <;> simp [expLogSeq]
  | succ M ih =>
    rcases ih with ⟨f, hf⟩
    rcases expLogSeq_nat_single (M + 1) (c (M + 1)) (by omega) with ⟨g, hg⟩
    refine ⟨convN f g, ?_⟩
    intro n
    rw [← convQ_cast]
    have h1 : convQ (fun k => (f k : ℚ)) (fun k => (g k : ℚ)) n =
        convQ (expLogSeq (fun k => ∑ d ∈ Finset.Icc 1 M, if d ∣ k then ((d * c d : ℕ) : ℚ) else 0))
              (expLogSeq (fun k => if M + 1 ∣ k then (((M + 1) * c (M + 1) : ℕ) : ℚ) else 0)) n := by
      unfold convQ; apply Finset.sum_congr rfl; intro i _; rw [hf i, hg (n - i)]
    rw [h1, expLogSeq_conv]
    apply expLogSeq_congr
    intro k _ _
    have hmem : M + 1 ∈ Finset.Icc 1 (M + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have herase : (Finset.Icc 1 (M + 1)).erase (M + 1) = Finset.Icc 1 M := by
      ext d; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    rw [← Finset.add_sum_erase _ _ hmem, herase, add_comm]

/-! ### Part 1: Euler transform integrality of `a224902` -/

private lemma sigma_eq_arith (m : ℕ) : sigma m = ArithmeticFunction.sigma 1 m := by
  unfold sigma; simp [ArithmeticFunction.sigma_apply]

private lemma sigma_prime_pow (p e : ℕ) (hp : p.Prime) :
    sigma (p ^ e) = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  rw [sigma_eq_arith]
  simpa using ArithmeticFunction.sigma_apply_prime_pow (k := 1) hp (i := e)

private lemma sigma_two_pow (e : ℕ) : sigma (2 ^ e) = 2 ^ (e + 1) - 1 := by
  rw [sigma_prime_pow 2 e Nat.prime_two]
  have h : (∑ i ∈ Finset.range (e + 1), 2 ^ i) + 1 = 2 ^ (e + 1) := by
    induction e with
    | zero => decide
    | succ e ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  omega

private lemma sigma_prime_pow_four_step (p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) :
    sigma (p ^ (4 * e)) = sigma (p ^ (4 * (e - 1))) + p ^ (4 * e - 3) * (1 + p) * (1 + p ^ 2) := by
  obtain ⟨e', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  rw [show e' + 1 - 1 = e' by omega, sigma_prime_pow p _ hp, sigma_prime_pow p _ hp]
  rw [show 4 * (e' + 1) + 1 = (4 * e' + 1) + 4 by omega]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  have h1 : 4 * (e' + 1) - 3 = 4 * e' + 1 := by omega
  rw [h1]
  have hp2 : p ^ (4 * e' + 1 + 1) = p ^ (4 * e' + 1) * p := by rw [pow_succ]
  have hp3 : p ^ (4 * e' + 1 + 1 + 1) = p ^ (4 * e' + 1) * p ^ 2 := by rw [pow_succ, pow_succ]; ring
  have hp4 : p ^ (4 * e' + 1 + 1 + 1 + 1) = p ^ (4 * e' + 1) * p ^ 3 := by rw [pow_succ, pow_succ, pow_succ]; ring
  rw [hp2, hp3, hp4]
  ring

/-- Multiplicative function `gSeq`: `gSeq (2^e) = 2^(4*e)` for `e ≥ 1`, `gSeq (p^e) = σ(p^(4*e))` for odd `p`. -/
private def gSeq (n : ℕ) : ℕ :=
  if n = 0 then 0 else 2 ^ (4 * n.factorization 2) * sigma ((n / 2 ^ (n.factorization 2)) ^ 4)

private lemma w224902_eq_two_mul_gSeq (n : ℕ) (hn : 1 ≤ n) :
    w224902 n = 2 * gSeq n := by
  have hn0 : n ≠ 0 := by omega
  set e := n.factorization 2
  set u := n / 2 ^ e
  have h2e_dvd : 2 ^ e ∣ n := Nat.ordProj_dvd n 2
  have hnu : 2 ^ e * u = n := Nat.mul_div_cancel' h2e_dvd
  have hu_odd : Odd u := by
    have hu_nz : u ≠ 0 := fun h => by rw [h, mul_zero] at hnu; exact hn0 hnu.symm
    by_contra hnot
    rw [Nat.not_odd_iff_even] at hnot
    rcases hnot with ⟨t, ht⟩
    have hdiv : 2 ^ (e + 1) ∣ n := ⟨t, by rw [← hnu, ht, pow_succ]; ring⟩
    have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero _ (by decide)) hn0).mpr hdiv 2
    rw [Nat.Prime.factorization_pow Nat.prime_two] at hle
    simp only [Finsupp.single_eq_same] at hle
    omega
  have hcop1 : Nat.Coprime (2 ^ (4 * e + 1)) (u ^ 4) := (Nat.coprime_two_left.mpr hu_odd).pow_left _ |>.pow_right _
  have hcop2 : Nat.Coprime (2 ^ (4 * e)) (u ^ 4) := (Nat.coprime_two_left.mpr hu_odd).pow_left _ |>.pow_right _
  have h1 : 2 * n ^ 4 = 2 ^ (4 * e + 1) * u ^ 4 := by
    rw [← hnu, mul_pow, ← pow_mul, pow_succ]; ring
  have h2 : n ^ 4 = 2 ^ (4 * e) * u ^ 4 := by
    rw [← hnu, mul_pow, ← pow_mul]; ring
  unfold w224902 gSeq
  rw [if_neg hn0, h1, h2, sigma_eq_arith, sigma_eq_arith,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop1,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop2,
      ← sigma_eq_arith, ← sigma_eq_arith, ← sigma_eq_arith,
      sigma_two_pow (4 * e + 1), sigma_two_pow (4 * e)]
  have hge1 : 1 ≤ 2 ^ (4 * e + 1) := Nat.one_le_pow _ _ (by decide)
  have hge2 : 1 ≤ 2 ^ (4 * e + 2) := Nat.one_le_pow _ _ (by decide)
  have hsub : (2 ^ (4 * e + 2) - 1) - (2 ^ (4 * e + 1) - 1) = 2 * 2 ^ (4 * e) := by
    have hA : 2 ^ (4 * e + 2) = 4 * 2 ^ (4 * e) := by rw [pow_add]; ring
    have hB : 2 ^ (4 * e + 1) = 2 * 2 ^ (4 * e) := by rw [pow_add]; ring
    omega
  rw [← Nat.sub_mul, hsub]
  ring

private lemma gSeq_one : gSeq 1 = 1 := by
  unfold gSeq; simp [sigma]

private lemma gSeq_prime_pow (p e : ℕ) (hp : p.Prime) (_he : 1 ≤ e) :
    gSeq (p ^ e) = if p = 2 then 2 ^ (4 * e) else sigma (p ^ (4 * e)) := by
  have hnz : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
  unfold gSeq
  rw [if_neg hnz]
  by_cases hp2 : p = 2
  · subst hp2
    rw [if_pos rfl, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.div_self (pow_pos (by decide) e)]
    simp [sigma]
  · rw [if_neg hp2]
    have hfac : (p ^ e).factorization 2 = 0 := by
      rw [hp.factorization_pow, Finsupp.single_eq_of_ne (Ne.symm hp2)]
    rw [hfac, mul_zero, pow_zero, one_mul, Nat.div_one, ← pow_mul, mul_comm]

private lemma gSeq_mul_coprime (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.Coprime a b) :
    gSeq (a * b) = gSeq a * gSeq b := by
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
  unfold gSeq
  rw [if_neg hab0, if_neg ha0, if_neg hb0]
  have hfac : (a * b).factorization 2 = a.factorization 2 + b.factorization 2 := by
    rw [Nat.factorization_mul ha0 hb0, Finsupp.coe_add, Pi.add_apply]
  set ea := a.factorization 2
  set eb := b.factorization 2
  set ua := a / 2 ^ ea
  set ub := b / 2 ^ eb
  have hua : 2 ^ ea * ua = a := Nat.mul_div_cancel' (Nat.ordProj_dvd a 2)
  have hub : 2 ^ eb * ub = b := Nat.mul_div_cancel' (Nat.ordProj_dvd b 2)
  have huab : a * b / 2 ^ (ea + eb) = ua * ub := by
    have hmul : a * b = 2 ^ (ea + eb) * (ua * ub) := by
      rw [← hua, ← hub, pow_add]; ring
    rw [hmul, Nat.mul_div_cancel_left _ (pow_pos (by decide) _)]
  have hcop_u : Nat.Coprime (ua ^ 4) (ub ^ 4) :=
    (hcop.coprime_dvd_left ⟨2 ^ ea, by linarith⟩ |>.coprime_dvd_right ⟨2 ^ eb, by linarith⟩).pow_left 4 |>.pow_right 4
  rw [hfac, huab, mul_pow, sigma_eq_arith,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_u,
      ← sigma_eq_arith, ← sigma_eq_arith, mul_add, pow_add]
  ring

/-- Multiplicative Dirichlet-inverse factor `hSeq` of `gSeq`, satisfying `∑_{d∣n} hSeq d = gSeq n`. -/
private def hSeq (n : ℕ) : ℕ :=
  if n = 0 then 0
  else ∏ p ∈ n.primeFactors,
    if p = 2 then 15 * 2 ^ (4 * n.factorization 2 - 4)
    else p ^ (4 * n.factorization p - 3) * (1 + p) * (1 + p ^ 2)

private lemma hSeq_one : hSeq 1 = 1 := by
  simp [hSeq]

private lemma hSeq_prime_pow (p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) :
    hSeq (p ^ e) =
      if p = 2 then 15 * 2 ^ (4 * e - 4)
      else p ^ (4 * e - 3) * (1 + p) * (1 + p ^ 2) := by
  have hnz : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
  unfold hSeq
  rw [if_neg hnz, Nat.primeFactors_pow p (by omega), hp.primeFactors, Finset.prod_singleton,
      hp.factorization_pow]
  by_cases hp2 : p = 2
  · subst hp2; simp [Finsupp.single_eq_same]
  · simp [hp2, Finsupp.single_eq_same]

private lemma hSeq_mul_coprime (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.Coprime a b) :
    hSeq (a * b) = hSeq a * hSeq b := by
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
  unfold hSeq
  rw [if_neg hab0, if_neg ha0, if_neg hb0, Nat.primeFactors_mul ha0 hb0]
  have hdisj : Disjoint a.primeFactors b.primeFactors := hcop.disjoint_primeFactors
  rw [Finset.prod_union hdisj]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    have hnotb : p ∉ b.primeFactors := Finset.disjoint_left.mp hdisj hp
    have hfb : b.factorization p = 0 := by
      by_contra hne
      exact hnotb (by simpa [Nat.support_factorization] using Finsupp.mem_support_iff.mpr hne)
    by_cases hp2 : p = 2
    · subst hp2; rw [if_pos rfl, if_pos rfl, Nat.factorization_mul ha0 hb0, Finsupp.coe_add, Pi.add_apply, hfb, add_zero]
    · rw [if_neg hp2, if_neg hp2, Nat.factorization_mul ha0 hb0, Finsupp.coe_add, Pi.add_apply, hfb, add_zero]
  · apply Finset.prod_congr rfl
    intro p hp
    have hnota : p ∉ a.primeFactors := Finset.disjoint_right.mp hdisj hp
    have hfa : a.factorization p = 0 := by
      by_contra hne
      exact hnota (by simpa [Nat.support_factorization] using Finsupp.mem_support_iff.mpr hne)
    by_cases hp2 : p = 2
    · subst hp2; rw [if_pos rfl, if_pos rfl, Nat.factorization_mul ha0 hb0, Finsupp.coe_add, Pi.add_apply, hfa, zero_add]
    · rw [if_neg hp2, if_neg hp2, Nat.factorization_mul ha0 hb0, Finsupp.coe_add, Pi.add_apply, hfa, zero_add]

private lemma dvd_two_mul_hSeq : ∀ n : ℕ, 1 ≤ n → n ∣ 2 * hSeq n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1; simp [hSeq_one]
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      set k := n.factorization p
      have hk1 : 1 ≤ k := by
        have hpd : p ∣ n := Nat.minFac_dvd n
        have := (Nat.factorization_le_iff_dvd hp.ne_zero (by omega)).mpr hpd p
        simpa [hp.factorization_self] using this
      set m := n / p ^ k
      have hnm : p ^ k * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hnm; omega)
      have hcop : Nat.Coprime (p ^ k) m := by
        have hndp : ¬ (p ∣ m) := by
          intro hpm; rcases hpm with ⟨t, ht⟩
          have hdiv : p ^ (k + 1) ∣ n := ⟨t, by rw [← hnm, ht, pow_succ]; ring⟩
          have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero) (by omega)).mpr hdiv p
          rw [hp.factorization_pow] at hle; simp only [Finsupp.single_eq_same] at hle; omega
        exact (hp.coprime_iff_not_dvd.mpr hndp).pow_left k
      have hpk_dvd : p ^ k ∣ 2 * hSeq (p ^ k) := by
        rw [hSeq_prime_pow p k hp hk1]
        by_cases hp2 : p = 2
        · rw [if_pos hp2, hp2]
          have h1 : 2 * (15 * 2 ^ (4 * k - 4)) = 15 * 2 ^ (4 * k - 3) := by
            rw [show 4 * k - 3 = (4 * k - 4) + 1 by omega, pow_succ]; ring
          rw [h1]
          exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega)) 15
        · rw [if_neg hp2]
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.pow_dvd_pow p (by omega)) _) _) 2
      by_cases hm_eq1 : m = 1
      · rw [← hnm, hm_eq1, mul_one]; exact hpk_dvd
      · have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
        have hmlt : m < n := by nlinarith
        have hmdvd := ih m hmlt hm1
        rw [← hnm, hSeq_mul_coprime (p ^ k) m (by omega) hm1 hcop]
        by_cases hp2 : p = 2
        · -- Then m is odd, so m ∣ hSeq m!
          have hcop2m : Nat.Coprime 2 m := by
            have hc : Nat.Coprime (2 ^ k) m := by rwa [hp2] at hcop
            exact hc.coprime_dvd_left (dvd_pow_self 2 (by omega))
          have hm_dvd_h : m ∣ hSeq m := hcop2m.symm.dvd_of_dvd_mul_left hmdvd
          rw [show 2 * (hSeq (p ^ k) * hSeq m) = (2 * hSeq (p ^ k)) * hSeq m by ring]
          exact mul_dvd_mul hpk_dvd hm_dvd_h
        · -- Then p^k ∣ hSeq (p^k) directly!
          have hpk_dvd_h : p ^ k ∣ hSeq (p ^ k) := by
            rw [hSeq_prime_pow p k hp hk1, if_neg hp2]
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.pow_dvd_pow p (by omega)) _) _
          rw [show 2 * (hSeq (p ^ k) * hSeq m) = hSeq (p ^ k) * (2 * hSeq m) by ring]
          exact mul_dvd_mul hpk_dvd_h hmdvd

private lemma sum_divisors_hSeq_prime_pow (p k : ℕ) (hp : p.Prime) :
    ∑ d ∈ (p ^ k).divisors, hSeq d = gSeq (p ^ k) := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  induction k with
  | zero => simp [hSeq_one, gSeq_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, hSeq_prime_pow p (k + 1) hp (by omega),
        gSeq_prime_pow p (k + 1) hp (by omega)]
    by_cases hp2 : p = 2
    · subst hp2
      rw [if_pos rfl, if_pos rfl]
      cases k with
      | zero => simp [gSeq_one]
      | succ k' =>
        rw [gSeq_prime_pow 2 (k' + 1) Nat.prime_two (by omega), if_pos rfl]
        have h1 : 4 * (k' + 1 + 1) - 4 = 4 * (k' + 1) := by omega
        have h2 : 4 * (k' + 1 + 1) = 4 * (k' + 1) + 4 := by omega
        rw [h1, h2, pow_add]; ring
    · rw [if_neg hp2, if_neg hp2]
      cases k with
      | zero =>
        rw [pow_zero, gSeq_one, sigma_prime_pow_four_step p 1 hp le_rfl]
        simp [sigma]
      | succ k' =>
        rw [gSeq_prime_pow p (k' + 1) hp (by omega), if_neg hp2,
            sigma_prime_pow_four_step p (k' + 2) hp (by omega)]
        simp

private lemma sum_divisors_hSeq : ∀ n : ℕ, 1 ≤ n → ∑ d ∈ n.divisors, hSeq d = gSeq n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1; simp [hSeq_one, gSeq_one]
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      set k := n.factorization p
      have hk1 : 1 ≤ k := by
        have := (Nat.factorization_le_iff_dvd hp.ne_zero (by omega)).mpr (Nat.minFac_dvd n) p
        simpa [hp.factorization_self] using this
      set m := n / p ^ k
      have hnm : p ^ k * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hnm; omega)
      have hcop : Nat.Coprime (p ^ k) m := by
        have hndp : ¬ (p ∣ m) := by
          intro hpm; rcases hpm with ⟨t, ht⟩
          have hdiv : p ^ (k + 1) ∣ n := ⟨t, by rw [← hnm, ht, pow_succ]; ring⟩
          have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero) (by omega)).mpr hdiv p
          rw [hp.factorization_pow] at hle; simp only [Finsupp.single_eq_same] at hle; omega
        exact (hp.coprime_iff_not_dvd.mpr hndp).pow_left k
      by_cases hm_eq1 : m = 1
      · rw [← hnm, hm_eq1, mul_one]; exact sum_divisors_hSeq_prime_pow p k hp
      · have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
        have hmlt : m < n := by nlinarith
        have h1 := sum_divisors_hSeq_prime_pow p k hp
        have h2 := ih m hmlt hm1
        rw [← hnm, gSeq_mul_coprime (p ^ k) m (by omega) hm1 hcop, ← h1, ← h2]
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        have hdiv_eq : (p ^ k * m).divisors =
            ((p ^ k).divisors ×ˢ m.divisors).image (fun q : ℕ × ℕ => q.1 * q.2) := by
          ext d; simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product]
          constructor
          · rintro ⟨hd, _⟩
            set a := Nat.gcd d (p ^ k)
            set b := Nat.gcd d m
            have ha : a ∣ p ^ k := Nat.gcd_dvd_right d (p ^ k)
            have hb : b ∣ m := Nat.gcd_dvd_right d m
            have had : a ∣ d := Nat.gcd_dvd_left d (p ^ k)
            have hbd : b ∣ d := Nat.gcd_dvd_left d m
            have hcop_ab : Nat.Coprime a b := hcop.coprime_dvd_left ha |>.coprime_dvd_right hb
            have hab_dvd : a * b ∣ d := hcop_ab.mul_dvd_of_dvd_of_dvd had hbd
            have hd_dvd : d ∣ a * b := by
              have hda_pos : 0 < a := Nat.gcd_pos_of_pos_right d (pow_pos hp.pos k)
              have hcop_div : Nat.Coprime (d / a) (p ^ k / a) := Nat.coprime_div_gcd_div_gcd hda_pos
              have hmul_div : d / a ∣ (p ^ k / a) * m := by
                rcases hd with ⟨q, hq⟩
                refine ⟨q, ?_⟩
                have h1 : a * ((p ^ k / a) * m) = a * (d / a * q) := by
                  rw [← mul_assoc, Nat.mul_div_cancel' ha, hq, ← mul_assoc, Nat.mul_div_cancel' had]
                exact Nat.eq_of_mul_eq_mul_left hda_pos h1
              have hdm : d / a ∣ m := hcop_div.dvd_of_dvd_mul_left hmul_div
              have hdab : d / a ∣ b := Nat.dvd_gcd (Nat.div_dvd_of_dvd had) hdm
              rw [← Nat.mul_div_cancel' had]
              exact mul_dvd_mul_left a hdab
            exact ⟨(a, b), ⟨⟨ha, by positivity⟩, ⟨hb, by omega⟩⟩, Nat.dvd_antisymm hab_dvd hd_dvd⟩
          · rintro ⟨⟨a, b⟩, ⟨⟨ha, _⟩, ⟨hb, _⟩⟩, rfl⟩
            exact ⟨mul_dvd_mul ha hb, mul_ne_zero (by positivity) (by omega)⟩
        rw [hdiv_eq, Finset.sum_image]
        · apply Finset.sum_congr rfl
          rintro ⟨a, b⟩ hab
          rw [Finset.mem_product] at hab
          have ha1 : 1 ≤ a := Nat.pos_of_mem_divisors hab.1
          have hb1 : 1 ≤ b := Nat.pos_of_mem_divisors hab.2
          have hcop_ab : Nat.Coprime a b :=
            hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hab.1) |>.coprime_dvd_right (Nat.dvd_of_mem_divisors hab.2)
          exact hSeq_mul_coprime a b ha1 hb1 hcop_ab
        · intro x hx y hy hxy
          simp only [Finset.mem_coe, Finset.mem_product] at hx hy
          have hx1 := Nat.dvd_of_mem_divisors hx.1
          have hx2 := Nat.dvd_of_mem_divisors hx.2
          have hy1 := Nat.dvd_of_mem_divisors hy.1
          have hy2 := Nat.dvd_of_mem_divisors hy.2
          have hcop_xy : Nat.Coprime x.1 y.2 := hcop.coprime_dvd_left hx1 |>.coprime_dvd_right hy2
          have hcop_yx : Nat.Coprime y.1 x.2 := hcop.coprime_dvd_left hy1 |>.coprime_dvd_right hx2
          have h1d : x.1 ∣ y.1 := hcop_xy.dvd_of_dvd_mul_right ⟨x.2, hxy.symm⟩
          have h2d : y.1 ∣ x.1 := hcop_yx.dvd_of_dvd_mul_right ⟨y.2, hxy⟩
          have heq1 : x.1 = y.1 := Nat.dvd_antisymm h1d h2d
          have hx1pos : 0 < x.1 := Nat.pos_of_mem_divisors hx.1
          have heq2 : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left hx1pos (by change x.1 * x.2 = y.1 * y.2 at hxy; rw [← heq1] at hxy; exact hxy)
          exact Prod.ext heq1 heq2

private def cSeq (d : ℕ) : ℕ :=
  (2 * hSeq d) / d

private lemma a224902_is_nat (n : ℕ) : ∃ m : ℕ, a224902 n = (m : ℚ) := by
  rcases expLogSeq_euler_nat cSeq n with ⟨f, hf⟩
  refine ⟨f n, ?_⟩
  rw [← hf n]
  unfold a224902
  apply expLogSeq_congr n
  intro k hk1 hkn
  have hsum : (∑ d ∈ Finset.Icc 1 n, if d ∣ k then ((d * cSeq d : ℕ) : ℚ) else 0) =
      ((∑ d ∈ k.divisors, d * cSeq d : ℕ) : ℚ) := by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.Icc 1 n).filter (fun d => d ∣ k) = k.divisors := by
      ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨_, hdk⟩; exact ⟨hdk, by omega⟩
      · rintro ⟨hdk, hk0⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdk (by omega), le_trans (Nat.le_of_dvd (by omega) hdk) hkn⟩, hdk⟩
    rw [hfilt]; push_cast; rfl
  rw [hsum]
  have hnat : ∑ d ∈ k.divisors, d * cSeq d = w224902 k := by
    have hcongr : ∑ d ∈ k.divisors, d * cSeq d = ∑ d ∈ k.divisors, 2 * hSeq d := by
      apply Finset.sum_congr rfl
      intro d hd
      have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
      exact Nat.mul_div_cancel' (dvd_two_mul_hSeq d hd1)
    rw [hcongr, ← Finset.mul_sum, sum_divisors_hSeq k hk1, w224902_eq_two_mul_gSeq k hk1]
  rw [hnat]

/-! ### Part 2: `exp(F) = ∑ F^j / j!` and 2-adic valuation bound -/

private def convPow (g : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, n => if n = 0 then 1 else 0
  | j + 1, n => convQ (convPow g j) g n

private lemma convPow_eq_zero_of_lt (g : ℕ → ℚ) (hg0 : g 0 = 0) :
    ∀ j n : ℕ, n < j → convPow g j n = 0 := by
  intro j
  induction j with
  | zero => intro n hn; omega
  | succ j ih =>
    intro n hn
    rw [convPow]; unfold convQ
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    by_cases hni : i = n
    · subst hni; rw [Nat.sub_self, hg0, mul_zero]
    · rw [ih i (by omega), zero_mul]

private lemma mul_convQ_weight (f g : ℕ → ℚ) (n : ℕ) :
    (n : ℚ) * convQ f g n =
      convQ (fun i => (i : ℚ) * f i) g n + convQ f (fun i => (i : ℚ) * g i) n := by
  unfold convQ
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have hadd : (i : ℚ) + ((n - i : ℕ) : ℚ) = (n : ℚ) := by
    exact_mod_cast (show i + (n - i) = n by omega)
  calc (n : ℚ) * (f i * g (n - i))
      = ((i : ℚ) + ((n - i : ℕ) : ℚ)) * (f i * g (n - i)) := by rw [hadd]
    _ = (i : ℚ) * f i * g (n - i) + f i * (((n - i : ℕ) : ℚ) * g (n - i)) := by ring

private lemma convQ_assoc (f g h : ℕ → ℚ) (n : ℕ) :
    convQ (convQ f g) h n = convQ f (convQ g h) n := by
  unfold convQ
  have hL : ∑ i ∈ Finset.range (n + 1), (∑ j ∈ Finset.range (i + 1), f j * g (i - j)) * h (n - i) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        if j ≤ i then f j * g (i - j) * h (n - i) else 0 := by
    apply Finset.sum_congr rfl
    intro i hi; rw [Finset.mem_range] at hi
    rw [Finset.sum_mul, ← Finset.sum_filter]
    congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hL, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj; rw [Finset.mem_range] at hj
  rw [← Finset.sum_filter, Finset.mul_sum]
  have hfilt : (Finset.range (n + 1)).filter (fun i => j ≤ i) = Finset.Icc j n := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  rw [hfilt]
  symm
  apply Finset.sum_bij (fun r _ => j + r)
  · intro r hr; rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega
  · intro r1 _ r2 _ heq; omega
  · intro i hi; rw [Finset.mem_Icc] at hi
    exact ⟨i - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro r hr; rw [Finset.mem_range] at hr
    rw [show j + r - j = r by omega, show n - (j + r) = n - j - r by omega]; ring

private lemma mul_convPow_eq (u : ℕ → ℚ) (hu0 : u 0 = 0) :
    ∀ j n : ℕ,
      (n : ℚ) * convPow (fun k => if k = 0 then 0 else u k / (k : ℚ)) (j + 1) n =
        ((j + 1 : ℕ) : ℚ) * convQ (convPow (fun k => if k = 0 then 0 else u k / (k : ℚ)) j) u n := by
  set g : ℕ → ℚ := fun k => if k = 0 then 0 else u k / (k : ℚ)
  have hwg : (fun k : ℕ => (k : ℚ) * g k) = u := by
    ext k
    cases k with
    | zero => simp [g, hu0]
    | succ k' =>
      simp only [g, Nat.succ_ne_zero, ite_false]
      have hnz : ((k' + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
  intro j
  induction j with
  | zero =>
    intro n
    rw [convPow, mul_convQ_weight]
    have h1 : convQ (fun i => (i : ℚ) * convPow g 0 i) g n = 0 := by
      unfold convQ; apply Finset.sum_eq_zero; intro i _
      cases i <;> simp [convPow]
    rw [h1, zero_add, hwg]; simp
  | succ j ih =>
    intro n
    rw [convPow, mul_convQ_weight]
    have h1 : convQ (fun i => (i : ℚ) * convPow g (j + 1) i) g n =
        ((j + 1 : ℕ) : ℚ) * convQ (convQ (convPow g j) u) g n := by
      unfold convQ; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      dsimp only
      rw [ih i]
      unfold convQ
      ring
    have h2 : convQ (convQ (convPow g j) u) g n = convQ (convPow g (j + 1)) u n := by
      have hcomm : convQ u g = convQ g u := funext (convQ_comm u g)
      rw [convQ_assoc, hcomm, ← convQ_assoc]
      rfl
    rw [h1, h2, hwg]
    push_cast; ring

private lemma expLogSeq_eq_sum_convPow (u : ℕ → ℚ) (hu0 : u 0 = 0) :
    ∀ n : ℕ, expLogSeq u n =
      ∑ j ∈ Finset.range (n + 1),
        convPow (fun k => if k = 0 then 0 else u k / (k : ℚ)) j n / (j.factorial : ℚ) := by
  set g : ℕ → ℚ := fun k => if k = 0 then 0 else u k / (k : ℚ)
  have hg0 : g 0 = 0 := rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [expLogSeq, convPow]
    | succ m =>
      have hnz : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [expLogSeq_succ_Icc, div_eq_iff hnz]
      have hsum_drop : ∑ j ∈ Finset.range (m + 2), convPow g j (m + 1) / (j.factorial : ℚ) =
          ∑ j ∈ Finset.range (m + 1), convPow g (j + 1) (m + 1) / ((j + 1).factorial : ℚ) := by
        rw [Finset.sum_range_succ']
        simp [convPow]
      rw [hsum_drop, Finset.sum_mul]
      have hterm : ∑ j ∈ Finset.range (m + 1), convPow g (j + 1) (m + 1) / ((j + 1).factorial : ℚ) * ((m + 1 : ℕ) : ℚ) =
          ∑ j ∈ Finset.range (m + 1), convQ (convPow g j) u (m + 1) / (j.factorial : ℚ) := by
        apply Finset.sum_congr rfl
        intro j _
        have hm := mul_convPow_eq u hu0 j (m + 1)
        have hfac : ((j + 1).factorial : ℚ) = ((j + 1 : ℕ) : ℚ) * (j.factorial : ℚ) := by
          rw [Nat.factorial_succ]; push_cast; rfl
        have hnz1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hnz2 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
        calc convPow g (j + 1) (m + 1) / ((j + 1).factorial : ℚ) * ((m + 1 : ℕ) : ℚ)
            = (((m + 1 : ℕ) : ℚ) * convPow g (j + 1) (m + 1)) / ((j + 1).factorial : ℚ) := by ring
          _ = (((j + 1 : ℕ) : ℚ) * convQ (convPow g j) u (m + 1)) / (((j + 1 : ℕ) : ℚ) * (j.factorial : ℚ)) := by
              rw [hm, hfac]
          _ = convQ (convPow g j) u (m + 1) / (j.factorial : ℚ) := by field_simp
      rw [hterm]
      -- Swap sums over j and k
      have hconv : ∑ j ∈ Finset.range (m + 1), convQ (convPow g j) u (m + 1) / (j.factorial : ℚ) =
          ∑ k ∈ Finset.Icc 1 (m + 1),
            u k * ∑ j ∈ Finset.range (m + 1), convPow g j (m + 1 - k) / (j.factorial : ℚ) := by
        have h1 : ∀ j : ℕ, convQ (convPow g j) u (m + 1) / (j.factorial : ℚ) =
            ∑ k ∈ Finset.Icc 1 (m + 1), u k * (convPow g j (m + 1 - k) / (j.factorial : ℚ)) := by
          intro j
          rw [convQ_comm]; unfold convQ; rw [Finset.sum_div, Finset.sum_range_succ']
          simp only [hu0, zero_mul, zero_div, add_zero]
          symm
          apply Finset.sum_bij (fun k _ => k - 1)
          · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
          · intro k1 h1 k2 h2 heq; rw [Finset.mem_Icc] at h1 h2; omega
          · intro r hr; rw [Finset.mem_range] at hr
            exact ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk; rw [Finset.mem_Icc] at hk
            rw [show k - 1 + 1 = k by omega]; ring
        rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_comm]
        apply Finset.sum_congr rfl; intro k _; rw [Finset.mul_sum]
      rw [hconv]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [ih (m + 1 - k) (by omega)]
      congr 1
      apply Finset.sum_subset
      · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
      · intro j hj hnot; rw [Finset.mem_range] at hj hnot
        rw [convPow_eq_zero_of_lt g hg0 j (m + 1 - k) (by omega), zero_div]

/-! ### Part 3: 2-adic divisibility and final congruence mod 4 -/

private def TwoAdicDiv (r : ℕ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (d : ℕ), Odd d ∧ q = ((2 ^ r : ℤ) * a : ℚ) / (d : ℚ)

private lemma TwoAdicDiv_zero (r : ℕ) : TwoAdicDiv r 0 :=
  ⟨0, 1, ⟨0, rfl⟩, by simp⟩

private lemma TwoAdicDiv_mono {r1 r2 : ℕ} {q : ℚ} (hle : r1 ≤ r2) (h : TwoAdicDiv r2 q) :
    TwoAdicDiv r1 q := by
  rcases h with ⟨a, d, hd, hq⟩
  refine ⟨2 ^ (r2 - r1) * a, d, hd, ?_⟩
  rw [hq]
  have hpow : (2 : ℤ) ^ r2 = (2 : ℤ) ^ r1 * (2 : ℤ) ^ (r2 - r1) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [hpow]; push_cast; ring

private lemma TwoAdicDiv_add {r : ℕ} {q1 q2 : ℚ} (h1 : TwoAdicDiv r q1) (h2 : TwoAdicDiv r q2) :
    TwoAdicDiv r (q1 + q2) := by
  rcases h1 with ⟨a1, d1, hd1, hq1⟩
  rcases h2 with ⟨a2, d2, hd2, hq2⟩
  have hd1nz : (d1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rcases hd1 with ⟨t, rfl⟩; omega)
  have hd2nz : (d2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rcases hd2 with ⟨t, rfl⟩; omega)
  refine ⟨a1 * (d2 : ℤ) + a2 * (d1 : ℤ), d1 * d2, hd1.mul hd2, ?_⟩
  rw [hq1, hq2]; push_cast; field_simp

private lemma TwoAdicDiv_sum {α : Type*} (s : Finset α) (f : α → ℚ) (r : ℕ)
    (h : ∀ x ∈ s, TwoAdicDiv r (f x)) : TwoAdicDiv r (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using TwoAdicDiv_zero r
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact TwoAdicDiv_add (h a (Finset.mem_insert_self a s))
      (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

private lemma TwoAdicDiv_mul {r1 r2 : ℕ} {q1 q2 : ℚ} (h1 : TwoAdicDiv r1 q1) (h2 : TwoAdicDiv r2 q2) :
    TwoAdicDiv (r1 + r2) (q1 * q2) := by
  rcases h1 with ⟨a1, d1, hd1, hq1⟩
  rcases h2 with ⟨a2, d2, hd2, hq2⟩
  refine ⟨a1 * a2, d1 * d2, hd1.mul hd2, ?_⟩
  rw [hq1, hq2, pow_add]; push_cast; ring

private lemma factorial_two_part (k : ℕ) :
    (Nat.digits 2 k).sum ≤ k ∧ ∃ u : ℕ, Odd u ∧ k.factorial = 2 ^ (k - (Nat.digits 2 k).sum) * u := by
  have hde : ∀ m : ℕ, 0 < m → (Nat.digits 2 (2 * m)).sum = (Nat.digits 2 m).sum := fun m hm => by
    have h := Nat.digits_add 2 (by decide : 1 < 2) 0 m (by decide : 0 < 2) (Or.inr hm.ne')
    simpa using congrArg List.sum h
  have hdo : ∀ m : ℕ, (Nat.digits 2 (2 * m + 1)).sum = (Nat.digits 2 m).sum + 1 := fun m => by
    have h := Nat.digits_add 2 (by decide : 1 < 2) 1 m (by decide : 1 < 2) (Or.inl (by decide))
    rw [show 1 + 2 * m = 2 * m + 1 by omega] at h
    rw [h, List.sum_cons]; omega
  induction k with
  | zero => exact ⟨by simp, 1, ⟨0, rfl⟩, by simp⟩
  | succ k ih =>
    rcases ih with ⟨hle, u, hu, hfac⟩
    have hcarry : ∀ m : ℕ, 1 ≤ m →
        ∃ t v : ℕ, Odd v ∧ m = 2 ^ t * v ∧ (Nat.digits 2 (m - 1)).sum + 1 = (Nat.digits 2 m).sum + t := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ihm =>
        intro hm1
        rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
        · have hq : 1 ≤ q := by omega
          rcases ihm q (by omega) hq with ⟨t, v, hv, hqv, hwt⟩
          refine ⟨t + 1, v, hv, by rw [hqv]; ring, ?_⟩
          rw [show q + q = 2 * q by omega, show 2 * q - 1 = 2 * (q - 1) + 1 by omega,
              hde q hq, hdo (q - 1)]
          omega
        · refine ⟨0, 2 * q + 1, ⟨q, rfl⟩, by ring, ?_⟩
          rw [show 2 * q + 1 - 1 = 2 * q by omega, hdo q]
          cases q with
          | zero => simp
          | succ q' => rw [hde (q' + 1) (by omega)]
    rcases hcarry (k + 1) (by omega) with ⟨t, v, hv, hk1, hwt⟩
    rw [show k + 1 - 1 = k by omega] at hwt
    refine ⟨by omega, v * u, hv.mul hu, ?_⟩
    rw [Nat.factorial_succ, hfac]
    have hexp : t + (k - (Nat.digits 2 k).sum) = k + 1 - (Nat.digits 2 (k + 1)).sum := by omega
    calc (k + 1) * (2 ^ (k - (Nat.digits 2 k).sum) * u)
        = (2 ^ t * v) * (2 ^ (k - (Nat.digits 2 k).sum) * u) := by rw [hk1]
      _ = 2 ^ (t + (k - (Nat.digits 2 k).sum)) * (v * u) := by rw [pow_add]; ring
      _ = 2 ^ (k + 1 - (Nat.digits 2 (k + 1)).sum) * (v * u) := by rw [hexp]

private lemma digits2_sum_pos (j : ℕ) (hj : 1 ≤ j) : 1 ≤ (Nat.digits 2 j).sum := by
  have hne : Nat.digits 2 j ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have hlast : (Nat.digits 2 j).getLast hne ≠ 0 := Nat.getLast_digit_ne_zero 2 (by omega)
  have hmem : (Nat.digits 2 j).getLast hne ∈ Nat.digits 2 j := List.getLast_mem hne
  have hle : (Nat.digits 2 j).getLast hne ≤ (Nat.digits 2 j).sum := List.le_sum_of_mem hmem
  omega

private lemma TwoAdicDiv_div_factorial {j : ℕ} {q : ℚ} (hj : 1 ≤ j) (h : TwoAdicDiv (3 * j) q) :
    TwoAdicDiv 3 (q / (j.factorial : ℚ)) := by
  rcases h with ⟨a, d, hd, hq⟩
  rcases factorial_two_part j with ⟨hle, u, hu, hfac⟩
  have hwt : 1 ≤ (Nat.digits 2 j).sum := digits2_sum_pos j hj
  set e := j - (Nat.digits 2 j).sum
  have he_le : e + 3 ≤ 3 * j := by omega
  refine ⟨2 ^ (3 * j - e - 3) * a, d * u, hd.mul hu, ?_⟩
  rw [hq, hfac]
  have hpow : (2 : ℚ) ^ (3 * j) = (2 : ℚ) ^ 3 * (2 : ℚ) ^ (3 * j - e - 3) * (2 : ℚ) ^ e := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have h2e : (2 : ℚ) ^ e ≠ 0 := by positivity
  push_cast
  rw [hpow]
  field_simp
  ring

private lemma sigma_odd_fourth_mod4 (u : ℕ) (hu : Odd u) : sigma (u ^ 4) % 4 = 1 := by
  have hu1 : 1 ≤ u := by rcases hu with ⟨k, rfl⟩; omega
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases hu_eq1 : u = 1
    · subst hu_eq1; decide
    · set p := u.minFac
      have hp : p.Prime := Nat.minFac_prime hu_eq1
      have hp_odd : Odd p := by
        have hpd := Nat.minFac_dvd u
        by_contra hnot; rw [Nat.not_odd_iff_even] at hnot
        have h2u : 2 ∣ u := dvd_trans (even_iff_two_dvd.mp hnot) hpd
        rcases h2u with ⟨r, hr⟩; rcases hu with ⟨s, hs⟩; omega
      set k := u.factorization p
      have hk1 : 1 ≤ k := by
        have := (Nat.factorization_le_iff_dvd hp.ne_zero (by omega)).mpr (Nat.minFac_dvd u) p
        simpa [hp.factorization_self] using this
      set m := u / p ^ k
      have hum : p ^ k * m = u := Nat.mul_div_cancel' (Nat.ordProj_dvd u p)
      have hm_odd : Odd m := by
        by_contra hnot; rw [Nat.not_odd_iff_even] at hnot
        have h2u : 2 ∣ u := by rw [← hum]; exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp hnot) _
        rcases h2u with ⟨r, hr⟩; rcases hu with ⟨s, hs⟩; omega
      have hcop : Nat.Coprime (p ^ k) m := by
        have hndp : ¬ (p ∣ m) := by
          intro hpm; rcases hpm with ⟨t, ht⟩
          have hdiv : p ^ (k + 1) ∣ u := ⟨t, by rw [← hum, ht, pow_succ]; ring⟩
          have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero) (by omega)).mpr hdiv p
          rw [hp.factorization_pow] at hle; simp only [Finsupp.single_eq_same] at hle; omega
        exact (hp.coprime_iff_not_dvd.mpr hndp).pow_left k
      have hpk_mod : sigma ((p ^ k) ^ 4) % 4 = 1 := by
        rw [← pow_mul, mul_comm k 4]
        have hmod : ∀ r : ℕ, sigma (p ^ (4 * r)) % 4 = 1 := by
          intro r
          induction r with
          | zero => simp [sigma]
          | succ r ihr =>
            rw [sigma_prime_pow_four_step p (r + 1) hp (by omega), show r + 1 - 1 = r by omega]
            have h4dvd : 4 ∣ (1 + p) * (1 + p ^ 2) := by
              rcases hp_odd with ⟨t, ht⟩
              refine ⟨(t + 1) * (2 * t ^ 2 + 2 * t + 1), ?_⟩; rw [ht]; ring
            have h4mul : 4 ∣ p ^ (4 * (r + 1) - 3) * (1 + p) * (1 + p ^ 2) := by
              rw [mul_assoc]; exact dvd_mul_of_dvd_right h4dvd _
            rcases h4mul with ⟨c, hc⟩
            rw [hc]; omega
        exact hmod k
      by_cases hm1 : m = 1
      · rw [← hum, hm1, mul_one]; exact hpk_mod
      · have hmlt : m < u := by
          have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
          have hmpos : 1 ≤ m := by rcases hm_odd with ⟨t, ht⟩; omega
          nlinarith
        have hm_mod := ih m hmlt hm_odd (by rcases hm_odd with ⟨t, ht⟩; omega)
        rw [← hum, mul_pow, sigma_eq_arith,
            ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime ((hcop.pow_left 4).pow_right 4),
            ← sigma_eq_arith, ← sigma_eq_arith, Nat.mul_mod, hpk_mod, hm_mod]

private def uOdd (k : ℕ) : ℚ :=
  if k = 0 then 0 else if Odd k then 2 else 0

private def uRem (k : ℕ) : ℚ :=
  if k = 0 then 0 else (w224902 k : ℚ) - uOdd k

private lemma expLogSeq_uOdd : ∀ n : ℕ, expLogSeq uOdd n = if n = 0 then 1 else 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [expLogSeq]
    | succ m =>
      rw [if_neg (Nat.succ_ne_zero m), expLogSeq_succ_Icc]
      have hnz : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [div_eq_iff hnz]
      have hsub : ∑ k ∈ Finset.Icc 1 (m + 1), uOdd k * expLogSeq uOdd (m + 1 - k) =
          ∑ k ∈ Finset.Icc 1 (m + 1), uOdd k * (if m + 1 - k = 0 then 1 else 2) := by
        apply Finset.sum_congr rfl
        intro k hk; rw [Finset.mem_Icc] at hk; rw [ih (m + 1 - k) (by omega)]
      rw [hsub]
      -- Split k = m + 1 from Icc 1 m
      have hmem : m + 1 ∈ Finset.Icc 1 (m + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      have herase : (Finset.Icc 1 (m + 1)).erase (m + 1) = Finset.Icc 1 m := by
        ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
      rw [← Finset.add_sum_erase _ _ hmem, herase, Nat.sub_self, if_pos rfl, mul_one]
      have hrest : ∑ k ∈ Finset.Icc 1 m, uOdd k * (if m + 1 - k = 0 then 1 else 2) =
          4 * (((Finset.Icc 1 m).filter Odd).card : ℚ) := by
        have h1 : ∑ k ∈ Finset.Icc 1 m, uOdd k * (if m + 1 - k = 0 then 1 else 2) =
            ∑ k ∈ Finset.Icc 1 m, if Odd k then (4 : ℚ) else 0 := by
          apply Finset.sum_congr rfl
          intro k hk; rw [Finset.mem_Icc] at hk
          rw [if_neg (by omega : m + 1 - k ≠ 0)]
          unfold uOdd; rw [if_neg (by omega : k ≠ 0)]
          split_ifs <;> ring
        rw [h1, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_comm]
      rw [hrest]
      -- Count odd numbers in Icc 1 m: equals (m + 1) / 2
      have hcnt : ((Finset.Icc 1 m).filter Odd).card = (m + 1) / 2 := by
        have hbij : ((Finset.Icc 1 m).filter Odd).card = (Finset.range ((m + 1) / 2)).card := by
          apply Finset.card_bij (fun k _ => k / 2)
          · intro k hk; rw [Finset.mem_filter, Finset.mem_Icc] at hk; rcases hk.2 with ⟨r, hr⟩; rw [Finset.mem_range]; omega
          · intro k1 h1 k2 h2 heq; rw [Finset.mem_filter] at h1 h2
            rcases h1.2 with ⟨t1, rfl⟩; rcases h2.2 with ⟨t2, rfl⟩; omega
          · intro t ht; rw [Finset.mem_range] at ht
            refine ⟨2 * t + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨t, rfl⟩⟩, by omega⟩
        rw [hbij, Finset.card_range]
      rw [hcnt]
      unfold uOdd; rw [if_neg (Nat.succ_ne_zero m)]
      rcases Nat.even_or_odd (m + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
      · have hnot : ¬ Odd (m + 1) := by rw [Nat.not_odd_iff_even]; exact ⟨t, ht⟩
        rw [if_neg hnot, zero_add]
        have hdiv : (m + 1) / 2 = t := by omega
        rw [hdiv, ht]; push_cast; ring
      · rw [if_pos ⟨t, ht⟩]
        have hdiv : (m + 1) / 2 = t := by omega
        rw [hdiv, ht]; push_cast; ring

private lemma uRem_div_twoAdic (k : ℕ) :
    TwoAdicDiv 3 (if k = 0 then 0 else uRem k / (k : ℚ)) := by
  by_cases hk0 : k = 0
  · subst hk0; simpa using TwoAdicDiv_zero 3
  · rw [if_neg hk0]
    unfold uRem uOdd
    rw [if_neg hk0, if_neg hk0]
    rcases Nat.even_or_odd k with hev | hodd
    · have hnot : ¬ Odd k := Nat.not_odd_iff_even.mpr hev
      rw [if_neg hnot, sub_zero]
      -- k = 2^e * u with e ≥ 1 and u odd
      set e := k.factorization 2
      set u := k / 2 ^ e
      have hku : 2 ^ e * u = k := Nat.mul_div_cancel' (Nat.ordProj_dvd k 2)
      have he1 : 1 ≤ e := by
        have h2d : 2 ∣ k := even_iff_two_dvd.mp hev
        have := (Nat.factorization_le_iff_dvd (by decide : 2 ≠ 0) hk0).mpr h2d 2
        simpa [Nat.Prime.factorization_self Nat.prime_two] using this
      have hu_odd : Odd u := by
        have hu_nz : u ≠ 0 := fun h => by rw [h, mul_zero] at hku; exact hk0 hku.symm
        by_contra hno; rw [Nat.not_odd_iff_even] at hno; rcases hno with ⟨t, ht⟩
        have hdiv : 2 ^ (e + 1) ∣ k := ⟨t, by rw [← hku, ht, pow_succ]; ring⟩
        have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero _ (by decide)) hk0).mpr hdiv 2
        rw [Nat.Prime.factorization_pow Nat.prime_two] at hle; simp only [Finsupp.single_eq_same] at hle; omega
      have hw : w224902 k = 2 * (2 ^ (4 * e) * sigma (u ^ 4)) := by
        rw [w224902_eq_two_mul_gSeq k (by omega)]; unfold gSeq; rw [if_neg hk0]
      refine ⟨(2 ^ (3 * e - 2) * sigma (u ^ 4) : ℕ), u, hu_odd, ?_⟩
      rw [hw, ← hku]
      have hpow : (2 : ℚ) * (2 : ℚ) ^ (4 * e) = (2 : ℚ) ^ 3 * (2 : ℚ) ^ (3 * e - 2) * (2 : ℚ) ^ e := by
        calc (2 : ℚ) * (2 : ℚ) ^ (4 * e) = (2 : ℚ) ^ (1 + 4 * e) := by rw [pow_add, pow_one]
          _ = (2 : ℚ) ^ (3 + (3 * e - 2) + e) := by congr 1; omega
          _ = (2 : ℚ) ^ 3 * (2 : ℚ) ^ (3 * e - 2) * (2 : ℚ) ^ e := by rw [pow_add, pow_add]
      have h2e : (2 : ℚ) ^ e ≠ 0 := by positivity
      have hunz : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rcases hu_odd with ⟨t, ht⟩; omega)
      push_cast
      calc (2 * (2 ^ (4 * e) * (sigma (u ^ 4) : ℚ))) / (2 ^ e * (u : ℚ))
          = ((2 * 2 ^ (4 * e)) * (sigma (u ^ 4) : ℚ)) / (2 ^ e * (u : ℚ)) := by ring
        _ = ((2 ^ 3 * 2 ^ (3 * e - 2) * 2 ^ e) * (sigma (u ^ 4) : ℚ)) / (2 ^ e * (u : ℚ)) := by rw [hpow]
        _ = (2 ^ 3 * (2 ^ (3 * e - 2) * (sigma (u ^ 4) : ℚ))) / (u : ℚ) := by field_simp
    · rw [if_pos hodd]
      have hfac0 : k.factorization 2 = 0 := by
        have hnd2 : ¬ (2 ∣ k) := fun h => by rcases h with ⟨t, rfl⟩; rcases hodd with ⟨s, hs⟩; omega
        by_contra hne
        have hmem : 2 ∈ k.primeFactors := by
          simpa [Nat.support_factorization] using Finsupp.mem_support_iff.mpr hne
        exact hnd2 (Nat.dvd_of_mem_primeFactors hmem)
      have hw : w224902 k = 2 * sigma (k ^ 4) := by
        rw [w224902_eq_two_mul_gSeq k (by omega)]; unfold gSeq; rw [if_neg hk0, hfac0]; simp
      have hmod4 := sigma_odd_fourth_mod4 k hodd
      have h8 : ∃ t : ℕ, 2 * sigma (k ^ 4) = 8 * t + 2 := ⟨sigma (k ^ 4) / 4, by omega⟩
      rcases h8 with ⟨t, ht⟩
      refine ⟨(t : ℤ), k, hodd, ?_⟩
      rw [hw, ht]; push_cast; ring

private lemma expLogSeq_uRem_twoAdic (n : ℕ) (hn : 1 ≤ n) :
    TwoAdicDiv 3 (expLogSeq uRem n) := by
  have hu0 : uRem 0 = 0 := rfl
  rw [expLogSeq_eq_sum_convPow uRem hu0 n]
  rw [Finset.sum_range_succ']
  have h0 : convPow (fun k => if k = 0 then 0 else uRem k / (k : ℚ)) 0 n / ((0 : ℕ).factorial : ℚ) = 0 := by
    simp [convPow, show n ≠ 0 by omega]
  rw [h0, add_zero]
  apply TwoAdicDiv_sum
  intro j _
  apply TwoAdicDiv_div_factorial (by omega : 1 ≤ j + 1)
  -- Show TwoAdicDiv (3 * (j + 1)) (convPow g (j + 1) n)
  set g : ℕ → ℚ := fun k => if k = 0 then 0 else uRem k / (k : ℚ)
  have hpow : ∀ r m : ℕ, TwoAdicDiv (3 * r) (convPow g r m) := by
    intro r
    induction r with
    | zero =>
      intro m; rw [convPow]
      by_cases hm : m = 0
      · rw [if_pos hm]; exact ⟨1, 1, ⟨0, rfl⟩, by simp⟩
      · rw [if_neg hm]; exact TwoAdicDiv_zero 0
    | succ r ihr =>
      intro m; rw [convPow]; unfold convQ
      rw [show 3 * (r + 1) = 3 * r + 3 by omega]
      apply TwoAdicDiv_sum
      intro i _
      exact TwoAdicDiv_mul (ihr i) (uRem_div_twoAdic (m - i))
  exact hpow (j + 1) n

private lemma prove_main :
    ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, a224902 n = (m : ℚ) ∧ m % 4 = 2 := by
  intro n hn
  rcases a224902_is_nat n with ⟨m, hm⟩
  refine ⟨m, hm, ?_⟩
  have hconv : a224902 n = convQ (expLogSeq uOdd) (expLogSeq uRem) n := by
    rw [expLogSeq_conv]
    unfold a224902
    apply expLogSeq_congr n
    intro k hk1 _
    unfold uRem uOdd
    simp only [if_neg (by omega : k ≠ 0)]
    ring
  rw [hm] at hconv
  unfold convQ at hconv
  rw [Finset.sum_range_succ] at hconv
  simp only [Nat.sub_self, expLogSeq, expLogSeq_uOdd n, if_neg (by omega : n ≠ 0), mul_one] at hconv
  have hrem_div : TwoAdicDiv 3 (∑ i ∈ Finset.range n, expLogSeq uOdd i * expLogSeq uRem (n - i)) := by
    apply TwoAdicDiv_sum
    intro i hi
    rw [Finset.mem_range] at hi
    rw [expLogSeq_uOdd i]
    have hb := expLogSeq_uRem_twoAdic (n - i) (by omega)
    by_cases hi0 : i = 0
    · rw [if_pos hi0, one_mul]; exact hb
    · rw [if_neg hi0]
      rcases hb with ⟨a, d, hd, hq⟩
      exact ⟨2 * a, d, hd, by rw [hq]; push_cast; ring⟩
  rcases hrem_div with ⟨a, d, hd, hsum⟩
  rw [hsum] at hconv
  have hdnz : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rcases hd with ⟨t, rfl⟩; omega)
  have hcross_q : ((m : ℤ) - 2 : ℚ) * (d : ℚ) = ((8 * a : ℤ) : ℚ) := by
    have h1 : (((2 : ℤ) ^ 3 : ℤ) * a : ℚ) / (d : ℚ) = (m : ℚ) - 2 := by linarith
    have h2 : (((2 : ℤ) ^ 3 : ℤ) * a : ℚ) = ((m : ℚ) - 2) * (d : ℚ) := (div_eq_iff hdnz).mp h1
    push_cast at h2 ⊢
    linarith
  have hcross_z : ((m : ℤ) - 2) * (d : ℤ) = 8 * a := by exact_mod_cast hcross_q
  rcases hd with ⟨t, rfl⟩
  have hmod4 : ((m : ℤ) - 2) * (2 * (t : ℤ) + 1) % 4 = 0 := by
    have : ((m : ℤ) - 2) * (2 * (t : ℤ) + 1) = 8 * a := by exact_mod_cast hcross_z
    omega
  rw [Int.mul_emod] at hmod4
  have ht4 : (2 * (t : ℤ) + 1) % 4 = 1 ∨ (2 * (t : ℤ) + 1) % 4 = 3 := by omega
  rcases ht4 with ht1 | ht3
  · rw [ht1] at hmod4; omega
  · rw [ht3] at hmod4; omega

end OMA.P_oeis_a224902

theorem OMA.solution : type_of% @OMA.S_oeis_a224902.main :=
  OMA.P_oeis_a224902.prove_main
