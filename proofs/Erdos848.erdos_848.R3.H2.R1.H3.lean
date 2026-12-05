import OMAReductions.R_Erdos848_erdos_848_R3_H2_R1
import Mathlib

/-!
# Proof of `Erdos848.erdos_848.R3.H2.R1.H3`

The range `6156319 ≤ N ≤ 29549107` lies inside `5000000 < N < 160000000`, which is the range of
the merged step `Erdos848.erdos_848.R1.H2.R1.H1`. Its proof (PR #65209 by @minimumnz) is
included unchanged below, with its target restated as the local `WBound`. The transfer from
the bound for the type-representative neighbourhood to the bound for `A` is the `main` of the
merged reduction `Erdos848.erdos_848.R1.H2.R1` (PR #4799 by @marcusbuffett).
-/

open scoped BigOperators Finset Nat.Prime

namespace OMA.P_Erdos848_R1_H2_R1_H1

open Finset

/- ### Section 1: Exact Prime Counting and Quarter-Bit Chebyshev θ Lower Bound up to 32768 -/

private def smallPrimes181 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
   167, 173, 179, 181]

private def isPrimeCand32k (n : ℕ) : Bool :=
  if n < 2 then false
  else if n ≤ 181 then smallPrimes181.contains n
  else smallPrimes181.all (fun q => n % q != 0)

private lemma smallPrimes181_bounds {q : ℕ} (hq : q ∈ smallPrimes181) : 2 ≤ q ∧ q ≤ 181 := by
  have hchk : smallPrimes181.all (fun x => decide (2 ≤ x ∧ x ≤ 181)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hchk q hq)

private lemma prime_imp_isPrimeCand32k {p : ℕ} (hp : p.Prime) : isPrimeCand32k p = true := by
  unfold isPrimeCand32k
  have hp2 : ¬ p < 2 := Nat.not_lt.mpr hp.two_le
  rw [if_neg hp2]
  split_ifs with h181
  · have hchk : ∀ n : Fin 182, n.val.Prime → smallPrimes181.contains n.val = true := by decide +kernel
    exact hchk ⟨p, by omega⟩ hp
  · rw [List.all_eq_true]
    intro q hq
    have ⟨hq2, hq181⟩ := smallPrimes181_bounds hq
    simp only [bne_iff_ne, ne_eq]
    intro hmod
    have hd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd q hd with h1 | hself <;> omega

private lemma isPrimeCand32k_imp_prime {n : ℕ} (hn : n ≤ 32760) (hc : isPrimeCand32k n = true) :
    n.Prime := by
  unfold isPrimeCand32k at hc
  by_cases h2 : n < 2
  · simp [h2] at hc
  · rw [if_neg h2] at hc
    by_cases h181 : n ≤ 181
    · rw [if_pos h181] at hc
      have hchk : ∀ m : Fin 182, smallPrimes181.contains m.val = true → m.val.Prime := by decide +kernel
      exact hchk ⟨n, by omega⟩ hc
    · rw [if_neg h181] at hc
      by_contra hnp
      have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hm181 : n.minFac ≤ 181 := by nlinarith
      have hmp : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hchk : ∀ q : Fin 182, q.val.Prime → q.val ∈ smallPrimes181 := by decide +kernel
      have hmem : n.minFac ∈ smallPrimes181 := hchk ⟨n.minFac, by omega⟩ hmp
      have hne := List.all_eq_true.mp hc n.minFac hmem
      simp only [bne_iff_ne, ne_eq] at hne
      exact hne (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

private def log2Quarter (n : ℕ) : ℕ :=
  if n < 2 then 0
  else
    let k := Nat.log2 n
    let n4 := n * n * n * n
    let base := 2 ^ (4 * k)
    if base * 8 ≤ n4 then 4 * k + 3
    else if base * 4 ≤ n4 then 4 * k + 2
    else if base * 2 ≤ n4 then 4 * k + 1
    else 4 * k

private lemma two_pow_log2Quarter_le {n : ℕ} (hn : 2 ≤ n) : 2 ^ log2Quarter n ≤ n ^ 4 := by
  unfold log2Quarter
  have hnot : ¬ n < 2 := by omega
  rw [if_neg hnot]
  dsimp only
  have hn4 : n * n * n * n = n ^ 4 := by ring
  rw [hn4]
  split_ifs with h3 h2 h1
  · calc 2 ^ (4 * Nat.log2 n + 3) = 2 ^ (4 * Nat.log2 n) * 8 := by rw [pow_add]; norm_num
      _ ≤ n ^ 4 := h3
  · calc 2 ^ (4 * Nat.log2 n + 2) = 2 ^ (4 * Nat.log2 n) * 4 := by rw [pow_add]; norm_num
      _ ≤ n ^ 4 := h2
  · calc 2 ^ (4 * Nat.log2 n + 1) = 2 ^ (4 * Nat.log2 n) * 2 := by rw [pow_add]; norm_num
      _ ≤ n ^ 4 := h1
  · have hbase : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (by omega)
    calc 2 ^ (4 * Nat.log2 n) = (2 ^ Nat.log2 n) ^ 4 := by rw [mul_comm, pow_mul]
      _ ≤ n ^ 4 := Nat.pow_le_pow_left hbase 4

private def statsStep (n : ℕ) : ℕ × ℕ × ℕ :=
  if isPrimeCand32k n then
    (1, if n % 4 == 1 then 1 else 0, if n ≤ 32760 then log2Quarter n else 0)
  else (0, 0, 0)

private def add3 (a b : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

private def statsPow2 : ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, start => statsStep start
  | k + 1, start => add3 (statsPow2 k start) (statsPow2 k (start + 2 ^ k))

private lemma statsPow2_eq_sums (k start : ℕ) :
    (statsPow2 k start).1 = ∑ x ∈ Finset.Ico start (start + 2 ^ k), (statsStep x).1 ∧
    (statsPow2 k start).2.1 = ∑ x ∈ Finset.Ico start (start + 2 ^ k), (statsStep x).2.1 ∧
    (statsPow2 k start).2.2 = ∑ x ∈ Finset.Ico start (start + 2 ^ k), (statsStep x).2.2 := by
  induction k generalizing start with
  | zero =>
    have hIco : Finset.Ico start (start + 2 ^ 0) = {start} := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_singleton, pow_zero]; omega
    rw [hIco]; simp [statsPow2]
  | succ k ih =>
    have h1 := ih start
    have h2 := ih (start + 2 ^ k)
    have hsplit : Finset.Ico start (start + 2 ^ (k + 1)) =
        Finset.Ico start (start + 2 ^ k) ∪ Finset.Ico (start + 2 ^ k) (start + 2 ^ k + 2 ^ k) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_union, pow_succ]; omega
    have hdisj : Disjoint (Finset.Ico start (start + 2 ^ k))
        (Finset.Ico (start + 2 ^ k) (start + 2 ^ k + 2 ^ k)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Ico] at hx1 hx2; omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_union hdisj, Finset.sum_union hdisj]
    simp only [statsPow2, add3, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, and_self]

private lemma stats_p12_0 : statsPow2 12 0 = (564, 276, 22953) := by decide +kernel
private lemma stats_p12_1 : statsPow2 12 4096 = (464, 233, 23059) := by decide +kernel
private lemma stats_p12_2 : statsPow2 12 8192 = (441, 215, 23276) := by decide +kernel
private lemma stats_p12_3 : statsPow2 12 12288 = (431, 217, 23545) := by decide +kernel
private lemma stats_p12_4 : statsPow2 12 16384 = (412, 210, 23173) := by decide +kernel
private lemma stats_p12_5 : statsPow2 12 20480 = (413, 204, 23681) := by decide +kernel
private lemma stats_p12_6 : statsPow2 12 24576 = (399, 199, 23256) := by decide +kernel
private lemma stats_p12_7 : statsPow2 12 28672 = (388, 192, 22892) := by decide +kernel

private lemma stats_p13_0 : statsPow2 13 0 = (1028, 509, 46012) := by
  rw [statsPow2, show (0 : ℕ) + 2 ^ 12 = 4096 by decide, stats_p12_0, stats_p12_1]; rfl

private lemma stats_p14_0 : statsPow2 14 0 = (1900, 941, 92833) := by
  have h13_1 : statsPow2 13 8192 = (872, 432, 46821) := by
    rw [statsPow2, show (8192 : ℕ) + 2 ^ 12 = 12288 by decide, stats_p12_2, stats_p12_3]; rfl
  rw [statsPow2, show (0 : ℕ) + 2 ^ 13 = 8192 by decide, stats_p13_0, h13_1]; rfl

private lemma stats_p15_0 : statsPow2 15 0 = (3512, 1746, 185835) := by
  have h13_2 : statsPow2 13 16384 = (825, 414, 46854) := by
    rw [statsPow2, show (16384 : ℕ) + 2 ^ 12 = 20480 by decide, stats_p12_4, stats_p12_5]; rfl
  have h13_3 : statsPow2 13 24576 = (787, 391, 46148) := by
    rw [statsPow2, show (24576 : ℕ) + 2 ^ 12 = 28672 by decide, stats_p12_6, stats_p12_7]; rfl
  have h14_1 : statsPow2 14 16384 = (1612, 805, 93002) := by
    rw [statsPow2, show (16384 : ℕ) + 2 ^ 13 = 24576 by decide, h13_2, h13_3]; rfl
  rw [statsPow2, show (0 : ℕ) + 2 ^ 14 = 16384 by decide, stats_p14_0, h14_1]; rfl

private lemma not_prime_even_gt2 {M : ℕ} (h2 : 2 ∣ M) (hgt : 2 < M) : ¬ M.Prime := by
  intro h; rcases h.eq_one_or_self_of_dvd 2 h2 with h1 | h2' <;> omega

private lemma primesLE_le_of_sum {M B : ℕ} (hM : ¬ M.Prime)
    (hsum : ∑ x ∈ Finset.Ico 0 M, (statsStep x).1 = B) :
    (Nat.primesLE M).card ≤ B := by
  calc (Nat.primesLE M).card
      = ∑ _p ∈ Nat.primesLE M, 1 := Finset.card_eq_sum_ones _
    _ ≤ ∑ p ∈ Nat.primesLE M, (statsStep p).1 := by
        apply Finset.sum_le_sum; intro p hp
        simp [statsStep, prime_imp_isPrimeCand32k (Nat.mem_primesLE.mp hp).2]
    _ ≤ ∑ x ∈ Finset.Ico 0 M, (statsStep x).1 := by
        apply Finset.sum_le_sum_of_subset; intro p hp
        have ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
        have hne : p ≠ M := fun h => hM (h ▸ hpr)
        exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩
    _ = B := hsum

private lemma primesLE_mod4_le_of_sum {M B : ℕ} (hM : ¬ M.Prime)
    (hsum : ∑ x ∈ Finset.Ico 0 M, (statsStep x).2.1 = B) :
    ((Nat.primesLE M).filter (fun p => p % 4 = 1)).card ≤ B := by
  calc ((Nat.primesLE M).filter (fun p => p % 4 = 1)).card
      = ∑ _p ∈ (Nat.primesLE M).filter (fun p => p % 4 = 1), 1 := Finset.card_eq_sum_ones _
    _ ≤ ∑ p ∈ (Nat.primesLE M).filter (fun p => p % 4 = 1), (statsStep p).2.1 := by
        apply Finset.sum_le_sum; intro p hp
        have ⟨hm, h4⟩ := Finset.mem_filter.mp hp
        simp [statsStep, prime_imp_isPrimeCand32k (Nat.mem_primesLE.mp hm).2, h4]
    _ ≤ ∑ x ∈ Finset.Ico 0 M, (statsStep x).2.1 := by
        apply Finset.sum_le_sum_of_subset; intro p hp
        have ⟨hle, hpr⟩ := Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1
        have hne : p ≠ M := fun h => hM (h ▸ hpr)
        exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩
    _ = B := hsum

private lemma primesLE_3162_le : (Nat.primesLE 3162).card ≤ 446 := by
  have hchk : (List.range 3162).countP isPrimeCand32k ≤ 446 := by decide +kernel
  have hsub : Nat.primesLE 3162 ⊆ ((List.range 3162).filter isPrimeCand32k).toFinset := fun p hp => by
    have ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
    have hne : p ≠ 3162 := fun h => not_prime_even_gt2 ⟨1581, by norm_num⟩ (by norm_num) (h ▸ hpr)
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), prime_imp_isPrimeCand32k hpr⟩)
  calc (Nat.primesLE 3162).card
      ≤ (((List.range 3162).filter isPrimeCand32k).toFinset).card := Finset.card_le_card hsub
    _ ≤ ((List.range 3162).filter isPrimeCand32k).length := List.toFinset_card_le _
    _ = (List.range 3162).countP isPrimeCand32k := (List.countP_eq_length_filter ..).symm
    _ ≤ 446 := hchk

private lemma primesLE_4096_le : (Nat.primesLE 4096).card ≤ 564 := by
  apply primesLE_le_of_sum (not_prime_even_gt2 ⟨2048, by norm_num⟩ (by norm_num))
  have h := (statsPow2_eq_sums 12 0).1; rw [stats_p12_0] at h
  have h0 : (0 : ℕ) + 2 ^ 12 = 4096 := by norm_num
  rw [h0] at h; exact h.symm

private lemma primesLE_8192_le : (Nat.primesLE 8192).card ≤ 1028 := by
  apply primesLE_le_of_sum (not_prime_even_gt2 ⟨4096, by norm_num⟩ (by norm_num))
  have h := (statsPow2_eq_sums 13 0).1; rw [stats_p13_0] at h
  have h0 : (0 : ℕ) + 2 ^ 13 = 8192 := by norm_num
  rw [h0] at h; exact h.symm

private lemma primesLE_16384_le : (Nat.primesLE 16384).card ≤ 1900 := by
  apply primesLE_le_of_sum (not_prime_even_gt2 ⟨8192, by norm_num⟩ (by norm_num))
  have h := (statsPow2_eq_sums 14 0).1; rw [stats_p14_0] at h
  have h0 : (0 : ℕ) + 2 ^ 14 = 16384 := by norm_num
  rw [h0] at h; exact h.symm

private lemma primesLE_32768_le : (Nat.primesLE 32768).card ≤ 3512 := by
  apply primesLE_le_of_sum (not_prime_even_gt2 ⟨16384, by norm_num⟩ (by norm_num))
  have h := (statsPow2_eq_sums 15 0).1; rw [stats_p15_0] at h
  have h0 : (0 : ℕ) + 2 ^ 15 = 32768 := by norm_num
  rw [h0] at h; exact h.symm

private lemma primesLE_4096_mod4_le : ((Nat.primesLE 4096).filter (fun p => p % 4 = 1)).card ≤ 276 := by
  apply primesLE_mod4_le_of_sum (not_prime_even_gt2 ⟨2048, by norm_num⟩ (by norm_num))
  have h := (statsPow2_eq_sums 12 0).2.1; rw [stats_p12_0] at h
  have h0 : (0 : ℕ) + 2 ^ 12 = 4096 := by norm_num
  rw [h0] at h; exact h.symm

private lemma primesLE_8192_mod4_le : ((Nat.primesLE 8192).filter (fun p => p % 4 = 1)).card ≤ 509 := by
  apply primesLE_mod4_le_of_sum (not_prime_even_gt2 ⟨4096, by norm_num⟩ (by norm_num))
  have h := (statsPow2_eq_sums 13 0).2.1; rw [stats_p13_0] at h
  have h0 : (0 : ℕ) + 2 ^ 13 = 8192 := by norm_num
  rw [h0] at h; exact h.symm

private lemma primesLE_16384_mod4_le : ((Nat.primesLE 16384).filter (fun p => p % 4 = 1)).card ≤ 941 := by
  apply primesLE_mod4_le_of_sum (not_prime_even_gt2 ⟨8192, by norm_num⟩ (by norm_num))
  have h := (statsPow2_eq_sums 14 0).2.1; rw [stats_p14_0] at h
  have h0 : (0 : ℕ) + 2 ^ 14 = 16384 := by norm_num
  rw [h0] at h; exact h.symm

private lemma primesLE_32768_mod4_le : ((Nat.primesLE 32768).filter (fun p => p % 4 = 1)).card ≤ 1746 := by
  apply primesLE_mod4_le_of_sum (not_prime_even_gt2 ⟨16384, by norm_num⟩ (by norm_num))
  have h := (statsPow2_eq_sums 15 0).2.1; rw [stats_p15_0] at h
  have h0 : (0 : ℕ) + 2 ^ 15 = 32768 := by norm_num
  rw [h0] at h; exact h.symm

private lemma theta_32768_ge : (185835 : ℝ) * Real.log 2 ≤ 4 * Chebyshev.theta ((32768 : ℕ) : ℝ) := by
  have hsum : ∑ x ∈ Finset.Ico 0 32768, (statsStep x).2.2 = 185835 := by
    have h := (statsPow2_eq_sums 15 0).2.2
    rw [stats_p15_0] at h
    have h0 : (0 : ℕ) + 2 ^ 15 = 32768 := by norm_num
    rw [h0] at h; exact h.symm
  rw [Chebyshev.theta_eq_sum_primesLE_log]
  have hsub : ((Finset.Ico 0 32768).filter (fun x => isPrimeCand32k x = true ∧ x ≤ 32760)) ⊆
      Nat.primesLE 32768 := by
    intro x hx
    have ⟨_, hc, hle⟩ := Finset.mem_filter.mp hx
    exact Nat.mem_primesLE.mpr ⟨by omega, isPrimeCand32k_imp_prime hle hc⟩
  have h1 : (185835 : ℕ) =
      ∑ x ∈ (Finset.Ico 0 32768).filter (fun x => isPrimeCand32k x = true ∧ x ≤ 32760),
        log2Quarter x := by
    rw [← hsum, ← Finset.sum_filter_add_sum_filter_not (Finset.Ico 0 32768)
      (fun x => isPrimeCand32k x = true ∧ x ≤ 32760)]
    have hzero : ∑ x ∈ (Finset.Ico 0 32768).filter
        (fun x => ¬ (isPrimeCand32k x = true ∧ x ≤ 32760)), (statsStep x).2.2 = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      have hnot := (Finset.mem_filter.mp hx).2
      unfold statsStep
      by_cases hc : isPrimeCand32k x = true
      · have hgt : ¬ x ≤ 32760 := fun hle => hnot ⟨hc, hle⟩
        simp [hc, hgt]
      · simp [hc]
    rw [hzero, add_zero]
    apply Finset.sum_congr rfl; intro x hx
    have ⟨hc, hle⟩ := (Finset.mem_filter.mp hx).2
    simp [statsStep, hc, hle]
  calc (185835 : ℝ) * Real.log 2
      = ((∑ x ∈ (Finset.Ico 0 32768).filter (fun x => isPrimeCand32k x = true ∧ x ≤ 32760),
          log2Quarter x : ℕ) : ℝ) * Real.log 2 := by rw [← h1]; norm_num
    _ = ∑ x ∈ (Finset.Ico 0 32768).filter (fun x => isPrimeCand32k x = true ∧ x ≤ 32760),
          (log2Quarter x : ℝ) * Real.log 2 := by rw [Nat.cast_sum, Finset.sum_mul]
    _ ≤ ∑ x ∈ (Finset.Ico 0 32768).filter (fun x => isPrimeCand32k x = true ∧ x ≤ 32760),
          4 * Real.log (x : ℝ) := by
        apply Finset.sum_le_sum; intro x hx
        have hxpr := (Nat.mem_primesLE.mp (hsub hx)).2
        have hpow : (2 : ℕ) ^ log2Quarter x ≤ x ^ 4 := two_pow_log2Quarter_le hxpr.two_le
        have hpowR : (2 : ℝ) ^ log2Quarter x ≤ (x : ℝ) ^ 4 := by exact_mod_cast hpow
        have hlog := Real.log_le_log (by positivity) hpowR
        simpa [Real.log_pow] using hlog
    _ = 4 * ∑ x ∈ (Finset.Ico 0 32768).filter (fun x => isPrimeCand32k x = true ∧ x ≤ 32760),
          Real.log (x : ℝ) := (Finset.mul_sum ..).symm
    _ ≤ 4 * ∑ x ∈ Nat.primesLE 32768, Real.log (x : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro x hx _; exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hx).2.one_lt.le)

private lemma prime_count_32k_gt {X : ℕ} (hX : 32768 ≤ X) :
    60 * ((Nat.primesLE X).filter (fun p => 32768 < p)).card + 185835 ≤ 8 * X := by
  let L := (Nat.primesLE X).filter (fun p => 32768 < p)
  have hdisj : Disjoint (Nat.primesLE 32768) L := Finset.disjoint_left.mpr fun p hp1 hp2 => by
    have h1 := (Nat.mem_primesLE.mp hp1).1; have h2 := (Finset.mem_filter.mp hp2).2; omega
  have hunion : Nat.primesLE 32768 ∪ L ⊆ Nat.primesLE X := fun p hp => by
    rcases Finset.mem_union.mp hp with h1 | h2
    · exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp h1).1.trans hX, (Nat.mem_primesLE.mp h1).2⟩
    · exact (Finset.mem_filter.mp h2).1
  have hLtheta : (L.card : ℝ) * (15 * Real.log 2) + Chebyshev.theta ((32768 : ℕ) : ℝ) ≤
      Chebyshev.theta (X : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
    have hLlog : (L.card : ℝ) * (15 * Real.log 2) ≤ ∑ p ∈ L, Real.log (p : ℝ) := by
      calc (L.card : ℝ) * (15 * Real.log 2) = ∑ _p ∈ L, (15 * Real.log 2) := by simp
        _ ≤ ∑ p ∈ L, Real.log (p : ℝ) := by
            apply Finset.sum_le_sum; intro p hp
            have hgt := (Finset.mem_filter.mp hp).2
            have hpow : ((2 : ℝ) ^ (15 : ℕ)) ≤ (p : ℝ) := by
              have : (2 : ℕ) ^ 15 = 32768 := by decide
              exact_mod_cast (show 2 ^ 15 ≤ p by omega)
            simpa [Real.log_pow] using Real.log_le_log (by positivity) hpow
    have hsum_union : (∑ p ∈ Nat.primesLE 32768, Real.log (p : ℝ)) + (∑ p ∈ L, Real.log (p : ℝ)) ≤
        ∑ p ∈ Nat.primesLE X, Real.log (p : ℝ) := by
      rw [← Finset.sum_union hdisj]
      apply Finset.sum_le_sum_of_subset_of_nonneg hunion
      intro p hp _; exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le)
    linarith
  have hupper := Chebyshev.theta_le_log4_mul_x (x := (X : ℝ)) (by positivity)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [hlog4] at hupper
  have hth := theta_32768_ge
  have hLbound : (60 : ℝ) * (L.card : ℝ) + 185835 ≤ 8 * (X : ℝ) := by
    apply (mul_le_mul_iff_right₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp
    linarith
  exact_mod_cast hLbound

private lemma prime_count_32k {X : ℕ} (hX : 32768 ≤ X) :
    60 * (Nat.primesLE X).card ≤ 8 * X + 60 * 428 := by
  let L := (Nat.primesLE X).filter (fun p => 32768 < p)
  let S := (Nat.primesLE X).filter (fun p => ¬ 32768 < p)
  have hpart : L.card + S.card = (Nat.primesLE X).card := Finset.card_filter_add_card_filter_not _
  have hSsub : S ⊆ Nat.primesLE 32768 := fun p hp => by
    have ⟨hm, hle⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨by omega, (Nat.mem_primesLE.mp hm).2⟩
  have hScard : S.card ≤ 3512 := (Finset.card_le_card hSsub).trans primesLE_32768_le
  have hL : 60 * L.card + 185835 ≤ 8 * X := prime_count_32k_gt hX
  omega

private lemma prime_count_32k_mod4 {X : ℕ} (hX : 32768 ≤ X) :
    60 * ((Nat.primesLE X).filter (fun p => p % 4 = 1)).card + 60 * 1338 ≤ 8 * X := by
  have hsub : (Nat.primesLE X).filter (fun p => p % 4 = 1) ⊆
      ((Nat.primesLE 32768).filter (fun p => p % 4 = 1)) ∪
      ((Nat.primesLE X).filter (fun p => 32768 < p)) := fun p hp => by
    have ⟨hm, hm4⟩ := Finset.mem_filter.mp hp
    by_cases hgt : 32768 < p
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, hgt⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Nat.mem_primesLE.mpr ⟨by omega, (Nat.mem_primesLE.mp hm).2⟩, hm4⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hS := primesLE_32768_mod4_le
  have hL := prime_count_32k_gt hX
  omega


/- ### Section 2: Elementary Modular Counting, Reciprocal Prime-Square Sums, and CRT Complement -/

private lemma exists_prime_sq_dvd {n : ℕ} (h : ¬ Squarefree n) : ∃ p, p.Prime ∧ p * p ∣ n := by
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push Not at h
  exact h

private lemma not_sq_dvd_of_dvd {p a b : ℕ} (hp : p.Prime) (hpb : p ∣ b) : ¬ p * p ∣ a * b + 1 := by
  intro h
  have h1 : p ∣ a * b + 1 := dvd_trans (dvd_mul_left p p) h
  have h2 : p ∣ a * b := dvd_mul_of_dvd_right hpb a
  have h3 : p ∣ 1 := (Nat.dvd_add_right h2).mp h1
  exact hp.one_lt.ne' (Nat.dvd_one.mp h3)

private lemma prime_sq_dvd_mul_add_one_iff {p b : ℕ} (hp : p.Prime) (hpb : ¬ p ∣ b) :
    ∃ c < p * p, ∀ a, p * p ∣ a * b + 1 ↔ a % (p * p) = c := by
  have hpp : 0 < p * p := Nat.mul_pos hp.pos hp.pos
  have hcop : Nat.Coprime b (p * p) :=
    Nat.Coprime.mul_right (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpb))
      (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpb))
  set u := ((ZMod.unitOfCoprime b hcop)⁻¹ : (ZMod (p * p))ˣ)
  set c := ((-(u : ZMod (p * p))).val) with hc
  have : NeZero (p * p) := ⟨hpp.ne'⟩
  refine ⟨c, ZMod.val_lt _, fun a => ?_⟩
  have hb : ((b : ZMod (p * p)) * (u : ZMod (p * p))) = 1 := by
    have := Units.mul_inv (ZMod.unitOfCoprime b hcop)
    simp [u, ZMod.coe_unitOfCoprime] at this ⊢
  rw [← ZMod.natCast_eq_zero_iff]
  constructor
  · intro h
    have h' : ((a : ZMod (p * p)) * b + 1) = 0 := by exact_mod_cast h
    have : (a : ZMod (p * p)) = -(u : ZMod (p * p)) := by
      have := congrArg (· * (u : ZMod (p * p))) h'
      simp only [add_mul, zero_mul, one_mul, mul_assoc, hb, mul_one] at this
      exact eq_neg_of_add_eq_zero_left this
    rw [hc, ← this, ZMod.val_natCast]
  · intro h
    have : (a : ZMod (p * p)) = -(u : ZMod (p * p)) := by
      rw [← ZMod.natCast_mod a (p * p), h, hc, ZMod.natCast_zmod_val]
    push_cast
    rw [this, neg_mul, mul_comm (u : ZMod (p * p)) (b : ZMod (p * p)), hb, neg_add_cancel]

private lemma card_Icc_mod_le (N m r : ℕ) (hm : 0 < m) :
    ((Finset.Icc 1 N).filter (fun a => a % m = r)).card ≤ N / m + 1 := by
  have hinj : Set.InjOn (fun a => a / m)
      (((Finset.Icc 1 N).filter (fun a => a % m = r)) : Set ℕ) := by
    intro x hx y hy hdiv
    dsimp only at hdiv
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    have h1 := Nat.div_add_mod x m
    have h2 := Nat.div_add_mod y m
    rw [hdiv, hx'] at h1
    rw [hy'] at h2
    linarith
  have hmaps : Set.MapsTo (fun a => a / m)
      (((Finset.Icc 1 N).filter (fun a => a % m = r)) : Set ℕ)
      ((Finset.range (N / m + 1)) : Set ℕ) := by
    intro x hx
    have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hle))
  simpa using Finset.card_le_card_of_injOn (fun a => a / m) hmaps hinj

private lemma card_Icc_mod_le_one {N m r : ℕ} (hNm : N < m) :
    ((Finset.Icc 1 N).filter (fun a => a % m = r)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have hx1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
  have hy1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1
  have hxm := (Finset.mem_filter.mp hx).2
  have hym := (Finset.mem_filter.mp hy).2
  have hdx : x % m = x := Nat.mod_eq_of_lt (by omega)
  have hdy : y % m = y := Nat.mod_eq_of_lt (by omega)
  omega

private lemma card_Icc_mod_coprime_le {N m₁ m₂ r₁ r₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hcop : Nat.Coprime m₁ m₂) :
    ((Finset.Icc 1 N).filter (fun a => a % m₁ = r₁ ∧ a % m₂ = r₂)).card ≤ N / (m₁ * m₂) + 1 := by
  let S := (Finset.Icc 1 N).filter (fun a => a % m₁ = r₁ ∧ a % m₂ = r₂)
  change S.card ≤ N / (m₁ * m₂) + 1
  by_cases hne : S.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hne
    have hsub : S ⊆ (Finset.Icc 1 N).filter (fun a => a % (m₁ * m₂) = a₀ % (m₁ * m₂)) := by
      intro a ha
      have haI := (Finset.mem_filter.mp ha).1
      have ⟨ha1, ha2⟩ := (Finset.mem_filter.mp ha).2
      have ⟨h01, h02⟩ := (Finset.mem_filter.mp ha₀).2
      have hm1 : a ≡ a₀ [MOD m₁] := by change a % m₁ = a₀ % m₁; omega
      have hm2 : a ≡ a₀ [MOD m₂] := by change a % m₂ = a₀ % m₂; omega
      exact Finset.mem_filter.mpr ⟨haI, (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm1, hm2⟩⟩
    exact (Finset.card_le_card hsub).trans (card_Icc_mod_le N (m₁ * m₂) (a₀ % (m₁ * m₂)) (Nat.mul_pos hm₁ hm₂))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

private lemma c7_lower (N : ℕ) : (N - 7) / 25 ≤ ((Finset.Icc 1 N).filter (fun a => a % 25 = 7)).card := by
  let k := (N - 7) / 25
  have hinj : Set.InjOn (fun j => 25 * j + 7) ((Finset.range k) : Set ℕ) := by
    intro x _ y _ h; dsimp only at h; omega
  have hmaps : Set.MapsTo (fun j => 25 * j + 7) ((Finset.range k) : Set ℕ)
      (((Finset.Icc 1 N).filter (fun a => a % 25 = 7)) : Set ℕ) := by
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    have hle : 25 * j + 7 ≤ N := by
      have : 25 * k ≤ N - 7 := Nat.mul_div_le (N - 7) 25
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega⟩
  simpa using Finset.card_le_card_of_injOn (fun j => 25 * j + 7) hmaps hinj

private lemma card_mod_union_le {N M B : ℕ} (hM : 0 < M) (P : ℕ → Prop) [DecidablePred P]
    (hmod : ∀ a, P (a % M) ↔ P a)
    (hgood : ((Finset.range M).filter P).card ≤ B) :
    ((Finset.Icc 1 N).filter P).card ≤ B * (N / M + 1) := by
  let goodR := (Finset.range M).filter P
  have hsub : (Finset.Icc 1 N).filter P ⊆
      goodR.biUnion (fun x => (Finset.Icc 1 N).filter (fun a => a % M = x)) := by
    intro a ha
    have ⟨haI, haP⟩ := Finset.mem_filter.mp ha
    have haM : a % M ∈ goodR :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a hM), (hmod a).mpr haP⟩
    exact Finset.mem_biUnion.mpr ⟨a % M, haM, Finset.mem_filter.mpr ⟨haI, rfl⟩⟩
  calc ((Finset.Icc 1 N).filter P).card
      ≤ (goodR.biUnion (fun x => (Finset.Icc 1 N).filter (fun a => a % M = x))).card := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ goodR, ((Finset.Icc 1 N).filter (fun a => a % M = x)).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ goodR, (N / M + 1) := Finset.sum_le_sum fun x _ => card_Icc_mod_le N M x hM
    _ = goodR.card * (N / M + 1) := by simp
    _ ≤ B * (N / M + 1) := Nat.mul_le_mul_right _ hgood

private lemma crt_237_union_le (N r c₂ c₃ c₇ : ℕ) (hr : r < 25) (h2 : c₂ < 4) (h3 : c₃ < 9) (h7 : c₇ < 49) :
    ((Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ (a % 4 = c₂ ∨ a % 9 = c₃ ∨ a % 49 = c₇))).card ≤
      612 * (N / 44100 + 1) := by
  apply card_mod_union_le (by norm_num : 0 < 44100) (fun a => a % 25 = r ∧ (a % 4 = c₂ ∨ a % 9 = c₃ ∨ a % 49 = c₇))
  · intro a
    rw [Nat.mod_mod_of_dvd a (by norm_num : 25 ∣ 44100),
        Nat.mod_mod_of_dvd a (by norm_num : 4 ∣ 44100),
        Nat.mod_mod_of_dvd a (by norm_num : 9 ∣ 44100),
        Nat.mod_mod_of_dvd a (by norm_num : 49 ∣ 44100)]
  · let goodR := (Finset.range 44100).filter (fun x => x % 25 = r ∧ (x % 4 = c₂ ∨ x % 9 = c₃ ∨ x % 49 = c₇))
    change goodR.card ≤ 612
    let allR := (Finset.range 44100).filter (fun x => x % 25 = r)
    let avoidR := (Finset.range 44100).filter (fun x => x % 25 = r ∧ x % 4 ≠ c₂ ∧ x % 9 ≠ c₃ ∧ x % 49 ≠ c₇)
    have hpart : goodR.card + avoidR.card = allR.card := by
      have h1 : goodR = allR.filter (fun x => x % 4 = c₂ ∨ x % 9 = c₃ ∨ x % 49 = c₇) := by
        ext x; simp [goodR, allR, and_assoc]
      have h2' : avoidR = allR.filter (fun x => ¬ (x % 4 = c₂ ∨ x % 9 = c₃ ∨ x % 49 = c₇)) := by
        ext x; simp [avoidR, allR, not_or, and_assoc]
      rw [h1, h2']
      exact Finset.card_filter_add_card_filter_not _
    have hall : allR.card = 1764 := by
      have hbij : allR = (Finset.range 1764).image (fun j => 25 * j + r) := by
        ext x
        simp only [allR, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨hx, hxr⟩; exact ⟨x / 25, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; exact ⟨by omega, by omega⟩
      rw [hbij, Finset.card_image_of_injective _ (fun x y h => by omega), Finset.card_range]
    let T := ((Finset.range 4).erase c₂) ×ˢ (((Finset.range 9).erase c₃) ×ˢ ((Finset.range 49).erase c₇))
    have hTcard : T.card = 1152 := by
      simp [T, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_range.mpr h2),
            Finset.card_erase_of_mem (Finset.mem_range.mpr h3),
            Finset.card_erase_of_mem (Finset.mem_range.mpr h7)]
    let crtMap (t : ℕ × ℕ × ℕ) : ℕ :=
      let a1 := (Nat.chineseRemainder (by decide : Nat.Coprime 25 4) r t.1).val
      let a2 := (Nat.chineseRemainder (by decide : Nat.Coprime 9 49) t.2.1 t.2.2).val
      (Nat.chineseRemainder (by decide : Nat.Coprime 100 441) a1 a2).val % 44100
    have hcrt_mod (t : ℕ × ℕ × ℕ) (ht : t ∈ T) :
        crtMap t % 25 = r ∧ crtMap t % 4 = t.1 ∧ crtMap t % 9 = t.2.1 ∧ crtMap t % 49 = t.2.2 := by
      have ht1 : t.1 < 4 := Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_product.mp ht).1)
      have ht2 : t.2.1 < 9 := Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_product.mp (Finset.mem_product.mp ht).2).1)
      have ht3 : t.2.2 < 49 := Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_product.mp (Finset.mem_product.mp ht).2).2)
      let x1 := Nat.chineseRemainder (by decide : Nat.Coprime 25 4) r t.1
      let x2 := Nat.chineseRemainder (by decide : Nat.Coprime 9 49) t.2.1 t.2.2
      let x3 := Nat.chineseRemainder (by decide : Nat.Coprime 100 441) x1.val x2.val
      have hx3_100 : x3.val ≡ x1.val [MOD 100] := x3.property.1
      have hx3_441 : x3.val ≡ x2.val [MOD 441] := x3.property.2
      have hmodM : crtMap t ≡ x3.val [MOD 44100] := Nat.mod_modEq x3.val 44100
      have hm25 : crtMap t ≡ r [MOD 25] :=
        ((hmodM.of_dvd (by norm_num : 25 ∣ 44100)).trans (hx3_100.of_dvd (by norm_num : 25 ∣ 100))).trans x1.property.1
      have hm4 : crtMap t ≡ t.1 [MOD 4] :=
        ((hmodM.of_dvd (by norm_num : 4 ∣ 44100)).trans (hx3_100.of_dvd (by norm_num : 4 ∣ 100))).trans x1.property.2
      have hm9 : crtMap t ≡ t.2.1 [MOD 9] :=
        ((hmodM.of_dvd (by norm_num : 9 ∣ 44100)).trans (hx3_441.of_dvd (by norm_num : 9 ∣ 441))).trans x2.property.1
      have hm49 : crtMap t ≡ t.2.2 [MOD 49] :=
        ((hmodM.of_dvd (by norm_num : 49 ∣ 44100)).trans (hx3_441.of_dvd (by norm_num : 49 ∣ 441))).trans x2.property.2
      rw [Nat.ModEq] at hm25 hm4 hm9 hm49
      exact ⟨hm25.trans (Nat.mod_eq_of_lt hr), hm4.trans (Nat.mod_eq_of_lt ht1),
             hm9.trans (Nat.mod_eq_of_lt ht2), hm49.trans (Nat.mod_eq_of_lt ht3)⟩
    have hmaps : Set.MapsTo crtMap (T : Set (ℕ × ℕ × ℕ)) (avoidR : Set ℕ) := by
      intro t ht
      have ⟨hm25, hm4, hm9, hm49⟩ := hcrt_mod t ht
      have hne1 : t.1 ≠ c₂ := (Finset.mem_erase.mp (Finset.mem_product.mp ht).1).1
      have hne2 : t.2.1 ≠ c₃ := (Finset.mem_erase.mp (Finset.mem_product.mp (Finset.mem_product.mp ht).2).1).1
      have hne3 : t.2.2 ≠ c₇ := (Finset.mem_erase.mp (Finset.mem_product.mp (Finset.mem_product.mp ht).2).2).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)),
        hm25, hm4 ▸ hne1, hm9 ▸ hne2, hm49 ▸ hne3⟩
    have hinj : Set.InjOn crtMap (T : Set (ℕ × ℕ × ℕ)) := by
      intro s hs t ht heq
      have hs' := hcrt_mod s hs
      have ht' := hcrt_mod t ht
      rw [heq] at hs'
      ext <;> omega
    have havoid : 1152 ≤ avoidR.card := hTcard ▸ Finset.card_le_card_of_injOn crtMap hmaps hinj
    omega

private lemma crt_23_union_le (N r c₂ c₃ : ℕ) (hr : r < 25) (h2 : c₂ < 4) (h3 : c₃ < 9) :
    ((Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ (a % 4 = c₂ ∨ a % 9 = c₃))).card ≤
      12 * (N / 900 + 1) := by
  apply card_mod_union_le (by norm_num : 0 < 900) (fun a => a % 25 = r ∧ (a % 4 = c₂ ∨ a % 9 = c₃))
  · intro a
    rw [Nat.mod_mod_of_dvd a (by norm_num : 25 ∣ 900),
        Nat.mod_mod_of_dvd a (by norm_num : 4 ∣ 900),
        Nat.mod_mod_of_dvd a (by norm_num : 9 ∣ 900)]
  · let goodR := (Finset.range 900).filter (fun x => x % 25 = r ∧ (x % 4 = c₂ ∨ x % 9 = c₃))
    change goodR.card ≤ 12
    let allR := (Finset.range 900).filter (fun x => x % 25 = r)
    let avoidR := (Finset.range 900).filter (fun x => x % 25 = r ∧ x % 4 ≠ c₂ ∧ x % 9 ≠ c₃)
    have hpart : goodR.card + avoidR.card = allR.card := by
      have h1 : goodR = allR.filter (fun x => x % 4 = c₂ ∨ x % 9 = c₃) := by ext x; simp [goodR, allR, and_assoc]
      have h2' : avoidR = allR.filter (fun x => ¬ (x % 4 = c₂ ∨ x % 9 = c₃)) := by ext x; simp [avoidR, allR, not_or, and_assoc]
      rw [h1, h2']; exact Finset.card_filter_add_card_filter_not _
    have hall : allR.card = 36 := by
      have hbij : allR = (Finset.range 36).image (fun j => 25 * j + r) := by
        ext x
        simp only [allR, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨hx, hxr⟩; exact ⟨x / 25, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; exact ⟨by omega, by omega⟩
      rw [hbij, Finset.card_image_of_injective _ (fun x y h => by omega), Finset.card_range]
    let T := ((Finset.range 4).erase c₂) ×ˢ ((Finset.range 9).erase c₃)
    have hTcard : T.card = 24 := by
      simp [T, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_range.mpr h2),
            Finset.card_erase_of_mem (Finset.mem_range.mpr h3)]
    let crtMap (t : ℕ × ℕ) : ℕ :=
      let a1 := (Nat.chineseRemainder (by decide : Nat.Coprime 25 4) r t.1).val
      (Nat.chineseRemainder (by decide : Nat.Coprime 100 9) a1 t.2).val % 900
    have hcrt_mod (t : ℕ × ℕ) (ht : t ∈ T) :
        crtMap t % 25 = r ∧ crtMap t % 4 = t.1 ∧ crtMap t % 9 = t.2 := by
      have ht1 : t.1 < 4 := Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_product.mp ht).1)
      have ht2 : t.2 < 9 := Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_product.mp ht).2)
      let x1 := Nat.chineseRemainder (by decide : Nat.Coprime 25 4) r t.1
      let x2 := Nat.chineseRemainder (by decide : Nat.Coprime 100 9) x1.val t.2
      have hmodM : crtMap t ≡ x2.val [MOD 900] := Nat.mod_modEq x2.val 900
      have hm25 : crtMap t ≡ r [MOD 25] :=
        ((hmodM.of_dvd (by norm_num : 25 ∣ 900)).trans (x2.property.1.of_dvd (by norm_num : 25 ∣ 100))).trans x1.property.1
      have hm4 : crtMap t ≡ t.1 [MOD 4] :=
        ((hmodM.of_dvd (by norm_num : 4 ∣ 900)).trans (x2.property.1.of_dvd (by norm_num : 4 ∣ 100))).trans x1.property.2
      have hm9 : crtMap t ≡ t.2 [MOD 9] := (hmodM.of_dvd (by norm_num : 9 ∣ 900)).trans x2.property.2
      rw [Nat.ModEq] at hm25 hm4 hm9
      exact ⟨hm25.trans (Nat.mod_eq_of_lt hr), hm4.trans (Nat.mod_eq_of_lt ht1), hm9.trans (Nat.mod_eq_of_lt ht2)⟩
    have hmaps : Set.MapsTo crtMap (T : Set (ℕ × ℕ)) (avoidR : Set ℕ) := by
      intro t ht
      have ⟨hm25, hm4, hm9⟩ := hcrt_mod t ht
      have hne1 : t.1 ≠ c₂ := (Finset.mem_erase.mp (Finset.mem_product.mp ht).1).1
      have hne2 : t.2 ≠ c₃ := (Finset.mem_erase.mp (Finset.mem_product.mp ht).2).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)),
        hm25, hm4 ▸ hne1, hm9 ▸ hne2⟩
    have hinj : Set.InjOn crtMap (T : Set (ℕ × ℕ)) := by
      intro s hs t ht heq
      have hs' := hcrt_mod s hs
      have ht' := hcrt_mod t ht
      rw [heq] at hs'
      ext <;> omega
    have havoid : 24 ≤ avoidR.card := hTcard ▸ Finset.card_le_card_of_injOn crtMap hmaps hinj
    omega

private lemma sum_inv_sq_odd_ge_401 (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 401 ≤ p) :
    ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 796 := by
  let f (m : ℕ) : ℝ := 1 / (4 * ((m : ℝ) - 1)) - 1 / (4 * (m : ℝ))
  have hf_nn : ∀ m : ℕ, 200 ≤ m → 0 ≤ f m := by
    intro m hm
    have hmR : (200 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp [f]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
  have hM : ∃ M, 200 ≤ M ∧ ∀ p ∈ P, p / 2 < M := by
    refine ⟨max 200 (P.sup id / 2 + 1), le_max_left _ _, fun p hp => ?_⟩
    have : p ≤ P.sup id := Finset.le_sup (f := id) hp
    have : p / 2 ≤ P.sup id / 2 := Nat.div_le_div_right this
    omega
  obtain ⟨M, hM200, hMP⟩ := hM
  have hinj : Set.InjOn (fun p => p / 2) (P : Set ℕ) := by
    intro p hp q hq heq
    dsimp only at heq
    have ⟨hpp, hp401⟩ := hP p hp
    have ⟨hqp, hq401⟩ := hP q hq
    have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hpp.odd_of_ne_two (by omega))
    have hq_odd : q % 2 = 1 := Nat.odd_iff.mp (hqp.odd_of_ne_two (by omega))
    omega
  have hmaps : Set.MapsTo (fun p => p / 2) (P : Set ℕ) ((Finset.Ico 200 M) : Set ℕ) := by
    intro p hp
    have ⟨_, hp401⟩ := hP p hp
    exact Finset.mem_Ico.mpr ⟨by dsimp only; omega, hMP p hp⟩
  have hterm : ∀ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ f (p / 2) := by
    intro p hp
    have ⟨hpp, hp401⟩ := hP p hp
    have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hpp.odd_of_ne_two (by omega))
    have hp_eq : (p : ℝ) = 2 * ((p / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (show p = 2 * (p / 2) + 1 by omega)
    have hm : (200 : ℝ) ≤ (p / 2 : ℕ) := by exact_mod_cast (show 200 ≤ p / 2 by omega)
    dsimp [f]
    rw [hp_eq]
    have h1 : (0 : ℝ) < (2 * ((p / 2 : ℕ) : ℝ) + 1) ^ 2 := by positivity
    have h2 : (0 : ℝ) < 4 * (((p / 2 : ℕ) : ℝ) - 1) := by linarith
    have h3 : (0 : ℝ) < 4 * ((p / 2 : ℕ) : ℝ) := by linarith
    rw [div_sub_div _ _ h2.ne' h3.ne', div_le_div_iff₀ h1 (mul_pos h2 h3)]
    nlinarith
  have htele : ∑ m ∈ Finset.Ico 200 M, f m = 1 / 796 - 1 / (4 * ((M : ℝ) - 1)) := by
    clear hMP hmaps
    induction M, hM200 using Nat.le_induction with
    | base => simp only [Finset.Ico_self, Finset.sum_empty]; norm_num
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk, ih]
      dsimp [f]; push_cast; ring
  calc ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2
      ≤ ∑ p ∈ P, f (p / 2) := Finset.sum_le_sum hterm
    _ = ∑ m ∈ P.image (fun p => p / 2), f m := (Finset.sum_image (fun x hx y hy h => hinj hx hy h)).symm
    _ ≤ ∑ m ∈ Finset.Ico 200 M, f m := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro m hm; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm; exact hmaps hp
        · intro m hm _; exact hf_nn m (Finset.mem_Ico.mp hm).1
    _ = 1 / 796 - 1 / (4 * ((M : ℝ) - 1)) := htele
    _ ≤ 1 / 796 := by
        have hM' : (200 : ℝ) ≤ M := by exact_mod_cast hM200
        have hpos : (0 : ℝ) < 4 * ((M : ℝ) - 1) := by linarith
        have : (0 : ℝ) ≤ 1 / (4 * ((M : ℝ) - 1)) := div_nonneg (by norm_num) hpos.le
        linarith

private def primes400 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
   167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
   257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349,
   353, 359, 367, 373, 379, 383, 389, 397]

private lemma prime_le_400_mem {p : ℕ} (hp : p.Prime) (hle : p ≤ 400) : p ∈ primes400 := by
  have hchk : ∀ n : Fin 401, n.val.Prime → n.val ∈ primes400 := by decide +kernel
  exact hchk ⟨p, by omega⟩ hp

/-- Integer-scaled upper bound on `∑_{p ∈ P} 1/p^2` for `P ⊆ L` (zero `ℚ` arithmetic in `decide`). -/
private lemma sum_inv_sq_list_nat_le {L : List ℕ} {B : ℕ} (hnd : L.Nodup) (hpos : ∀ p ∈ L, 0 < p)
    (hsum : (L.map (fun p => 1000000000 / (p * p) + 1)).sum ≤ B)
    {P : Finset ℕ} (hsub : ∀ p ∈ P, p ∈ L) :
    ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ (B : ℝ) / 1000000000 := by
  have hsubF : P ⊆ L.toFinset := fun p hp => List.mem_toFinset.mpr (hsub p hp)
  have hterm : ∀ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ ((1000000000 / (p * p) + 1 : ℕ) : ℝ) / 1000000000 := by
    intro p hp
    have hp0 : 0 < p := hpos p (hsub p hp)
    have hpp : 0 < p * p := Nat.mul_pos hp0 hp0
    have hnat : 1000000000 ≤ (1000000000 / (p * p) + 1) * (p * p) := by
      have := Nat.lt_div_mul_add hpp (a := 1000000000)
      nlinarith
    have hreal : (1000000000 : ℝ) ≤ ((1000000000 / (p * p) + 1 : ℕ) : ℝ) * (p : ℝ) ^ 2 := by
      have h1 : ((1000000000 : ℕ) : ℝ) ≤ (((1000000000 / (p * p) + 1) * (p * p) : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_mul, show (p : ℝ) * (p : ℝ) = (p : ℝ) ^ 2 by ring] at h1
      simpa using h1
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hfin_sum : ∑ p ∈ L.toFinset, (1000000000 / (p * p) + 1) ≤ B := by
    rw [List.sum_toFinset _ hnd]
    exact hsum
  have hP_sum : ∑ p ∈ P, (1000000000 / (p * p) + 1) ≤ B :=
    (Finset.sum_le_sum_of_subset hsubF).trans hfin_sum
  calc ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2
      ≤ ∑ p ∈ P, ((1000000000 / (p * p) + 1 : ℕ) : ℝ) / 1000000000 := Finset.sum_le_sum hterm
    _ = ((∑ p ∈ P, (1000000000 / (p * p) + 1) : ℕ) : ℝ) / 1000000000 := by
        rw [Nat.cast_sum, Finset.sum_div]
    _ ≤ (B : ℝ) / 1000000000 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact_mod_cast hP_sum

private lemma sum_inv_sq_ge11_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 11 ≤ p) :
    ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 317 / 10000 := by
  let P1 := P.filter (fun p => p ≤ 400)
  let P2 := P.filter (fun p => ¬ p ≤ 400)
  have hsplit : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 =
      (∑ p ∈ P1, (1 : ℝ) / (p : ℝ) ^ 2) + (∑ p ∈ P2, (1 : ℝ) / (p : ℝ) ^ 2) :=
    (Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ 400) _).symm
  have h1 : ∑ p ∈ P1, (1 : ℝ) / (p : ℝ) ^ 2 ≤ (30369976 : ℝ) / 1000000000 := by
    apply sum_inv_sq_list_nat_le (L := primes400.filter (fun p => 11 ≤ p))
    · decide +kernel
    · intro p hp; have := (List.mem_filter.mp hp).2; simp at this; omega
    · decide +kernel
    · intro p hp
      have ⟨hm, hle⟩ := Finset.mem_filter.mp hp
      exact List.mem_filter.mpr ⟨prime_le_400_mem (hP p hm).1 hle, decide_eq_true (hP p hm).2⟩
  have h2 : ∑ p ∈ P2, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 796 :=
    sum_inv_sq_odd_ge_401 P2 fun p hp => ⟨(hP p (Finset.mem_filter.mp hp).1).1, by have := (Finset.mem_filter.mp hp).2; omega⟩
  rw [hsplit]; linarith

private lemma sum_inv_sq_no25_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 5) :
    ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1632 / 10000 := by
  let P1 := P.filter (fun p => p ≤ 400)
  let P2 := P.filter (fun p => ¬ p ≤ 400)
  have hsplit : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 =
      (∑ p ∈ P1, (1 : ℝ) / (p : ℝ) ^ 2) + (∑ p ∈ P2, (1 : ℝ) / (p : ℝ) ^ 2) :=
    (Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ 400) _).symm
  have h1 : ∑ p ∈ P1, (1 : ℝ) / (p : ℝ) ^ 2 ≤ (161889252 : ℝ) / 1000000000 := by
    apply sum_inv_sq_list_nat_le (L := primes400.filter (fun p => p != 2 && p != 5))
    · decide +kernel
    · intro p hp
      have hchk : (primes400.filter (fun x => x != 2 && x != 5)).all (fun x => 0 < x) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp hchk p hp)
    · decide +kernel
    · intro p hp
      have ⟨hm, hle⟩ := Finset.mem_filter.mp hp
      have ⟨hpr, h2, h5⟩ := hP p hm
      refine List.mem_filter.mpr ⟨prime_le_400_mem hpr hle, ?_⟩; simp [h2, h5]
  have h2 : ∑ p ∈ P2, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 796 :=
    sum_inv_sq_odd_ge_401 P2 fun p hp => ⟨(hP p (Finset.mem_filter.mp hp).1).1, by have := (Finset.mem_filter.mp hp).2; omega⟩
  rw [hsplit]; linarith

private lemma sum_inv_sq_no35_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 3 ∧ p ≠ 5) :
    ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 3021 / 10000 := by
  let P1 := P.filter (fun p => p ≤ 400)
  let P2 := P.filter (fun p => ¬ p ≤ 400)
  have hsplit : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 =
      (∑ p ∈ P1, (1 : ℝ) / (p : ℝ) ^ 2) + (∑ p ∈ P2, (1 : ℝ) / (p : ℝ) ^ 2) :=
    (Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ 400) _).symm
  have h1 : ∑ p ∈ P1, (1 : ℝ) / (p : ℝ) ^ 2 ≤ (300778141 : ℝ) / 1000000000 := by
    apply sum_inv_sq_list_nat_le (L := primes400.filter (fun p => p != 3 && p != 5))
    · decide +kernel
    · intro p hp
      have hchk : (primes400.filter (fun x => x != 3 && x != 5)).all (fun x => 0 < x) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp hchk p hp)
    · decide +kernel
    · intro p hp
      have ⟨hm, hle⟩ := Finset.mem_filter.mp hp
      have ⟨hpr, h3, h5⟩ := hP p hm
      refine List.mem_filter.mpr ⟨prime_le_400_mem hpr hle, ?_⟩; simp [h3, h5]
  have h2 : ∑ p ∈ P2, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 796 :=
    sum_inv_sq_odd_ge_401 P2 fun p hp => ⟨(hP p (Finset.mem_filter.mp hp).1).1, by have := (Finset.mem_filter.mp hp).2; omega⟩
  rw [hsplit]; linarith

private lemma sum_inv_sq_1mod4_tail_ge401 (P2 : Finset ℕ) (hP2 : ∀ p ∈ P2, p % 4 = 1 ∧ 401 ≤ p) :
    ∑ p ∈ P2, (2 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 792 := by
  let f (m : ℕ) : ℝ := 1 / (8 * ((m : ℝ) - 1)) - 1 / (8 * (m : ℝ))
  have hf_nn : ∀ m : ℕ, 100 ≤ m → 0 ≤ f m := by
    intro m hm
    have hmR : (100 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp [f]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
  have hM : ∃ M, 100 ≤ M ∧ ∀ p ∈ P2, p / 4 < M := by
    refine ⟨max 100 (P2.sup id / 4 + 1), le_max_left _ _, fun p hp => ?_⟩
    have : p ≤ P2.sup id := Finset.le_sup (f := id) hp
    have : p / 4 ≤ P2.sup id / 4 := Nat.div_le_div_right this
    omega
  obtain ⟨M, hM100, hMP⟩ := hM
  have hinj : Set.InjOn (fun p => p / 4) (P2 : Set ℕ) := by
    intro p hp q hq heq
    dsimp only at heq
    have h4p := (hP2 p hp).1
    have h4q := (hP2 q hq).1
    omega
  have hmaps : Set.MapsTo (fun p => p / 4) (P2 : Set ℕ) ((Finset.Ico 100 M) : Set ℕ) := by
    intro p hp
    have hgt := (hP2 p hp).2
    exact Finset.mem_Ico.mpr ⟨by dsimp only; omega, hMP p hp⟩
  have hterm : ∀ p ∈ P2, (2 : ℝ) / (p : ℝ) ^ 2 ≤ f (p / 4) := by
    intro p hp
    have ⟨h4p, hgt⟩ := hP2 p hp
    have hp_eq : (p : ℝ) = 4 * ((p / 4 : ℕ) : ℝ) + 1 := by exact_mod_cast (show p = 4 * (p / 4) + 1 by omega)
    have hm : (100 : ℝ) ≤ (p / 4 : ℕ) := by exact_mod_cast (show 100 ≤ p / 4 by omega)
    dsimp [f]
    rw [hp_eq]
    have h1 : (0 : ℝ) < (4 * ((p / 4 : ℕ) : ℝ) + 1) ^ 2 := by positivity
    have h2' : (0 : ℝ) < 8 * (((p / 4 : ℕ) : ℝ) - 1) := by linarith
    have h3' : (0 : ℝ) < 8 * ((p / 4 : ℕ) : ℝ) := by linarith
    rw [div_sub_div _ _ h2'.ne' h3'.ne', div_le_div_iff₀ h1 (mul_pos h2' h3')]
    nlinarith
  have htele : ∑ m ∈ Finset.Ico 100 M, f m = 1 / 792 - 1 / (8 * ((M : ℝ) - 1)) := by
    clear hMP hmaps
    induction M, hM100 using Nat.le_induction with
    | base => simp only [Finset.Ico_self, Finset.sum_empty]; norm_num
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk, ih]
      dsimp [f]; push_cast; ring
  calc ∑ p ∈ P2, (2 : ℝ) / (p : ℝ) ^ 2
      ≤ ∑ p ∈ P2, f (p / 4) := Finset.sum_le_sum hterm
    _ = ∑ m ∈ P2.image (fun p => p / 4), f m := (Finset.sum_image (fun x hx y hy h => hinj hx hy h)).symm
    _ ≤ ∑ m ∈ Finset.Ico 100 M, f m := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro m hm; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm; exact hmaps hp
        · intro m hm _; exact hf_nn m (Finset.mem_Ico.mp hm).1
    _ = 1 / 792 - 1 / (8 * ((M : ℝ) - 1)) := htele
    _ ≤ 1 / 792 := by
        have hM' : (100 : ℝ) ≤ M := by exact_mod_cast hM100
        have hpos : (0 : ℝ) < 8 * ((M : ℝ) - 1) := by linarith
        have : (0 : ℝ) ≤ 1 / (8 * ((M : ℝ) - 1)) := div_nonneg (by norm_num) hpos.le
        linarith

private lemma sum_inv_sq_1mod4_ge13_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p % 4 = 1 ∧ 13 ≤ p) :
    ∑ p ∈ P, (2 : ℝ) / (p : ℝ) ^ 2 ≤ 286 / 10000 := by
  let P1 := P.filter (fun p => p ≤ 400)
  let P2 := P.filter (fun p => ¬ p ≤ 400)
  have hsplit : ∑ p ∈ P, (2 : ℝ) / (p : ℝ) ^ 2 =
      (∑ p ∈ P1, (2 : ℝ) / (p : ℝ) ^ 2) + (∑ p ∈ P2, (2 : ℝ) / (p : ℝ) ^ 2) :=
    (Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ 400) _).symm
  have h1 : ∑ p ∈ P1, (1 : ℝ) / (p : ℝ) ^ 2 ≤ (13639021 : ℝ) / 1000000000 := by
    apply sum_inv_sq_list_nat_le (L := primes400.filter (fun p => p % 4 == 1 && 13 ≤ p))
    · decide +kernel
    · intro p hp
      have hchk : (primes400.filter (fun x => x % 4 == 1 && 13 ≤ x)).all (fun x => 0 < x) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp hchk p hp)
    · decide +kernel
    · intro p hp
      have ⟨hm, hle⟩ := Finset.mem_filter.mp hp
      have ⟨hpr, h4, h13⟩ := hP p hm
      refine List.mem_filter.mpr ⟨prime_le_400_mem hpr hle, ?_⟩; simp [h4, h13]
  have h1' : ∑ p ∈ P1, (2 : ℝ) / (p : ℝ) ^ 2 ≤ 2 * ((13639021 : ℝ) / 1000000000) := by
    have heq : ∑ p ∈ P1, (2 : ℝ) / (p : ℝ) ^ 2 = 2 * ∑ p ∈ P1, (1 : ℝ) / (p : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    rw [heq]; linarith
  have h2 : ∑ p ∈ P2, (2 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 792 :=
    sum_inv_sq_1mod4_tail_ge401 P2 fun p hp =>
      ⟨(hP p (Finset.mem_filter.mp hp).1).2.1, by have := (Finset.mem_filter.mp hp).2; omega⟩
  rw [hsplit]; linarith

private lemma sum_inv_sq_1mod4_ge29_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p % 4 = 1 ∧ 29 ≤ p) :
    ∑ p ∈ P, (2 : ℝ) / (p : ℝ) ^ 2 ≤ 98 / 10000 := by
  let P1 := P.filter (fun p => p ≤ 400)
  let P2 := P.filter (fun p => ¬ p ≤ 400)
  have hsplit : ∑ p ∈ P, (2 : ℝ) / (p : ℝ) ^ 2 =
      (∑ p ∈ P1, (2 : ℝ) / (p : ℝ) ^ 2) + (∑ p ∈ P2, (2 : ℝ) / (p : ℝ) ^ 2) :=
    (Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ 400) _).symm
  have h1 : ∑ p ∈ P1, (1 : ℝ) / (p : ℝ) ^ 2 ≤ (4261653 : ℝ) / 1000000000 := by
    apply sum_inv_sq_list_nat_le (L := primes400.filter (fun p => p % 4 == 1 && 29 ≤ p))
    · decide +kernel
    · intro p hp
      have hchk : (primes400.filter (fun x => x % 4 == 1 && 29 ≤ x)).all (fun x => 0 < x) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp hchk p hp)
    · decide +kernel
    · intro p hp
      have ⟨hm, hle⟩ := Finset.mem_filter.mp hp
      have ⟨hpr, h4, h29⟩ := hP p hm
      refine List.mem_filter.mpr ⟨prime_le_400_mem hpr hle, ?_⟩; simp [h4, h29]
  have h1' : ∑ p ∈ P1, (2 : ℝ) / (p : ℝ) ^ 2 ≤ 2 * ((4261653 : ℝ) / 1000000000) := by
    have heq : ∑ p ∈ P1, (2 : ℝ) / (p : ℝ) ^ 2 = 2 * ∑ p ∈ P1, (1 : ℝ) / (p : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    rw [heq]; linarith
  have h2 : ∑ p ∈ P2, (2 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 792 :=
    sum_inv_sq_1mod4_tail_ge401 P2 fun p hp =>
      ⟨(hP p (Finset.mem_filter.mp hp).1).2.1, by have := (Finset.mem_filter.mp hp).2; omega⟩
  rw [hsplit]; linarith

/- ### Section 3: Unitary Divisor Keys, Root Classes, and Certified QR-Tree Bounds -/

private theorem coprime_factor_ext {a c a' c' : ℕ}
    (pos : 0 < a * c) (eq : a * c = a' * c') (ha : a.Coprime c) (ha' : a'.Coprime c')
    (hs : a.primeFactors = a'.primeFactors) : a = a' := by
  have pos' : 0 < a' * c' := eq ▸ pos
  have ac := Nat.pos_of_mul_pos_right pos
  have av := Nat.pos_of_mul_pos_left pos
  have ac' := Nat.pos_of_mul_pos_right pos'
  have av' := Nat.pos_of_mul_pos_left pos'
  have h : a.Coprime c' := (Nat.disjoint_primeFactors (by positivity) (by positivity)).mp
    (hs ▸ ha'.disjoint_primeFactors)
  have h' : a'.Coprime c := (Nat.disjoint_primeFactors (by positivity) (by positivity)).mp
    (hs ▸ ha.disjoint_primeFactors)
  apply Nat.dvd_antisymm
  · exact h.dvd_of_dvd_mul_right (eq ▸ dvd_mul_right a c)
  · exact h'.dvd_of_dvd_mul_right (eq ▸ dvd_mul_right a' c')

private theorem count_unitary_keys (b : ℕ) (bpos : 0 < b) :
    (b.divisors.filter (fun g => (Nat.gcd g (b / g)) ∣ 2)).card ≤ 2 * 2 ^ b.primeFactors.card := by
  classical
  let k (g : ℕ) := Nat.gcd g (b / g)
  let a (g : ℕ) := g / k g
  let c (g : ℕ) := (b / g) / k g
  let D := b.divisors.filter (fun g => k g ∣ 2)
  let K := (Finset.Icc 1 2) ×ˢ b.primeFactors.powerset
  let code (g : ℕ) := (k g, (a g).primeFactors)
  have gd {g : ℕ} (hg : g ∈ D) : g ∣ b := (Nat.mem_divisors.mp (Finset.mem_filter.mp hg).1).1
  have kg {g : ℕ} (hg : g ∈ D) : 0 < k g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos (gd hg) bpos)
  have ag (g : ℕ) : a g * k g = g := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have cg (g : ℕ) : c g * k g = b / g := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have B {g : ℕ} (hg : g ∈ D) : (a g * c g) * (k g * k g) = b := calc
    _ = (a g * k g) * (c g * k g) := by ring
    _ = b := by rw [ag, cg, Nat.mul_div_cancel' (gd hg)]
  have count : D.card ≤ K.card := by
    apply Finset.card_le_card_of_injOn code
    · intro g hg
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨kg hg, ?_⟩, Finset.mem_powerset.mpr ?_⟩
      · exact Nat.le_of_dvd (by decide) (Finset.mem_filter.mp hg).2
      · exact Nat.primeFactors_mono ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)).trans (gd hg)) bpos.ne'
    · intro x hx y hy he
      have hk : k x = k y := congrArg Prod.fst he
      have hs : (a x).primeFactors = (a y).primeFactors := congrArg Prod.snd he
      have e : a x * c x = a y * c y := by
        apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (kg hx) (kg hx))
        rw [B hx, hk, B hy]
      have pp : 0 < a x * c x := Nat.pos_of_mul_pos_right (show 0 < (a x * c x) * (k x * k x) by rw [B hx]; exact bpos)
      have ax := coprime_factor_ext pp e (Nat.coprime_div_gcd_div_gcd (kg hx)) (Nat.coprime_div_gcd_div_gcd (kg hy)) hs
      rw [← ag x, ← ag y, ax, hk]
  simpa [K, Finset.card_product] using count

/-- Sharp unitary-key count when `¬ 4 ∣ b`: `gcd(g, b/g) ∣ 2` forces `gcd(g, b/g) = 1`, giving `≤ 2^ω(b)`. -/
private theorem count_unitary_keys_not_four_dvd {b : ℕ} (bpos : 0 < b) (h4 : ¬ 4 ∣ b) :
    (b.divisors.filter (fun g => (Nat.gcd g (b / g)) ∣ 2)).card ≤ 2 ^ b.primeFactors.card := by
  classical
  let D := b.divisors.filter (fun g => (Nat.gcd g (b / g)) ∣ 2)
  have hcop : ∀ g ∈ D, g.Coprime (b / g) := by
    intro g hg
    have hd : g ∣ b := (Nat.mem_divisors.mp (Finset.mem_filter.mp hg).1).1
    have hk2 : Nat.gcd g (b / g) ∣ 2 := (Finset.mem_filter.mp hg).2
    have hkpos : 0 < Nat.gcd g (b / g) := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos hd bpos)
    have hkle : Nat.gcd g (b / g) ≤ 2 := Nat.le_of_dvd (by decide) hk2
    have hne2 : Nat.gcd g (b / g) ≠ 2 := by
      intro h2
      have h2g : 2 ∣ g := h2 ▸ Nat.gcd_dvd_left g (b / g)
      have h2bg : 2 ∣ b / g := h2 ▸ Nat.gcd_dvd_right g (b / g)
      have h4b : 4 ∣ g * (b / g) := Nat.mul_dvd_mul h2g h2bg
      rw [Nat.mul_div_cancel' hd] at h4b
      exact h4 h4b
    exact show Nat.gcd g (b / g) = 1 by omega
  have count : D.card ≤ b.primeFactors.powerset.card := by
    apply Finset.card_le_card_of_injOn Nat.primeFactors
    · intro g hg
      exact Finset.mem_powerset.mpr (Nat.primeFactors_mono (Nat.mem_divisors.mp (Finset.mem_filter.mp hg).1).1 bpos.ne')
    · intro x hx y hy hs
      have hdx : x ∣ b := (Nat.mem_divisors.mp (Finset.mem_filter.mp hx).1).1
      have hdy : y ∣ b := (Nat.mem_divisors.mp (Finset.mem_filter.mp hy).1).1
      have heq : x * (b / x) = y * (b / y) := by rw [Nat.mul_div_cancel' hdx, Nat.mul_div_cancel' hdy]
      have hpos : 0 < x * (b / x) := by rw [Nat.mul_div_cancel' hdx]; exact bpos
      exact coprime_factor_ext hpos heq (hcop x hx) (hcop y hy) hs
  simpa using count

private theorem root_factor {B D R X T U : ℤ}
    (hr : D * R ^ 2 = B * T + 1) (hx : D * X ^ 2 = B * U + 1) : B ∣ (X - R) * (X + R) := by
  refine ⟨R ^ 2 * U - X ^ 2 * T, ?_⟩
  linear_combination R ^ 2 * hx - X ^ 2 * hr

private theorem gcd_times_sum {B R X : ℤ} (hx : B ∣ (X - R) * (X + R)) :
    B ∣ (Int.gcd B (X - R) : ℤ) * (X + R) := by
  obtain ⟨q, hq⟩ := hx
  refine ⟨Int.gcdA B (X - R) * (X + R) + Int.gcdB B (X - R) * q, ?_⟩
  rw [Int.gcd_eq_gcd_ab]
  linear_combination Int.gcdB B (X - R) * hq

private theorem roots_in_class {B D R X Y T U V : ℤ}
    (hr : D * R ^ 2 = B * T + 1) (hx : D * X ^ 2 = B * U + 1) (hy : D * Y ^ 2 = B * V + 1)
    (hg : Int.gcd B (X - R) = Int.gcd B (Y - R)) : B ∣ 2 * (Y - X) := by
  let g : ℤ := Int.gcd B (X - R)
  have h1 : B ∣ g * (X + R) := gcd_times_sum (root_factor hr hx)
  have h2 : B ∣ g * (Y + R) := by
    have hge : g = (Int.gcd B (Y - R) : ℤ) := by dsimp [g]; exact_mod_cast hg
    rw [hge]; exact gcd_times_sum (root_factor hr hy)
  have h3 : B ∣ g * (Y - X) := by
    have := dvd_sub h2 h1
    rwa [show g * (Y + R) - g * (X + R) = g * (Y - X) by ring] at this
  have h4 : B ∣ (Y - R) * (Y - X) := by
    obtain ⟨q, hq⟩ := h3
    have hge : g = (Int.gcd B (Y - R) : ℤ) := by dsimp [g]; exact_mod_cast hg
    have hdiv : g ∣ Y - R := by rw [hge]; exact Int.gcd_dvd_right ..
    obtain ⟨k, hk⟩ := hdiv
    refine ⟨k * q, ?_⟩
    linear_combination (Y - X) * hk + k * hq
  have h5 : B ∣ (X - R) * (Y - X) := by
    obtain ⟨q, hq⟩ := h3
    obtain ⟨k, hk⟩ := Int.gcd_dvd_right B (X - R)
    refine ⟨k * q, ?_⟩
    linear_combination (Y - X) * hk + k * hq
  have h6 : B ∣ (Y - X) ^ 2 := by
    have := dvd_sub h4 h5
    rwa [show (Y - R) * (Y - X) - (X - R) * (Y - X) = (Y - X) ^ 2 by ring] at this
  have h7 : B ∣ (Y - X) * (Y + X) := root_factor hx hy
  have h8 : B ∣ 2 * Y * (Y - X) := by
    have := dvd_add h6 h7
    rwa [show (Y - X) ^ 2 + (Y - X) * (Y + X) = 2 * Y * (Y - X) by ring] at this
  have h9 : B ∣ 2 * (D * Y ^ 2) * (Y - X) := by
    obtain ⟨q, hq⟩ := h8
    exact ⟨D * Y * q, by linear_combination D * Y * hq⟩
  rw [hy] at h9
  have h10 : B ∣ 2 * (B * V) * (Y - X) := ⟨2 * V * (Y - X), by ring⟩
  have h11 := dvd_sub h9 h10
  rwa [show 2 * (B * V + 1) * (Y - X) - 2 * (B * V) * (Y - X) = 2 * (Y - X) by ring] at h11

private theorem root_key_valid {b d r x t u : ℕ} (bp : 0 < b)
    (hr : (d : ℤ) * (r : ℤ) ^ 2 = (b : ℤ) * (t : ℤ) + 1)
    (hx : (d : ℤ) * (x : ℤ) ^ 2 = (b : ℤ) * (u : ℤ) + 1) :
    Nat.gcd (Int.gcd (b : ℤ) ((x : ℤ) - (r : ℤ))) (b / Int.gcd (b : ℤ) ((x : ℤ) - (r : ℤ))) ∣ 2 := by
  let g := Int.gcd (b : ℤ) ((x : ℤ) - (r : ℤ))
  have hg_dvd : g ∣ b := by
    have : (g : ℤ) ∣ (b : ℤ) := Int.gcd_dvd_left ..
    exact_mod_cast this
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd bp
  let h := b / g
  have hgh : g * h = b := Nat.mul_div_cancel' hg_dvd
  have h1 : (b : ℤ) ∣ (g : ℤ) * ((x : ℤ) + (r : ℤ)) := gcd_times_sum (root_factor hr hx)
  have h2 : (h : ℤ) ∣ (x : ℤ) + (r : ℤ) := by
    obtain ⟨q, hq⟩ := h1
    refine ⟨q, ?_⟩
    have hb : (b : ℤ) = (g : ℤ) * (h : ℤ) := by exact_mod_cast hgh.symm
    have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    apply mul_left_cancel₀ hg0
    linear_combination hq + q * hb
  have h3 : (g : ℤ) ∣ (x : ℤ) - (r : ℤ) := Int.gcd_dvd_right ..
  let k := Nat.gcd g h
  have hkg : (k : ℤ) ∣ (g : ℤ) := by exact_mod_cast Nat.gcd_dvd_left g h
  have hkh : (k : ℤ) ∣ (h : ℤ) := by exact_mod_cast Nat.gcd_dvd_right g h
  have hkx_sub : (k : ℤ) ∣ (x : ℤ) - (r : ℤ) := hkg.trans h3
  have hkx_add : (k : ℤ) ∣ (x : ℤ) + (r : ℤ) := hkh.trans h2
  have hk2x : (k : ℤ) ∣ 2 * (x : ℤ) := by
    have := dvd_add hkx_add hkx_sub
    rwa [show ((x : ℤ) + (r : ℤ)) + ((x : ℤ) - (r : ℤ)) = 2 * (x : ℤ) by ring] at this
  have hk2dx2 : (k : ℤ) ∣ 2 * ((d : ℤ) * (x : ℤ) ^ 2) := by
    obtain ⟨q, hq⟩ := hk2x
    exact ⟨(d : ℤ) * (x : ℤ) * q, by linear_combination (d : ℤ) * (x : ℤ) * hq⟩
  rw [hx] at hk2dx2
  have hkb : (k : ℤ) ∣ (b : ℤ) := hkg.trans (by exact_mod_cast hg_dvd)
  have hk2bu : (k : ℤ) ∣ 2 * ((b : ℤ) * (u : ℤ)) := by
    obtain ⟨q, hq⟩ := hkb
    exact ⟨2 * (u : ℤ) * q, by linear_combination 2 * (u : ℤ) * hq⟩
  have hk2 : (k : ℤ) ∣ 2 := by
    have := dvd_sub hk2dx2 hk2bu
    rwa [show 2 * ((b : ℤ) * (u : ℤ) + 1) - 2 * ((b : ℤ) * (u : ℤ)) = 2 by ring] at this
  change k ∣ 2
  exact_mod_cast hk2

/-- Quadratic residue filter for odd prime `q` (and `q = 2` means odd). -/
private def isQRBool (q d : ℕ) : Bool :=
  if q == 2 then d % 2 == 1
  else d % q != 0 && (d % q) ^ ((q - 1) / 2) % q == 1

private lemma isQRBool_of_eq {b d p a q : ℕ} (hq : q.Prime) (hqb : q ∣ b)
    (heq : d * p ^ 2 = b * a + 1) : isQRBool q d = true := by
  have hcop : ¬ q ∣ d := by
    intro hqd
    have h1 : q ∣ d * p ^ 2 := dvd_mul_of_dvd_left hqd _
    rw [heq] at h1
    have h2 : q ∣ b * a := dvd_mul_of_dvd_left hqb _
    exact hq.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right h2).mp h1))
  have hcop_p : ¬ q ∣ p := by
    intro hqp
    have h1 : q ∣ d * p ^ 2 := dvd_mul_of_dvd_right (dvd_pow hqp (by decide)) d
    rw [heq] at h1
    have h2 : q ∣ b * a := dvd_mul_of_dvd_left hqb _
    exact hq.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right h2).mp h1))
  unfold isQRBool
  by_cases hq2 : q = 2
  · subst hq2
    simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq]
    have : d % 2 ≠ 0 := fun h => hcop (Nat.dvd_of_mod_eq_zero h)
    omega
  · simp only [beq_iff_eq, hq2, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq]
    refine ⟨fun h => hcop (Nat.dvd_of_mod_eq_zero h), ?_⟩
    have : Fact q.Prime := ⟨hq⟩
    have hq_odd : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
    have h2e : 2 * ((q - 1) / 2) = q - 1 := by omega
    have hmod : (d : ZMod q) * (p : ZMod q) ^ 2 = 1 := by
      have h1 : ((d * p ^ 2 : ℕ) : ZMod q) = ((b * a + 1 : ℕ) : ZMod q) := by rw [heq]
      push_cast at h1
      have hb0 : (b : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff b q).mpr hqb
      rw [hb0, zero_mul, zero_add] at h1
      exact h1
    have hp0 : (p : ZMod q) ≠ 0 := by
      intro h; exact hcop_p ((ZMod.natCast_eq_zero_iff p q).mp h)
    have hflt : (p : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hp0
    have hpow : (d : ZMod q) ^ ((q - 1) / 2) = 1 := by
      have hmul : ((d : ZMod q) * (p : ZMod q) ^ 2) ^ ((q - 1) / 2) = 1 := by rw [hmod, one_pow]
      rw [mul_pow, ← pow_mul, h2e, hflt, mul_one] at hmul
      exact hmul
    have hval : ((d % q) ^ ((q - 1) / 2) % q : ℕ) = ((d : ZMod q) ^ ((q - 1) / 2)).val := by
      rw [← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_mod]
    rw [hval, hpow]
    exact ZMod.val_one q

private def isSqfreeBool (n : ℕ) : Bool :=
  if n == 0 then false
  else
    let rec go (d : ℕ) (fuel : ℕ) : Bool :=
      match fuel with
      | 0 => true
      | f + 1 =>
        if d * d > n then true
        else if n % (d * d) == 0 then false
        else go (d + 1) f
    go 2 n

private lemma isSqfreeBool_of_sqfree {n : ℕ} (hn : Squarefree n) : isSqfreeBool n = true := by
  have hn0 : n ≠ 0 := hn.ne_zero
  unfold isSqfreeBool
  simp only [beq_iff_eq, hn0, ↓reduceIte]
  suffices ∀ d fuel, 2 ≤ d → isSqfreeBool.go n d fuel = true by exact this 2 n (by omega)
  intro d fuel
  induction fuel generalizing d with
  | zero => intro _; rfl
  | succ f ih =>
    intro hd
    unfold isSqfreeBool.go
    split_ifs with hgt hdvd
    · rfl
    · exfalso
      simp only [beq_iff_eq] at hdvd
      have hdd : d * d ∣ n := Nat.dvd_of_mod_eq_zero hdvd
      have hu := hn d hdd
      rw [Nat.isUnit_iff] at hu
      omega
    · exact ih (d + 1) (by omega)

/-- If `L` is a list of lower bounds for successive primes (every prime `> a` is `≥ b` for adjacent `a, b` in `L`),
and `T` is a finset of primes all `≥ L.head`, with `L.length ≤ T.card`, then `L.prod ≤ ∏ q ∈ T, q`. -/
private lemma prod_ge_of_prime_chain : ∀ (L : List ℕ) (T : Finset ℕ),
    (∀ q ∈ T, q.Prime) →
    L.IsChain (fun x y => ∀ q : ℕ, q.Prime → x < q → y ≤ q) →
    (∀ hL : L ≠ [], ∀ q ∈ T, L.head hL ≤ q) →
    L.length ≤ T.card →
    L.prod ≤ ∏ q ∈ T, q
  | [], T, hT, _, _, _ => by
    simp only [List.prod_nil]
    exact Finset.one_le_prod' fun q hq => (hT q hq).one_lt.le
  | [a], T, hT, _, hhead, hlen => by
    simp only [List.prod_singleton]
    have hne : T.Nonempty := Finset.card_pos.mp (by simp only [List.length_singleton] at hlen; omega)
    obtain ⟨q, hq⟩ := hne
    have hqa : a ≤ q := hhead (by simp) q hq
    calc a ≤ q := hqa
      _ ≤ ∏ x ∈ T, x := Finset.single_le_prod' (fun x hx => (hT x hx).one_lt.le) hq
  | a :: b :: rest, T, hT, hch, hhead, hlen => by
    have hne : T.Nonempty := Finset.card_pos.mp (by simp only [List.length_cons] at hlen; omega)
    let m := T.min' hne
    have hmT : m ∈ T := Finset.min'_mem T hne
    have hma : a ≤ m := hhead (by simp) m hmT
    have ⟨hstep, hch'⟩ := List.isChain_cons_cons.mp hch
    have hhead' : ∀ hL : (b :: rest) ≠ [], ∀ q ∈ T.erase m, (b :: rest).head hL ≤ q := by
      intro _ q hq
      have ⟨hne_m, hqT⟩ := Finset.mem_erase.mp hq
      have hmq : m ≤ q := Finset.min'_le T q hqT
      have hlt : a < q := by omega
      exact hstep q (hT q hqT) hlt
    have hlen' : (b :: rest).length ≤ (T.erase m).card := by
      rw [Finset.card_erase_of_mem hmT]; simp only [List.length_cons] at hlen ⊢; omega
    have ih := prod_ge_of_prime_chain (b :: rest) (T.erase m)
      (fun q hq => hT q (Finset.mem_of_mem_erase hq)) hch' hhead' hlen'
    rw [List.prod_cons, ← Finset.mul_prod_erase T (fun x => x) hmT]
    exact Nat.mul_le_mul hma ih

private def maxTailOfList : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p :: ps, rem => if p ≤ rem then 1 + maxTailOfList ps (rem / p) else 0

private lemma prod_take_gt_of_maxTail : ∀ (L : List ℕ) (rem : ℕ),
    (∀ x ∈ L, 0 < x) →
    maxTailOfList L rem < L.length →
    rem < (L.take (maxTailOfList L rem + 1)).prod
  | [], _, _, hlen => by simp at hlen
  | p :: ps, rem, hpos, hlen => by
    unfold maxTailOfList at hlen ⊢
    split_ifs with hp
    · simp only [hp, ↓reduceIte, List.length_cons] at hlen
      have hlt : maxTailOfList ps (rem / p) < ps.length := by omega
      have ih := prod_take_gt_of_maxTail ps (rem / p) (fun x hx => hpos x (List.mem_cons_of_mem p hx)) hlt
      have hp0 : 0 < p := hpos p (List.mem_cons_self ..)
      rw [show 1 + maxTailOfList ps (rem / p) + 1 = (maxTailOfList ps (rem / p) + 1) + 1 by omega,
          List.take_succ_cons, List.prod_cons]
      have hdiv : p * (rem / p) + rem % p = rem := Nat.div_add_mod rem p
      have hmod : rem % p < p := Nat.mod_lt rem hp0
      nlinarith
    · simp only [zero_add, List.take_succ_cons, List.take_zero, List.prod_cons, List.prod_nil, mul_one]
      omega

private lemma tail_card_le_maxTail (tailList : List ℕ)
    (hpos : ∀ x ∈ tailList, 0 < x)
    (hch : tailList.IsChain (fun x y => ∀ q : ℕ, q.Prime → x < q → y ≤ q))
    {T : Finset ℕ} {rem : ℕ}
    (hT : ∀ q ∈ T, q.Prime)
    (hTge : ∀ hne : tailList ≠ [], ∀ q ∈ T, tailList.head hne ≤ q)
    (hprod : ∏ q ∈ T, q ≤ rem)
    (hrem_lt : rem < tailList.prod) :
    T.card ≤ maxTailOfList tailList rem := by
  have hrem_pos : 1 ≤ rem := le_trans (Finset.one_le_prod' fun q hq => (hT q hq).one_lt.le) hprod
  have hlt_len : maxTailOfList tailList rem < tailList.length := by
    by_contra hge
    push Not at hge
    have hfull : ∀ (L : List ℕ) (r : ℕ), 1 ≤ r → (∀ x ∈ L, 0 < x) → L.length ≤ maxTailOfList L r → L.prod ≤ r := by
      intro L
      induction L with
      | nil => intro r hr _ _; simpa using hr
      | cons p ps ih =>
        intro r _ hps hl
        unfold maxTailOfList at hl
        split_ifs at hl with hp
        · simp only [List.length_cons] at hl
          have hp0 : 0 < p := hps p (List.mem_cons_self ..)
          have hrp : 1 ≤ r / p := Nat.div_pos hp hp0
          have h1 := ih (r / p) hrp (fun x hx => hps x (List.mem_cons_of_mem p hx)) (by omega)
          rw [List.prod_cons]
          calc p * ps.prod ≤ p * (r / p) := Nat.mul_le_mul_left p h1
            _ ≤ r := Nat.mul_div_le r p
        · simp at hl
    have := hfull tailList rem hrem_pos hpos hge
    omega
  by_contra hgt
  push Not at hgt
  let L' := tailList.take (maxTailOfList tailList rem + 1)
  have hL'_len : L'.length = maxTailOfList tailList rem + 1 := List.length_take_of_le (by omega)
  have hL'_ch : L'.IsChain (fun x y => ∀ q : ℕ, q.Prime → x < q → y ≤ q) := hch.take _
  have hL'_head : ∀ hne : L' ≠ [], ∀ q ∈ T, L'.head hne ≤ q := by
    intro hne q hq
    have htl_ne : tailList ≠ [] := by intro h; simp [L', h] at hne
    have heq : L'.head hne = tailList.head htl_ne := by
      cases tailList with
      | nil => exact absurd rfl htl_ne
      | cons p ps => simp [L']
    rw [heq]; exact hTge htl_ne q hq
  have hge := prod_ge_of_prime_chain L' T hT hL'_ch hL'_head (by omega)
  have hlt : rem < L'.prod := prod_take_gt_of_maxTail tailList rem hpos hlt_len
  omega

/-- Recursive QR-tree verifier for bounding `mult * 2^(k_cnt + t) * ∑_{d ∈ D} w(d) ≤ bound`. -/
private def checkQRTree (N_hi : ℕ) (tailList : List ℕ) (w : ℕ → ℕ) (mult bound : ℕ) :
    List ℕ → ℕ → ℕ → List ℕ → Bool
  | [], prod, k_cnt, D =>
    let t := maxTailOfList tailList (N_hi / prod)
    decide (mult * 2 ^ (k_cnt + t) * (D.map w).sum ≤ bound)
  | q :: qs, prod, k_cnt, D =>
    checkQRTree N_hi tailList w mult bound qs prod k_cnt D &&
    (if prod * q < N_hi then
      checkQRTree N_hi tailList w mult bound qs (prod * q) (k_cnt + 1) (D.filter (isQRBool q))
    else true)

private lemma qrTree_sound (N_hi : ℕ) (tailList : List ℕ) (w : ℕ → ℕ) (mult bound : ℕ)
    (b : ℕ) (hb_pos : 0 < b) (hb_le : b ≤ N_hi) (hN_ne : b = N_hi → 25 ∣ b)
    (qs : List ℕ) (prod k_cnt : ℕ) (D : List ℕ)
    (hqs_pr : ∀ q ∈ qs, q.Prime) (hqs_nd : qs.Nodup)
    (hprod_dvd : prod ∣ b) (hprod_pos : 0 < prod) (hprod_no25 : ¬ 25 ∣ prod)
    (hdisj : ∀ q ∈ qs, ¬ q ∣ prod)
    (hcheck : checkQRTree N_hi tailList w mult bound qs prod k_cnt D = true) :
    let S := (qs.filter (fun q => decide (q ∣ b))).toFinset
    let D' := D.filter (fun d => qs.all (fun q => !(decide (q ∣ b)) || isQRBool q d))
    let t := maxTailOfList tailList (N_hi / (prod * ∏ q ∈ S, q))
    mult * 2 ^ (k_cnt + S.card + t) * (D'.map w).sum ≤ bound := by
  induction qs generalizing prod k_cnt D with
  | nil =>
    simp only [checkQRTree, decide_eq_true_eq] at hcheck
    simpa [List.filter_nil, Finset.prod_empty, mul_one] using hcheck
  | cons q qs ih =>
    simp only [checkQRTree, Bool.and_eq_true] at hcheck
    have hq_pr : q.Prime := hqs_pr q (List.mem_cons_self ..)
    have hqs_pr' : ∀ r ∈ qs, r.Prime := fun r hr => hqs_pr r (List.mem_cons_of_mem q hr)
    have ⟨hq_not_mem, hqs_nd'⟩ := List.nodup_cons.mp hqs_nd
    have hdisj' : ∀ r ∈ qs, ¬ r ∣ prod := fun r hr => hdisj r (List.mem_cons_of_mem q hr)
    by_cases hqb : q ∣ b
    · have hcop : Nat.Coprime prod q := (Nat.Prime.coprime_iff_not_dvd hq_pr).mpr (hdisj q (List.mem_cons_self ..)) |>.symm
      have hprodq_dvd : prod * q ∣ b := hcop.mul_dvd_of_dvd_of_dvd hprod_dvd hqb
      have hprodq_no25 : ¬ 25 ∣ prod * q := by
        intro h25
        by_cases hq5 : q = 5
        · subst hq5
          have h5p : 5 ∣ prod := by
            have : 5 * 5 ∣ prod * 5 := h25
            exact (Nat.mul_dvd_mul_iff_right (by decide)).mp this
          exact hdisj 5 (List.mem_cons_self ..) h5p
        · have hcop25 : Nat.Coprime 25 q := by
            rw [show (25 : ℕ) = 5 ^ 2 by decide]
            exact (Nat.prime_five.coprime_iff_not_dvd.mpr fun h => by
              rcases hq_pr.eq_one_or_self_of_dvd 5 h with h1 | h5 <;> omega).pow_left 2
          exact hprod_no25 (hcop25.dvd_of_dvd_mul_right h25)
      have hprodq_lt : prod * q < N_hi := by
        have hle := Nat.le_of_dvd hb_pos hprodq_dvd
        by_cases hbeq : b = N_hi
        · have hne : prod * q ≠ b := fun heq => hprodq_no25 (heq ▸ hN_ne hbeq)
          omega
        · omega
      have hcheck2 : checkQRTree N_hi tailList w mult bound qs (prod * q) (k_cnt + 1) (D.filter (isQRBool q)) = true := by
        simpa [hprodq_lt] using hcheck.2
      have hdisj_q : ∀ r ∈ qs, ¬ r ∣ prod * q := by
        intro r hr hdvd
        rcases (hqs_pr' r hr).dvd_mul.mp hdvd with h1 | h2
        · exact hdisj' r hr h1
        · rcases hq_pr.eq_one_or_self_of_dvd r h2 with h1 | hself
          · exact (hqs_pr' r hr).ne_one h1
          · exact hq_not_mem (hself ▸ hr)
      have hrec := ih (prod * q) (k_cnt + 1) (D.filter (isQRBool q)) hqs_pr' hqs_nd' hprodq_dvd
        (Nat.mul_pos hprod_pos hq_pr.pos) hprodq_no25 hdisj_q hcheck2
      dsimp only at hrec ⊢
      have hS_eq : ((q :: qs).filter (fun r => decide (r ∣ b))).toFinset =
          insert q (qs.filter (fun r => decide (r ∣ b))).toFinset := by
        ext r; simp [hqb]
      have hq_not_in : q ∉ (qs.filter (fun r => decide (r ∣ b))).toFinset := by
        simp [hq_not_mem]
      have hcard_eq : k_cnt + ((q :: qs).filter (fun r => decide (r ∣ b))).toFinset.card =
          (k_cnt + 1) + (qs.filter (fun r => decide (r ∣ b))).toFinset.card := by
        rw [hS_eq, Finset.card_insert_of_notMem hq_not_in]; omega
      have hprod_eq : prod * ∏ r ∈ ((q :: qs).filter (fun r => decide (r ∣ b))).toFinset, r =
          (prod * q) * ∏ r ∈ (qs.filter (fun r => decide (r ∣ b))).toFinset, r := by
        rw [hS_eq, Finset.prod_insert hq_not_in]; ring
      have hD_eq : D.filter (fun d => (q :: qs).all (fun r => !(decide (r ∣ b)) || isQRBool r d)) =
          (D.filter (isQRBool q)).filter (fun d => qs.all (fun r => !(decide (r ∣ b)) || isQRBool r d)) := by
        rw [List.filter_filter]
        apply List.filter_congr
        intro d _
        simp [hqb, Bool.and_comm]
      rw [hcard_eq, hprod_eq, hD_eq]
      exact hrec
    · have hrec := ih prod k_cnt D hqs_pr' hqs_nd' hprod_dvd hprod_pos hprod_no25 hdisj' hcheck.1
      dsimp only at hrec ⊢
      have hS_eq : ((q :: qs).filter (fun r => decide (r ∣ b))).toFinset =
          (qs.filter (fun r => decide (r ∣ b))).toFinset := by
        ext r; simp [hqb]
      have hD_eq : D.filter (fun d => (q :: qs).all (fun r => !(decide (r ∣ b)) || isQRBool r d)) =
          D.filter (fun d => qs.all (fun r => !(decide (r ∣ b)) || isQRBool r d)) := by
        apply List.filter_congr
        intro d _
        simp [hqb]
      rw [hS_eq, hD_eq]
      exact hrec

/- ### Section 4: Diagonal Sieve (`a^2 + 1`) -/

private lemma diag_single_root_of_gt_sqrt {N p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hgt : 2 * N < p * p) :
    ((Finset.Icc 1 N).filter (fun a => p * p ∣ a * a + 1)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
  have hbI := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
  have had := (Finset.mem_filter.mp ha).2
  have hbd := (Finset.mem_filter.mp hb).2
  by_contra hne
  suffices ∀ x y, 1 ≤ x → x < y → y ≤ N → p * p ∣ x * x + 1 → p * p ∣ y * y + 1 → False by
    rcases lt_or_gt_of_ne hne with h | h
    · exact this a b haI.1 h hbI.2 had hbd
    · exact this b a hbI.1 h haI.2 hbd had
  intro x y hx hxy hy hxd hyd
  have hsub : p * p ∣ (y - x) * (y + x) := by
    have hxy2 : x * x + 1 ≤ y * y + 1 := by nlinarith
    have heq : (y * y + 1) - (x * x + 1) = (y - x) * (y + x) := by
      zify [hxy.le, hxy2]; ring
    rw [← heq]
    exact Nat.dvd_sub hyd hxd
  have h1 : ¬ p * p ∣ y - x := fun h => by
    have := Nat.le_of_dvd (by omega) h; omega
  have h2 : ¬ p * p ∣ y + x := fun h => by
    have := Nat.le_of_dvd (by omega) h; omega
  have hp_sub : p ∣ y - x := by
    by_contra hns
    have hcop : Nat.Coprime (p * p) (y - x) := by
      rw [← pow_two]; exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr hns).pow_left 2
    exact h2 (hcop.dvd_of_dvd_mul_left hsub)
  have hp_add : p ∣ y + x := by
    by_contra hna
    have hcop : Nat.Coprime (p * p) (y + x) := by
      rw [← pow_two]; exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr hna).pow_left 2
    exact h1 (hcop.dvd_of_dvd_mul_right hsub)
  have hp2y : p ∣ 2 * y := by
    have : (y - x) + (y + x) = 2 * y := by omega
    rw [← this]; exact dvd_add hp_sub hp_add
  have hpy : p ∣ y := (hp.dvd_mul.mp hp2y).resolve_left (fun h => by
    rcases Nat.prime_two.eq_one_or_self_of_dvd p h with h1' | h2'
    · exact hp.ne_one h1'
    · exact hp2 h2')
  have hp1 : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_left hpy y)).mp (dvd_trans (dvd_mul_left p p) hyd)
  exact hp.one_lt.ne' (Nat.dvd_one.mp hp1)

private lemma diagonal_gap {d a b p q : ℕ} (hp : 2 ≤ p) (hlt : p < q) (hle : q ≤ 2 * p)
    (ha : a * a + 1 = d * (p * p)) (hb : b * b + 1 = d * (q * q)) : False := by
  have hd : 1 ≤ d := by
    by_contra h0; push Not at h0
    have : d = 0 := by omega
    rw [this, zero_mul] at ha; omega
  have hd2 : 2 ≤ d := by
    by_contra hd1
    have : d = 1 := by omega
    rw [this, one_mul] at ha
    have : a < p := by nlinarith
    have : a + 1 ≤ p := by omega
    nlinarith
  have hab : a < b := by
    by_contra hba; push Not at hba
    have h1 : b * b ≤ a * a := Nat.mul_le_mul hba hba
    have h2 : p * p < q * q := Nat.mul_lt_mul'' hlt hlt
    nlinarith
  have hdiffZ : ((b : ℤ) * (p : ℤ) - (a : ℤ) * (q : ℤ)) * ((b : ℤ) * (p : ℤ) + (a : ℤ) * (q : ℤ)) =
      (q : ℤ) ^ 2 - (p : ℤ) ^ 2 := by
    have haZ : (a : ℤ) ^ 2 + 1 = (d : ℤ) * (p : ℤ) ^ 2 := by simp only [pow_two]; exact_mod_cast ha
    have hbZ : (b : ℤ) ^ 2 + 1 = (d : ℤ) * (q : ℤ) ^ 2 := by simp only [pow_two]; exact_mod_cast hb
    linear_combination (p : ℤ) ^ 2 * hbZ - (q : ℤ) ^ 2 * haZ
  have hpos_rhs : (0 : ℤ) < (q : ℤ) ^ 2 - (p : ℤ) ^ 2 := by nlinarith
  have hpos_sum : (0 : ℤ) < (b : ℤ) * (p : ℤ) + (a : ℤ) * (q : ℤ) := by
    have : 1 ≤ b := by omega
    nlinarith
  have hpos_sub : (1 : ℤ) ≤ (b : ℤ) * (p : ℤ) - (a : ℤ) * (q : ℤ) := by
    have hgt0 : (0 : ℤ) < (b : ℤ) * (p : ℤ) - (a : ℤ) * (q : ℤ) := by nlinarith
    omega
  have hsum_le : (b : ℤ) * (p : ℤ) + (a : ℤ) * (q : ℤ) ≤ (q : ℤ) ^ 2 - (p : ℤ) ^ 2 := by nlinarith
  have hap : p < a := by nlinarith
  have hbq : q < b := by nlinarith
  nlinarith


private lemma sum_inv_sq_1mod4_le400_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p % 4 = 1 ∧ 13 ≤ p ∧ p ≤ 400) :
    ∑ p ∈ P, (2 : ℝ) / (p : ℝ) ^ 2 ≤ 273 / 10000 := by
  have h1 : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ (13639021 : ℝ) / 1000000000 := by
    apply sum_inv_sq_list_nat_le (L := primes400.filter (fun p => p % 4 == 1 && 13 ≤ p))
    · decide +kernel
    · intro p hp
      have hchk : (primes400.filter (fun x => x % 4 == 1 && 13 ≤ x)).all (fun x => 0 < x) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp hchk p hp)
    · decide +kernel
    · intro p hp
      have ⟨hpr, h4, h13, hle⟩ := hP p hp
      refine List.mem_filter.mpr ⟨prime_le_400_mem hpr hle, ?_⟩; simp [h4, h13]
  have heq : ∑ p ∈ P, (2 : ℝ) / (p : ℝ) ^ 2 = 2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
  rw [heq]; linarith

private lemma sum_inv_sq_1mod4_37_400_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p % 4 = 1 ∧ 37 ≤ p ∧ p ≤ 400) :
    ∑ p ∈ P, (2 : ℝ) / (p : ℝ) ^ 2 ≤ 62 / 10000 := by
  have h1 : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ (3072592 : ℝ) / 1000000000 := by
    apply sum_inv_sq_list_nat_le (L := primes400.filter (fun p => p % 4 == 1 && 37 ≤ p))
    · decide +kernel
    · intro p hp
      have hchk : (primes400.filter (fun x => x % 4 == 1 && 37 ≤ x)).all (fun x => 0 < x) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp hchk p hp)
    · decide +kernel
    · intro p hp
      have ⟨hpr, h4, h37, hle⟩ := hP p hp
      refine List.mem_filter.mpr ⟨prime_le_400_mem hpr hle, ?_⟩; simp [h4, h37]
  have heq : ∑ p ∈ P, (2 : ℝ) / (p : ℝ) ^ 2 = 2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
  rw [heq]; linarith

private lemma pi4_400_le : ((Nat.primesLE 400).filter (fun p => p % 4 = 1 ∧ 13 ≤ p)).card ≤ 36 := by
  have hsub : (Nat.primesLE 400).filter (fun p => p % 4 = 1 ∧ 13 ≤ p) ⊆
      (primes400.filter (fun p => p % 4 == 1 && 13 ≤ p)).toFinset := fun p hp => by
    have ⟨hm, h4, h13⟩ := Finset.mem_filter.mp hp
    have ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hm
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨prime_le_400_mem hpr hle, by simp [h4, h13]⟩)
  have hlen : (primes400.filter (fun p => p % 4 == 1 && 13 ≤ p)).length ≤ 36 := by decide +kernel
  exact ((Finset.card_le_card hsub).trans (List.toFinset_card_le _)).trans hlen

private lemma pi4_37_400_le : ((Nat.primesLE 400).filter (fun p => p % 4 = 1 ∧ 37 ≤ p)).card ≤ 33 := by
  have hsub : (Nat.primesLE 400).filter (fun p => p % 4 = 1 ∧ 37 ≤ p) ⊆
      (primes400.filter (fun p => p % 4 == 1 && 37 ≤ p)).toFinset := fun p hp => by
    have ⟨hm, h4, h37⟩ := Finset.mem_filter.mp hp
    have ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hm
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨prime_le_400_mem hpr hle, by simp [h4, h37]⟩)
  have hlen : (primes400.filter (fun p => p % 4 == 1 && 37 ≤ p)).length ≤ 33 := by decide +kernel
  exact ((Finset.card_le_card hsub).trans (List.toFinset_card_le _)).trans hlen


private def D_mod25_40 : List ℕ :=
  (List.range 1601).filter (fun d => 1 ≤ d && (d % 5 == 2 || d % 5 == 3) && isSqfreeBool d)
private def D_mod25_48 : List ℕ :=
  (List.range 2305).filter (fun d => 1 ≤ d && (d % 5 == 2 || d % 5 == 3) && isSqfreeBool d)
private def D_sqf_40 : List ℕ :=
  (List.range 1601).filter (fun d => 1 ≤ d && isSqfreeBool d)
private def D_sqf_48 : List ℕ :=
  (List.range 2305).filter (fun d => 1 ≤ d && isSqfreeBool d)

-- 1. Case Ib coprime30: [5M,10M] <= 6528, [10M,40M] <= 13024, [40M,160M] <= 37440
private lemma cert_ib_cop_10M :
    checkQRTree 10000000 [53, 59, 61, 67] (fun _ => 1) 2 6528
      [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] 1 0 D_mod25_40 = true := by decide +kernel

private lemma cert_ib_cop_40M :
    checkQRTree 40000000 [37, 41, 43, 47, 53] (fun _ => 1) 2 13024
      [7, 11, 13, 17, 19, 23, 29, 31] 1 0 D_mod25_40 = true := by decide +kernel

private lemma cert_ib_cop_160M :
    checkQRTree 160000000 [29, 31, 37, 41, 43, 47] (fun _ => 1) 2 37440
      [7, 11, 13, 17, 19, 23] 1 0 D_mod25_48 = true := by decide +kernel

-- 2. Case Ib / III.2b even (2 || b and 4 | b):
private lemma cert_ib_even2_10M :
    checkQRTree 10000000 [53, 59, 61, 67] (fun _ => 1) 4 8672
      [3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] 2 0 (D_mod25_40.filter (fun d => d % 2 == 1)) = true := by decide +kernel

private lemma cert_ib_even4_10M :
    checkQRTree 10000000 [53, 59, 61, 67] (fun _ => 1) 8 8896
      [3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] 4 0 (D_mod25_40.filter (fun d => d % 4 == 1)) = true := by decide +kernel

private lemma cert_ib_even2_40M :
    checkQRTree 40000000 [37, 41, 43, 47, 53] (fun _ => 1) 4 17344
      [3, 7, 11, 13, 17, 19, 23, 29, 31] 2 0 (D_mod25_40.filter (fun d => d % 2 == 1)) = true := by decide +kernel

private lemma cert_ib_even4_40M :
    checkQRTree 40000000 [37, 41, 43, 47, 53] (fun _ => 1) 8 17792
      [3, 7, 11, 13, 17, 19, 23, 29, 31] 4 0 (D_mod25_40.filter (fun d => d % 4 == 1)) = true := by decide +kernel

private lemma cert_ib_even2_160M :
    checkQRTree 160000000 [29, 31, 37, 41, 43, 47] (fun _ => 1) 4 49920
      [3, 7, 11, 13, 17, 19, 23] 2 0 (D_mod25_48.filter (fun d => d % 2 == 1)) = true := by decide +kernel

private lemma cert_ib_even4_160M :
    checkQRTree 160000000 [29, 31, 37, 41, 43, 47] (fun _ => 1) 8 25344
      [3, 7, 11, 13, 17, 19, 23] 4 0 (D_mod25_48.filter (fun d => d % 4 == 1)) = true := by decide +kernel

-- 3. Case Ib div3_odd (3 | b, 2 nmid b, 5 nmid b):
private lemma cert_ib_div3_10M :
    checkQRTree 10000000 [53, 59, 61, 67] (fun _ => 1) 4 4928
      [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] 3 0 (D_mod25_40.filter (fun d => d % 3 == 1)) = true := by decide +kernel

private lemma cert_ib_div3_40M :
    checkQRTree 40000000 [37, 41, 43, 47, 53] (fun _ => 1) 4 10112
      [7, 11, 13, 17, 19, 23, 29, 31] 3 0 (D_mod25_40.filter (fun d => d % 3 == 1)) = true := by decide +kernel

private lemma cert_ib_div3_160M :
    checkQRTree 160000000 [29, 31, 37, 41, 43, 47] (fun _ => 1) 4 28288
      [7, 11, 13, 17, 19, 23] 3 0 (D_mod25_48.filter (fun d => d % 3 == 1)) = true := by decide +kernel

-- 4. General odd (Cases III.1, III.2a, III.2b):
private lemma cert_gen_odd_10M :
    checkQRTree 10000000 [53, 59, 61, 67] (fun d => 1 + 40 / (2 * d)) 1 8240
      [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] 1 0 D_sqf_40 = true := by decide +kernel

private lemma cert_gen_odd_40M :
    checkQRTree 40000000 [37, 41, 43, 47, 53] (fun d => 1 + 40 / (2 * d)) 1 16480
      [3, 5, 7, 11, 13, 17, 19, 23, 29, 31] 1 0 D_sqf_40 = true := by decide +kernel

private lemma cert_gen_odd_160M :
    checkQRTree 160000000 [29, 31, 37, 41, 43, 47] (fun d => 1 + 48 / (2 * d)) 1 46944
      [3, 5, 7, 11, 13, 17, 19, 23] 1 0 D_sqf_48 = true := by decide +kernel

-- 5. General even (Case II: 2 || b and 4 | b):
private lemma cert_gen_even2_10M :
    checkQRTree 10000000 [53, 59, 61, 67] (fun d => 1 + 40 / d) 2 11840
      [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] 2 0 (D_sqf_40.filter (fun d => d % 2 == 1)) = true := by decide +kernel

private lemma cert_gen_even4_10M :
    checkQRTree 10000000 [53, 59, 61, 67] (fun d => 1 + 40 / d) 4 12416
      [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] 4 0 (D_sqf_40.filter (fun d => d % 4 == 1)) = true := by decide +kernel

private lemma cert_gen_even2_40M :
    checkQRTree 40000000 [37, 41, 43, 47, 53] (fun d => 1 + 40 / d) 2 23552
      [3, 5, 7, 11, 13, 17, 19, 23, 29, 31] 2 0 (D_sqf_40.filter (fun d => d % 2 == 1)) = true := by decide +kernel

private lemma cert_gen_even4_40M :
    checkQRTree 40000000 [37, 41, 43, 47, 53] (fun d => 1 + 40 / d) 4 24320
      [3, 5, 7, 11, 13, 17, 19, 23, 29, 31] 4 0 (D_sqf_40.filter (fun d => d % 4 == 1)) = true := by decide +kernel

private lemma cert_gen_even2_160M :
    checkQRTree 160000000 [29, 31, 37, 41, 43, 47] (fun d => 1 + 48 / d) 2 66496
      [3, 5, 7, 11, 13, 17, 19, 23] 2 0 (D_sqf_48.filter (fun d => d % 2 == 1)) = true := by decide +kernel

private lemma cert_gen_even4_160M :
    checkQRTree 160000000 [29, 31, 37, 41, 43, 47] (fun d => 1 + 48 / d) 4 35200
      [3, 5, 7, 11, 13, 17, 19, 23] 4 0 (D_sqf_48.filter (fun d => d % 4 == 1)) = true := by decide +kernel

private def diagBadPrimes120 : List ℕ :=
  [3, 7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, 103, 107]

private def isDiagAdmissible120 (d : ℕ) : Bool :=
  2 ≤ d && d < 14400 && isSqfreeBool d && (d % 4 == 1 || d % 4 == 2) &&
  diagBadPrimes120.all (fun q => d % q != 0)

private def diagBands120 (d : ℕ) : ℕ :=
  if 3600 ≤ d then 1
  else if 900 ≤ d then 2
  else if 225 ≤ d then 3
  else if 57 ≤ d then 4
  else if 15 ≤ d then 5
  else if 4 ≤ d then 6
  else 7

private lemma mod25_div_rem {d p : ℕ} (h : (d * p ^ 2) % 25 = 2) : d % 5 = 2 ∨ d % 5 = 3 := by
  have h1 : (d * p ^ 2) % 5 = 2 := by omega
  have h5 : ((d % 5) * (p % 5) ^ 2) % 5 = 2 := by
    have hz : ((d % 5) * (p % 5) ^ 2) % 5 = (d * p ^ 2) % 5 := by
      rw [Nat.mul_mod d, Nat.pow_mod p]; simp [Nat.mul_mod]
    exact hz.trans h1
  have hfin : ∀ a x : Fin 5, (a.val * x.val ^ 2) % 5 = 2 → a.val = 2 ∨ a.val = 3 := by decide
  exact hfin ⟨d % 5, Nat.mod_lt _ (by decide)⟩ ⟨p % 5, Nat.mod_lt _ (by decide)⟩ h5

private lemma root_tag_mod25 {d p q : ℕ} (hp : (d * p ^ 2) % 25 = 2) (hq : (d * q ^ 2) % 25 = 2)
    (htag : (p % 25 ≤ 12) = (q % 25 ≤ 12)) : p ≡ q [MOD 25] := by
  have hfin : ∀ a x y : Fin 25, (a.val * x.val ^ 2) % 25 = 2 → (a.val * y.val ^ 2) % 25 = 2 →
      (x.val ≤ 12) = (y.val ≤ 12) → x = y := by decide +kernel
  have hr (z : ℕ) : ((d % 25) * (z % 25) ^ 2) % 25 = (d * z ^ 2) % 25 := by
    rw [Nat.mul_mod d, Nat.pow_mod z]; simp [Nat.mul_mod]
  have hEq := hfin ⟨d % 25, Nat.mod_lt _ (by decide)⟩ ⟨p % 25, Nat.mod_lt _ (by decide)⟩
    ⟨q % 25, Nat.mod_lt _ (by decide)⟩ ((hr p).trans hp) ((hr q).trans hq) htag
  exact congrArg Fin.val hEq

private lemma fibre_spacing_mod25 {b N K d x y p q : ℕ} (bp : 0 < b) (hK : K ≤ 48) (hd : 2 ≤ d)
    (hy : y ≤ N) (ex : d * p ^ 2 = b * x + 1) (ey : d * q ^ 2 = b * y + 1)
    (big : N < K * p) (hlt : p < q) (hm : 2 * p ≡ 2 * q [MOD 25 * b]) : False := by
  have hgap : 2 * p + 25 * b ≤ 2 * q := hm.add_le_of_lt (by omega)
  let t := q - p
  have hq_eq : q = p + t := by omega
  have ht : 25 * b ≤ 2 * t := by omega
  have hmul : 25 * b * p ≤ 2 * p * t := by nlinarith
  have hNbp : b * N < 48 * b * p := by
    have h1 : b * N < b * (K * p) := Nat.mul_lt_mul_of_pos_left big bp
    have h2 : K * p ≤ 48 * p := Nat.mul_le_mul_right p hK
    nlinarith
  have hbt : b * N < d * (2 * p * t) := by nlinarith
  have he : b * y = b * x + d * (2 * p * t + t ^ 2) := by
    rw [hq_eq] at ey; nlinarith
  have hby : b * y ≤ b * N := Nat.mul_le_mul_left b hy
  nlinarith

private lemma fibre_card_le_general {N K b d step w : ℕ} (hN : 0 < N) (hb : 0 < b) (hd : 0 < d)
    (hstep : 0 < step) (hw : K * b ≤ 2 * d * step * (1 + w))
    (T : Finset ℕ) (p : ℕ → ℕ)
    (hdom : ∀ a ∈ T, a ≤ N)
    (heq : ∀ a ∈ T, d * (p a) ^ 2 = b * a + 1)
    (hbig : ∀ a ∈ T, N < K * p a)
    (hstep_dvd : ∀ x ∈ T, ∀ y ∈ T, p x ≤ p y → step ∣ p y - p x) :
    T.card ≤ 1 + w := by
  by_cases hne : T.Nonempty
  · set pmin := (T.image p).min' (hne.image p)
    obtain ⟨a₀, ha₀T, hp₀⟩ := Finset.mem_image.mp (Finset.min'_mem (T.image p) (hne.image p))
    change p a₀ = pmin at hp₀
    have hmin_le : ∀ a ∈ T, pmin ≤ p a := fun a ha => Finset.min'_le _ _ (Finset.mem_image_of_mem p ha)
    let idx (a : ℕ) : ℕ := (p a - pmin) / step
    have hinj : Set.InjOn idx (T : Set ℕ) := by
      intro x hx y hy hidx
      dsimp only [idx] at hidx
      have h1 : step ∣ p x - pmin := by rw [← hp₀]; exact hstep_dvd a₀ ha₀T x hx (by rw [hp₀]; exact hmin_le x hx)
      have h2 : step ∣ p y - pmin := by rw [← hp₀]; exact hstep_dvd a₀ ha₀T y hy (by rw [hp₀]; exact hmin_le y hy)
      have hpx_sub : p x - pmin = step * ((p x - pmin) / step) := (Nat.mul_div_cancel' h1).symm
      have hpy_sub : p y - pmin = step * ((p y - pmin) / step) := (Nat.mul_div_cancel' h2).symm
      rw [hidx] at hpx_sub
      have hpx_ge := hmin_le x hx
      have hpy_ge := hmin_le y hy
      have hpeq : p x = p y := by omega
      have hx_eq := heq x hx
      have hy_eq := heq y hy
      rw [hpeq] at hx_eq
      have : b * x = b * y := by omega
      exact Nat.eq_of_mul_eq_mul_left hb this
    have hmaps : Set.MapsTo idx (T : Set ℕ) ((Finset.range (1 + w)) : Set ℕ) := by
      intro a ha
      rw [Finset.mem_coe, Finset.mem_range]
      dsimp only [idx]
      have hge : pmin ≤ p a := hmin_le a ha
      have ha_eq := heq a ha
      have h0_eq := heq a₀ ha₀T
      rw [hp₀] at h0_eq
      have hdiff : d * ((p a - pmin) * (p a + pmin)) = b * (a - a₀) := by
        have hba : a₀ ≤ a := by
          have : pmin ^ 2 ≤ (p a) ^ 2 := Nat.pow_le_pow_left hge 2
          nlinarith
        zify [hge, hba]
        have haZ : (d : ℤ) * (p a : ℤ) ^ 2 = (b : ℤ) * (a : ℤ) + 1 := by exact_mod_cast ha_eq
        have h0Z : (d : ℤ) * (pmin : ℤ) ^ 2 = (b : ℤ) * (a₀ : ℤ) + 1 := by exact_mod_cast h0_eq
        linear_combination haZ - h0Z
      have hsum_big : 2 * N < K * (p a + pmin) := by
        have h1 := hbig a ha
        have h2 := hbig a₀ ha₀T
        rw [hp₀] at h2
        rw [mul_add]; omega
      have hba_lt : a - a₀ ≤ N := le_trans (Nat.sub_le a a₀) (hdom a ha)
      by_cases hpa_eq : p a = pmin
      · rw [hpa_eq, Nat.sub_self, Nat.zero_div]; omega
      · have hsub_pos : 0 < p a - pmin := by omega
        have hmul1 : 2 * d * (p a - pmin) * N < K * (d * ((p a - pmin) * (p a + pmin))) := by
          have := Nat.mul_lt_mul_of_pos_left hsum_big (Nat.mul_pos hd hsub_pos)
          linarith
        rw [hdiff] at hmul1
        have hmul2 : K * (b * (a - a₀)) ≤ K * b * N := by
          have := Nat.mul_le_mul_left (K * b) hba_lt
          linarith
        have hlt_N : 2 * d * (p a - pmin) * N < K * b * N := lt_of_lt_of_le hmul1 hmul2
        have hlt : 2 * d * (p a - pmin) < K * b := Nat.lt_of_mul_lt_mul_right hlt_N
        have hlt_step : 2 * d * (p a - pmin) < 2 * d * (step * (1 + w)) := by nlinarith
        have hlt_s : p a - pmin < step * (1 + w) := Nat.lt_of_mul_lt_mul_left hlt_step
        exact (Nat.div_lt_iff_lt_mul hstep).mpr (by rw [mul_comm]; exact hlt_s)
    simpa using Finset.card_le_card_of_injOn idx hmaps hinj
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

private lemma div_sqfree_and_bound {N K b a p : ℕ} (hN : K * K ≤ N) (ha : a ≤ N) (hb : b ≤ N)
    (hbig : N < K * p) (hdvd : p * p ∣ b * a + 1)
    (hno_small : ∀ q : ℕ, q.Prime → K * q ≤ N → ¬ q * q ∣ b * a + 1) :
    let d := (b * a + 1) / (p * p)
    1 ≤ d ∧ d ≤ K * K ∧ Squarefree d ∧ d * p ^ 2 = b * a + 1 := by
  dsimp only
  set d := (b * a + 1) / (p * p)
  have heq : d * p ^ 2 = b * a + 1 := by
    rw [pow_two]; exact Nat.div_mul_cancel hdvd
  have hd1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · rw [hd0, zero_mul] at heq; omega
    · exact hdpos
  have hd_le : d ≤ K * K := by
    have h1 : b * a + 1 ≤ N * N + 1 := by nlinarith
    have h2 : (N + 1) * (N + 1) ≤ (K * p) * (K * p) := Nat.mul_le_mul hbig hbig
    have h3 : d * (p * p) < (K * K) * (p * p) := by
      have : b * a + 1 < (N + 1) * (N + 1) := by nlinarith
      nlinarith [show d * (p * p) = b * a + 1 by rw [← pow_two]; exact heq]
    exact (Nat.lt_of_mul_lt_mul_right h3).le
  have hsqf : Squarefree d := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have hq_le : q * q ≤ d := Nat.le_of_dvd (by omega) hqq
    have hq_le_K : q ≤ K := by nlinarith
    have hKq : K * q ≤ N := le_trans (Nat.mul_le_mul_left K hq_le_K) hN
    have hq_dvd_ba : q * q ∣ b * a + 1 := by
      rw [← heq]; exact dvd_mul_of_dvd_left hqq _
    exact hno_small q hq hKq hq_dvd_ba
  exact ⟨hd1, hd_le, hsqf, heq⟩

private lemma div_mod4_eq_one_of_four_dvd {b a d p : ℕ} (h4 : 4 ∣ b) (hp : p.Prime) (hp2 : 2 < p)
    (heq : d * p ^ 2 = b * a + 1) : d % 4 = 1 := by
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hp2_mod4 : p ^ 2 % 4 = 1 := by
    have : p = 2 * (p / 2) + 1 := by omega
    rw [this]; ring_nf; omega
  have hba_mod4 : (b * a + 1) % 4 = 1 := by
    obtain ⟨k, rfl⟩ := h4
    rw [show 4 * k * a + 1 = 1 + 4 * (k * a) by ring]; omega
  have h1 : ((d % 4) * (p ^ 2 % 4)) % 4 = 1 := by
    rw [← Nat.mul_mod, heq, hba_mod4]
  rw [hp2_mod4, mul_one, Nat.mod_mod] at h1
  exact h1

private lemma diag_prime_mod4_ge13 {a p : ℕ} (hstar : a % 25 ≠ 7 ∧ a % 25 ≠ 18)
    (hp : p.Prime) (hdvd : p * p ∣ a * a + 1) : p % 4 = 1 ∧ 13 ≤ p := by
  have hp1 : p ∣ a * a + 1 := dvd_trans (dvd_mul_left p p) hdvd
  have hne2 : p ≠ 2 := by
    intro h2; subst h2
    have hmod : (a * a + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have : (a % 4) * (a % 4) % 4 = (a * a) % 4 := (Nat.mul_mod a a 4).symm
    have ha4 : a % 4 < 4 := Nat.mod_lt a (by decide)
    interval_cases (a % 4) <;> omega
  have hne5 : p ≠ 5 := by
    intro h5; subst h5
    have h25 : (a * a + 1) % 25 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hchk : ∀ x : Fin 25, (x.val * x.val + 1) % 25 = 0 → x.val = 7 ∨ x.val = 18 := by decide
    have hmod : ((a % 25) * (a % 25) + 1) % 25 = 0 := by
      have : (a * a) % 25 = ((a % 25) * (a % 25)) % 25 := Nat.mul_mod a a 25
      omega
    rcases hchk ⟨a % 25, Nat.mod_lt _ (by decide)⟩ hmod with h7 | h18
    · exact hstar.1 h7
    · exact hstar.2 h18
  have hmod4 : p % 4 = 1 := by
    have : Fact p.Prime := ⟨hp⟩
    have hsq : IsSquare (-1 : ZMod p) := by
      refine ⟨(a : ZMod p), ?_⟩
      have h0 : ((a * a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hp1
      push_cast at h0
      linear_combination -h0
    have hne3 : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hne2)
    omega
  have hge13 : 13 ≤ p := by
    by_contra hlt
    push Not at hlt
    have : p ≤ 12 := by omega
    interval_cases p <;> first | omega | exact absurd hp (by decide)
  exact ⟨hmod4, hge13⟩

private lemma diag_band_of_eq {N a d p : ℕ} (hN : 14400 ≤ N) (ha : a ≤ N) (hd2 : 2 ≤ d)
    (heq : d * (p * p) = a * a + 1) (hbig : N < 120 * p) :
    ∃ k < diagBands120 d, 2 ^ k * N < 120 * p ∧ 120 * p ≤ 2 ^ (k + 1) * N := by
  have hupper : d * (120 * p) ^ 2 ≤ 14400 * (N * N + 1) := by
    have h1 : a * a + 1 ≤ N * N + 1 := by nlinarith
    have h2 : d * (120 * p) ^ 2 = 14400 * (d * (p * p)) := by ring
    rw [h2, heq]; exact Nat.mul_le_mul_left 14400 h1
  have htop : 120 * p ≤ 2 ^ (diagBands120 d) * N := by
    unfold diagBands120
    split_ifs with h1 h2 h3 h4 h5 h6
    · have : (120 * p) ^ 2 < (2 * N + 1) ^ 2 := by nlinarith
      nlinarith
    · have : (120 * p) ^ 2 < (4 * N + 1) ^ 2 := by nlinarith
      nlinarith
    · have : (120 * p) ^ 2 < (8 * N + 1) ^ 2 := by nlinarith
      nlinarith
    · have : (120 * p) ^ 2 < (16 * N + 1) ^ 2 := by nlinarith
      nlinarith
    · have : (120 * p) ^ 2 < (32 * N + 1) ^ 2 := by nlinarith
      nlinarith
    · have : (120 * p) ^ 2 < (64 * N + 1) ^ 2 := by nlinarith
      nlinarith
    · have : (120 * p) ^ 2 < (128 * N + 1) ^ 2 := by nlinarith
      nlinarith
  have hex : ∀ m : ℕ, 120 * p ≤ 2 ^ m * N → ∃ k < m, 2 ^ k * N < 120 * p ∧ 120 * p ≤ 2 ^ (k + 1) * N := by
    intro m
    induction m with
    | zero => intro h0; simp at h0; omega
    | succ m ih =>
      intro hm
      by_cases hlt : 2 ^ m * N < 120 * p
      · exact ⟨m, Nat.lt_succ_self m, hlt, hm⟩
      · obtain ⟨k, hkm, h1, h2⟩ := ih (by omega)
        exact ⟨k, Nat.lt_succ_of_lt hkm, h1, h2⟩
  exact hex (diagBands120 d) htop

/-- Wheel-60 upper bound on primes `p ≡ 1 (mod 4)` in `(32768, X]`: every such prime is coprime
to `3` and `5`, leaving at most `8` residues mod `60`. -/
private lemma primesLE_mod4_gt_32768_wheel60 (X : ℕ) (hX : 32768 ≤ X) :
    ((Nat.primesLE X).filter (fun p => 32768 < p ∧ p % 4 = 1)).card ≤
      8 * ((X - 32768) / 60 + 1) := by
  let S := (Nat.primesLE X).filter (fun p => 32768 < p ∧ p % 4 = 1)
  let goodR : Finset ℕ := ({1, 13, 17, 29, 37, 41, 49, 53} : Finset ℕ)
  have hgood_card : goodR.card = 8 := by decide
  have hsub : S ⊆ goodR.biUnion (fun r => (Finset.Icc 32769 X).filter (fun p => p % 60 = r)) := by
    intro p hp
    have ⟨hm, hgt, h4⟩ := Finset.mem_filter.mp hp
    have ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hm
    have h3 : p % 3 ≠ 0 := fun h => by
      rcases hpr.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h1 | h2 <;> omega
    have h5 : p % 5 ≠ 0 := fun h => by
      rcases hpr.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h) with h1 | h2 <;> omega
    have hmem : p % 60 ∈ goodR := by
      have hlt60 : p % 60 < 60 := Nat.mod_lt p (by decide)
      have h4' : (p % 60) % 4 = 1 := by omega
      have h3' : (p % 60) % 3 ≠ 0 := by omega
      have h5' : (p % 60) % 5 ≠ 0 := by omega
      have hchk : ∀ x : Fin 60, x.val % 4 = 1 → x.val % 3 ≠ 0 → x.val % 5 ≠ 0 → x.val ∈ goodR := by decide
      exact hchk ⟨p % 60, hlt60⟩ h4' h3' h5'
    exact Finset.mem_biUnion.mpr ⟨p % 60, hmem, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩, rfl⟩⟩
  have hcls : ∀ r ∈ goodR, ((Finset.Icc 32769 X).filter (fun p => p % 60 = r)).card ≤ (X - 32768) / 60 + 1 := by
    intro r _
    have hinj : Set.InjOn (fun p => (p - 32769) / 60)
        (((Finset.Icc 32769 X).filter (fun p => p % 60 = r)) : Set ℕ) := by
      intro x hx y hy hdiv
      dsimp only at hdiv
      have hxI := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
      have hyI := Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1
      have hxr := (Finset.mem_filter.mp hx).2
      have hyr := (Finset.mem_filter.mp hy).2
      omega
    have hmaps : Set.MapsTo (fun p => (p - 32769) / 60)
        (((Finset.Icc 32769 X).filter (fun p => p % 60 = r)) : Set ℕ)
        ((Finset.range ((X - 32768) / 60 + 1)) : Set ℕ) := by
      intro x hx
      have hxI := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    simpa using Finset.card_le_card_of_injOn (fun p => (p - 32769) / 60) hmaps hinj
  calc S.card
      ≤ (goodR.biUnion (fun r => (Finset.Icc 32769 X).filter (fun p => p % 60 = r))).card := Finset.card_le_card hsub
    _ ≤ ∑ r ∈ goodR, ((Finset.Icc 32769 X).filter (fun p => p % 60 = r)).card := Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ goodR, ((X - 32768) / 60 + 1) := Finset.sum_le_sum hcls
    _ = 8 * ((X - 32768) / 60 + 1) := by simp [hgood_card]

/-- For any odd prime `p`, `a^2 + 1 ≡ 0 (mod p^2)` has at most `2` solutions in `Fin (p * p)`
(equivalently, at most `2` residue classes mod `p^2`). -/
private lemma diag_two_roots_mod_psq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ r₁ r₂ : ℕ, ∀ a : ℕ, p * p ∣ a * a + 1 → a % (p * p) = r₁ ∨ a % (p * p) = r₂ := by
  by_cases hex : ∃ a₀ : ℕ, p * p ∣ a₀ * a₀ + 1
  · obtain ⟨a₀, ha₀⟩ := hex
    have hpp : 0 < p * p := Nat.mul_pos hp.pos hp.pos
    refine ⟨a₀ % (p * p), (p * p - a₀ % (p * p)) % (p * p), fun a ha => ?_⟩
    have hdivZ : ((p * p : ℕ) : ℤ) ∣ ((a : ℤ) + (a₀ : ℤ)) * ((a : ℤ) - (a₀ : ℤ)) := by
      have h1 : ((p * p : ℕ) : ℤ) ∣ ((a : ℤ) ^ 2 + 1) := by
        simpa [pow_two] using Int.natCast_dvd_natCast.mpr ha
      have h2 : ((p * p : ℕ) : ℤ) ∣ ((a₀ : ℤ) ^ 2 + 1) := by
        simpa [pow_two] using Int.natCast_dvd_natCast.mpr ha₀
      have hsub := dvd_sub h1 h2
      rwa [show ((a : ℤ) ^ 2 + 1) - ((a₀ : ℤ) ^ 2 + 1) = ((a : ℤ) + (a₀ : ℤ)) * ((a : ℤ) - (a₀ : ℤ)) by ring] at hsub
    have hnotboth : ¬ ((p : ℤ) ∣ (a : ℤ) + (a₀ : ℤ) ∧ (p : ℤ) ∣ (a : ℤ) - (a₀ : ℤ)) := by
      rintro ⟨h1, h2⟩
      have h2a0 : (p : ℤ) ∣ 2 * (a₀ : ℤ) := by
        have := dvd_sub h1 h2
        rwa [show ((a : ℤ) + (a₀ : ℤ)) - ((a : ℤ) - (a₀ : ℤ)) = 2 * (a₀ : ℤ) by ring] at this
      have h2a0N : p ∣ 2 * a₀ := Int.natCast_dvd_natCast.mp (by simpa using h2a0)
      have hpa0 : p ∣ a₀ := (hp.dvd_mul.mp h2a0N).resolve_left (fun h => by
        rcases Nat.prime_two.eq_one_or_self_of_dvd p h with h1' | h2'
        · exact hp.ne_one h1'
        · exact hp2 h2')
      have hp1 : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_left hpa0 a₀)).mp (dvd_trans (dvd_mul_left p p) ha₀)
      exact hp.one_lt.ne' (Nat.dvd_one.mp hp1)
    have hor : ((p * p : ℕ) : ℤ) ∣ (a : ℤ) + (a₀ : ℤ) ∨ ((p * p : ℕ) : ℤ) ∣ (a : ℤ) - (a₀ : ℤ) := by
      by_cases hadd : (p : ℤ) ∣ (a : ℤ) + (a₀ : ℤ)
      · left
        have hnsub : ¬ (p : ℤ) ∣ (a : ℤ) - (a₀ : ℤ) := fun hs => hnotboth ⟨hadd, hs⟩
        have hcop : IsCoprime ((p * p : ℕ) : ℤ) ((a : ℤ) - (a₀ : ℤ)) := by
          have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
          have h1 : IsCoprime (p : ℤ) ((a : ℤ) - (a₀ : ℤ)) := (hpZ.coprime_iff_not_dvd).mpr hnsub
          simpa [Nat.cast_mul] using h1.mul_left h1
        exact hcop.dvd_of_dvd_mul_right hdivZ
      · right
        have hcop : IsCoprime ((p * p : ℕ) : ℤ) ((a : ℤ) + (a₀ : ℤ)) := by
          have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
          have h1 : IsCoprime (p : ℤ) ((a : ℤ) + (a₀ : ℤ)) := (hpZ.coprime_iff_not_dvd).mpr hadd
          simpa [Nat.cast_mul] using h1.mul_left h1
        exact hcop.dvd_of_dvd_mul_left hdivZ
    rcases hor with haddZ | hsubZ
    · right
      have haddN : p * p ∣ a + a₀ := Int.natCast_dvd_natCast.mp (by simpa using haddZ)
      have hm : (a + a₀) % (p * p) = 0 := Nat.mod_eq_zero_of_dvd haddN
      have h1 : (a % (p * p) + a₀ % (p * p)) % (p * p) = 0 := by rwa [← Nat.add_mod]
      have ha_lt : a % (p * p) < p * p := Nat.mod_lt a hpp
      have ha0_lt : a₀ % (p * p) < p * p := Nat.mod_lt a₀ hpp
      by_cases h0 : a₀ % (p * p) = 0
      · rw [h0] at h1 ⊢; simp only [add_zero, Nat.sub_zero, Nat.mod_self] at h1 ⊢
        rw [Nat.mod_eq_of_lt ha_lt] at h1; exact h1
      · have hsum : a % (p * p) + a₀ % (p * p) = p * p := by
          have hgt : 0 < a % (p * p) + a₀ % (p * p) := by omega
          have hlt2 : a % (p * p) + a₀ % (p * p) < 2 * (p * p) := by omega
          obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h1
          have hk1 : k = 1 := by nlinarith
          rw [hk1, mul_one] at hk; exact hk
        have hdiff : a % (p * p) = p * p - a₀ % (p * p) := by omega
        rw [hdiff]
        exact (Nat.mod_eq_of_lt (by omega)).symm
    · left
      have hmod : (a₀ : ℤ) ≡ (a : ℤ) [ZMOD (p * p : ℕ)] := Int.modEq_iff_dvd.mpr hsubZ
      exact (Int.natCast_modEq_iff.mp hmod).symm
  · exact ⟨0, 0, fun a ha => (hex ⟨a, ha⟩).elim⟩


private lemma diag_weight_120_le :
    ((List.range 14400).filter isDiagAdmissible120 |>.map diagBands120).sum ≤ 3744 := by
  decide +kernel

private lemma card_Icc_mod_ge {N m r : ℕ} (hm : 0 < m) (hr : r < m) :
    N / m ≤ ((Finset.Icc 1 N).filter (fun a => a % m = r)).card + 1 := by
  let f (k : ℕ) : ℕ := k * m + r
  have hinj : Set.InjOn f ((Finset.Ico 1 (N / m)) : Set ℕ) := by
    intro x _ y _ h; dsimp [f] at h; nlinarith
  have hmaps : Set.MapsTo f ((Finset.Ico 1 (N / m)) : Set ℕ)
      (((Finset.Icc 1 N).filter (fun a => a % m = r)) : Set ℕ) := by
    intro k hk
    have ⟨hk1, hkl⟩ := Finset.mem_Ico.mp hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [f]; nlinarith, ?_⟩, ?_⟩
    · dsimp [f]
      have h1 : (k + 1) * m ≤ (N / m) * m := Nat.mul_le_mul_right m hkl
      have h2 : (N / m) * m ≤ N := Nat.div_mul_le_self N m
      nlinarith
    · dsimp [f]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
  have hc := Finset.card_le_card_of_injOn f hmaps hinj
  simp only [Nat.card_Ico] at hc
  omega

private lemma card_Icc_mod_coprime_ge {N m₁ m₂ r₁ r₂ : ℕ} (hcop : Nat.Coprime m₁ m₂)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hr₁ : r₁ < m₁) (hr₂ : r₂ < m₂) :
    N / (m₁ * m₂) ≤ ((Finset.Icc 1 N).filter (fun a => a % m₁ = r₁ ∧ a % m₂ = r₂)).card + 1 := by
  let x := Nat.chineseRemainder hcop r₁ r₂
  let r := x.val % (m₁ * m₂)
  have hm : 0 < m₁ * m₂ := Nat.mul_pos hm₁ hm₂
  have hr : r < m₁ * m₂ := Nat.mod_lt _ hm
  have hsub : (Finset.Icc 1 N).filter (fun a => a % (m₁ * m₂) = r) ⊆
      (Finset.Icc 1 N).filter (fun a => a % m₁ = r₁ ∧ a % m₂ = r₂) := by
    intro a ha
    have ⟨haI, har⟩ := Finset.mem_filter.mp ha
    have hmod : a ≡ x.val [MOD m₁ * m₂] := by change a % (m₁ * m₂) = x.val % (m₁ * m₂); exact har
    have ⟨h1, h2⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mpr hmod
    have h1' : a % m₁ = r₁ := by
      have := h1.trans x.property.1; change a % m₁ = r₁ % m₁ at this; rwa [Nat.mod_eq_of_lt hr₁] at this
    have h2' : a % m₂ = r₂ := by
      have := h2.trans x.property.2; change a % m₂ = r₂ % m₂ at this; rwa [Nat.mod_eq_of_lt hr₂] at this
    exact Finset.mem_filter.mpr ⟨haI, h1', h2'⟩
  have h1 := card_Icc_mod_ge (N := N) hm hr
  have h2 := Finset.card_le_card hsub
  omega

private lemma nat_div_le_real_0 (a b : ℕ) (hb : 0 < b) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private lemma nat_div_ge_real_0 (a b : ℕ) (hb : 0 < b) : (a : ℝ) / (b : ℝ) - 1 ≤ ((a / b : ℕ) : ℝ) := by
  have h1 : a < (a / b) * b + b := Nat.lt_div_mul_add hb
  have h2 : (a : ℝ) < ((a / b : ℕ) : ℝ) * (b : ℝ) + (b : ℝ) := by exact_mod_cast h1
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [sub_le_iff_le_add, div_le_iff₀ hbR]; nlinarith

private lemma card_IsStar_psq_le_impl {N p c : ℕ} (hp : p.Prime) (hp13 : 13 ≤ p) (hc : c < p * p) :
    (((Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % (p * p) = c)).card : ℝ) ≤
      (23 / 25 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2 + 5 := by
  let A := (Finset.Icc 1 N).filter (fun a => a % (p * p) = c)
  let B7 := A.filter (fun a => a % 25 = 7)
  let B18 := A.filter (fun a => a % 25 = 18)
  let S := (Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % (p * p) = c)
  have hdisj1 : Disjoint B7 B18 := Finset.disjoint_left.mpr fun a h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hdisj2 : Disjoint S (B7 ∪ B18) := Finset.disjoint_left.mpr fun a h1 h2 => by
    have hst := (Finset.mem_filter.mp h1).2.1
    rcases Finset.mem_union.mp h2 with h7 | h18
    · exact hst.1 (Finset.mem_filter.mp h7).2
    · exact hst.2 (Finset.mem_filter.mp h18).2
  have hsub : S ∪ (B7 ∪ B18) ⊆ A := fun a ha => by
    rcases Finset.mem_union.mp ha with hs | hu
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2.2⟩
    · rcases Finset.mem_union.mp hu with h7 | h18
      · exact (Finset.mem_filter.mp h7).1
      · exact (Finset.mem_filter.mp h18).1
  have hcard : S.card + B7.card + B18.card ≤ A.card := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1] at h1; omega
  have hA : A.card ≤ N / (p * p) + 1 := card_Icc_mod_le N (p * p) c (Nat.mul_pos hp.pos hp.pos)
  have hcop : Nat.Coprime 25 (p * p) := by
    rw [show (25 : ℕ) = 5 ^ 2 by decide, ← pow_two]
    exact ((Nat.prime_five.coprime_iff_not_dvd.mpr (fun h => by
      rcases hp.eq_one_or_self_of_dvd 5 h with h1 | h5 <;> omega)).pow_left 2).pow_right 2
  have hB7_eq : B7 = (Finset.Icc 1 N).filter (fun a => a % 25 = 7 ∧ a % (p * p) = c) := by
    ext a; simp only [B7, A, Finset.mem_filter]; tauto
  have hB18_eq : B18 = (Finset.Icc 1 N).filter (fun a => a % 25 = 18 ∧ a % (p * p) = c) := by
    ext a; simp only [B18, A, Finset.mem_filter]; tauto
  have hpp : 0 < p * p := Nat.mul_pos hp.pos hp.pos
  have hB7 := hB7_eq ▸ card_Icc_mod_coprime_ge (N := N) hcop (by decide) hpp (by decide : 7 < 25) hc
  have hB18 := hB18_eq ▸ card_Icc_mod_coprime_ge (N := N) hcop (by decide) hpp (by decide : 18 < 25) hc
  have hcardR : (S.card : ℝ) + (B7.card : ℝ) + (B18.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hcard
  have hAR : (A.card : ℝ) ≤ ((N / (p * p) : ℕ) : ℝ) + 1 := by exact_mod_cast hA
  have hB7R : ((N / (25 * (p * p)) : ℕ) : ℝ) ≤ (B7.card : ℝ) + 1 := by exact_mod_cast hB7
  have hB18R : ((N / (25 * (p * p)) : ℕ) : ℝ) ≤ (B18.card : ℝ) + 1 := by exact_mod_cast hB18
  have hdivA := nat_div_le_real_0 N (p * p) hpp
  have hdivB := nat_div_ge_real_0 N (25 * (p * p)) (Nat.mul_pos (by decide) hpp)
  have heqA : (N : ℝ) / ((p * p : ℕ) : ℝ) = (N : ℝ) / (p : ℝ) ^ 2 := by push_cast; ring
  have heqB : (N : ℝ) / ((25 * (p * p) : ℕ) : ℝ) = (1 / 25 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2 := by push_cast; ring
  linarith [show (23 / 25 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2 = (N : ℝ) / (p : ℝ) ^ 2 - 2 * ((1 / 25 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2) by ring]

private lemma card_IsStar_mod4_psq_le_impl {N p r c : ℕ} (hp : p.Prime) (hp13 : 13 ≤ p) (hr : r < 4) (hc : c < p * p) :
    (((Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % 4 = r ∧ a % (p * p) = c)).card : ℝ) ≤
      (23 / 100 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2 + 5 := by
  let A := (Finset.Icc 1 N).filter (fun a => a % 4 = r ∧ a % (p * p) = c)
  let B7 := A.filter (fun a => a % 25 = 7)
  let B18 := A.filter (fun a => a % 25 = 18)
  let S := (Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % 4 = r ∧ a % (p * p) = c)
  have hdisj1 : Disjoint B7 B18 := Finset.disjoint_left.mpr fun a h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hdisj2 : Disjoint S (B7 ∪ B18) := Finset.disjoint_left.mpr fun a h1 h2 => by
    have hst := (Finset.mem_filter.mp h1).2.1
    rcases Finset.mem_union.mp h2 with h7 | h18
    · exact hst.1 (Finset.mem_filter.mp h7).2
    · exact hst.2 (Finset.mem_filter.mp h18).2
  have hsub : S ∪ (B7 ∪ B18) ⊆ A := fun a ha => by
    rcases Finset.mem_union.mp ha with hs | hu
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2.2⟩
    · rcases Finset.mem_union.mp hu with h7 | h18
      · exact (Finset.mem_filter.mp h7).1
      · exact (Finset.mem_filter.mp h18).1
  have hcard : S.card + B7.card + B18.card ≤ A.card := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1] at h1; omega
  have hcop4 : Nat.Coprime 4 (p * p) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_two]
    exact ((Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by
      rcases hp.eq_one_or_self_of_dvd 2 h with h1 | h2 <;> omega)).pow_left 2).pow_right 2
  have hcop25 : Nat.Coprime 25 (p * p) := by
    rw [show (25 : ℕ) = 5 ^ 2 by decide, ← pow_two]
    exact ((Nat.prime_five.coprime_iff_not_dvd.mpr (fun h => by
      rcases hp.eq_one_or_self_of_dvd 5 h with h1 | h5 <;> omega)).pow_left 2).pow_right 2
  have hcop100 : Nat.Coprime 100 (p * p) := (show (100 : ℕ) = 25 * 4 by decide) ▸ hcop25.mul_left hcop4
  have hA : A.card ≤ N / (4 * (p * p)) + 1 := card_Icc_mod_coprime_le (by decide) (Nat.mul_pos hp.pos hp.pos) hcop4
  let r7 := (Nat.chineseRemainder (by decide : Nat.Coprime 25 4) 7 r).val % 100
  let r18 := (Nat.chineseRemainder (by decide : Nat.Coprime 25 4) 18 r).val % 100
  have hB_ge : ∀ r25 < 25,
      N / (100 * (p * p)) ≤ (A.filter (fun a => a % 25 = r25)).card + 1 := by
    intro r25 hr25
    let x := Nat.chineseRemainder (by decide : Nat.Coprime 25 4) r25 r
    have hsubB : (Finset.Icc 1 N).filter (fun a => a % 100 = x.val % 100 ∧ a % (p * p) = c) ⊆
        A.filter (fun a => a % 25 = r25) := fun a ha => by
      have ⟨haI, h100, hpc⟩ := Finset.mem_filter.mp ha
      have hmod : a ≡ x.val [MOD 25 * 4] := h100
      have ⟨h25, h4⟩ := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 25 4)).mpr hmod
      have ha25 : a % 25 = r25 := by
        have := h25.trans x.property.1; change a % 25 = r25 % 25 at this; rwa [Nat.mod_eq_of_lt hr25] at this
      have ha4 : a % 4 = r := by
        have := h4.trans x.property.2; change a % 4 = r % 4 at this; rwa [Nat.mod_eq_of_lt hr] at this
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨haI, ha4, hpc⟩, ha25⟩
    have hpp : 0 < p * p := Nat.mul_pos hp.pos hp.pos
    have h1 := card_Icc_mod_coprime_ge (N := N) hcop100 (by decide) hpp (Nat.mod_lt x.val (by decide)) hc
    have h2 := Finset.card_le_card hsubB
    omega
  have hpp : 0 < p * p := Nat.mul_pos hp.pos hp.pos
  have hB7 := hB_ge 7 (by decide)
  have hB18 := hB_ge 18 (by decide)
  have hcardR : (S.card : ℝ) + (B7.card : ℝ) + (B18.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hcard
  have hAR : (A.card : ℝ) ≤ ((N / (4 * (p * p)) : ℕ) : ℝ) + 1 := by exact_mod_cast hA
  have hB7R : ((N / (100 * (p * p)) : ℕ) : ℝ) ≤ (B7.card : ℝ) + 1 := by exact_mod_cast hB7
  have hB18R : ((N / (100 * (p * p)) : ℕ) : ℝ) ≤ (B18.card : ℝ) + 1 := by exact_mod_cast hB18
  have hdivA := nat_div_le_real_0 N (4 * (p * p)) (Nat.mul_pos (by decide) hpp)
  have hdivB := nat_div_ge_real_0 N (100 * (p * p)) (Nat.mul_pos (by decide) hpp)
  have heqA : (N : ℝ) / ((4 * (p * p) : ℕ) : ℝ) = (1 / 4 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2 := by push_cast; ring
  have heqB : (N : ℝ) / ((100 * (p * p) : ℕ) : ℝ) = (1 / 100 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2 := by push_cast; ring
  linarith [show (23 / 100 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2 = (1 / 4 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2 - 2 * ((1 / 100 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2) by ring]

private lemma prime_chain_53 :
    ([53, 59, 61, 67] : List ℕ).IsChain (fun x y => ∀ q : ℕ, q.Prime → x < q → y ≤ q) := by
  have h1 : ∀ q : ℕ, q.Prime → 53 < q → 59 ≤ q := fun q hq hgt => by
    by_contra hlt; push Not at hlt; have : q ≤ 58 := by omega
    interval_cases q <;> exact absurd hq (by decide)
  have h2 : ∀ q : ℕ, q.Prime → 59 < q → 61 ≤ q := fun q hq hgt => by
    by_contra hlt; push Not at hlt; have : q ≤ 60 := by omega
    interval_cases q <;> exact absurd hq (by decide)
  have h3 : ∀ q : ℕ, q.Prime → 61 < q → 67 ≤ q := fun q hq hgt => by
    by_contra hlt; push Not at hlt; have : q ≤ 66 := by omega
    interval_cases q <;> exact absurd hq (by decide)
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  exact ⟨h1, h2, h3⟩

private lemma prime_chain_37 :
    ([37, 41, 43, 47, 53] : List ℕ).IsChain (fun x y => ∀ q : ℕ, q.Prime → x < q → y ≤ q) := by
  have h1 : ∀ q : ℕ, q.Prime → 37 < q → 41 ≤ q := fun q hq hgt => by
    by_contra hlt; push Not at hlt; have : q ≤ 40 := by omega
    interval_cases q <;> exact absurd hq (by decide)
  have h2 : ∀ q : ℕ, q.Prime → 41 < q → 43 ≤ q := fun q hq hgt => by
    by_contra hlt; push Not at hlt; have : q ≤ 42 := by omega
    interval_cases q <;> exact absurd hq (by decide)
  have h3 : ∀ q : ℕ, q.Prime → 43 < q → 47 ≤ q := fun q hq hgt => by
    by_contra hlt; push Not at hlt; have : q ≤ 46 := by omega
    interval_cases q <;> exact absurd hq (by decide)
  have h4 : ∀ q : ℕ, q.Prime → 47 < q → 53 ≤ q := fun q hq hgt => by
    by_contra hlt; push Not at hlt; have : q ≤ 52 := by omega
    interval_cases q <;> exact absurd hq (by decide)
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  exact ⟨h1, h2, h3, h4⟩

private lemma prime_chain_29 :
    ([29, 31, 37, 41, 43, 47] : List ℕ).IsChain (fun x y => ∀ q : ℕ, q.Prime → x < q → y ≤ q) := by
  have h1 : ∀ q : ℕ, q.Prime → 29 < q → 31 ≤ q := fun q hq hgt => by
    by_contra hlt; push Not at hlt; have : q ≤ 30 := by omega
    interval_cases q <;> exact absurd hq (by decide)
  have h2 : ∀ q : ℕ, q.Prime → 31 < q → 37 ≤ q := fun q hq hgt => by
    by_contra hlt; push Not at hlt; have : q ≤ 36 := by omega
    interval_cases q <;> exact absurd hq (by decide)
  have h3 : ∀ q : ℕ, q.Prime → 37 < q → 41 ≤ q := fun q hq hgt => by
    by_contra hlt; push Not at hlt; have : q ≤ 40 := by omega
    interval_cases q <;> exact absurd hq (by decide)
  have h4 : ∀ q : ℕ, q.Prime → 41 < q → 43 ≤ q := fun q hq hgt => by
    by_contra hlt; push Not at hlt; have : q ≤ 42 := by omega
    interval_cases q <;> exact absurd hq (by decide)
  have h5 : ∀ q : ℕ, q.Prime → 43 < q → 47 ≤ q := fun q hq hgt => by
    by_contra hlt; push Not at hlt; have : q ≤ 46 := by omega
    interval_cases q <;> exact absurd hq (by decide)
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  exact ⟨h1, h2, h3, h4, h5⟩

open scoped Classical

private lemma diag_large_120_impl {N : ℕ} (S : Finset ℕ) (hNlo : 5000000 < N)
    (hS : ∀ a ∈ S, a ∈ Icc 1 N ∧ (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧
      (∃ p, p.Prime ∧ N < 120 * p ∧ p * p ∣ a * a + 1) ∧
      (∀ q, q.Prime → 120 * q ≤ N → ¬ q * q ∣ a * a + 1)) :
    S.card ≤ 3744 := by
  have hbad_pr : ∀ q ∈ diagBadPrimes120, q.Prime ∧ q % 4 = 3 := by
    have hchk : diagBadPrimes120.all (fun q => decide (q.Prime ∧ q % 4 = 3)) = true := by decide +kernel
    intro q hq; exact of_decide_eq_true (List.all_eq_true.mp hchk q hq)
  let pOf (a : ℕ) : ℕ := if h : a ∈ S then Classical.choose (hS a h).2.2.1 else 0
  let dOf (a : ℕ) : ℕ := (a * a + 1) / (pOf a * pOf a)
  have hspec : ∀ a ∈ S, (pOf a).Prime ∧ N < 120 * pOf a ∧ pOf a * pOf a ∣ a * a + 1 ∧
      2 ≤ dOf a ∧ dOf a < 14400 ∧ Squarefree (dOf a) ∧ dOf a * (pOf a) ^ 2 = a * a + 1 := by
    intro a ha
    have hpa : (pOf a).Prime ∧ N < 120 * pOf a ∧ pOf a * pOf a ∣ a * a + 1 := by
      simp only [pOf, ha, ↓reduceDIte]; exact Classical.choose_spec (hS a ha).2.2.1
    have haI := Finset.mem_Icc.mp (hS a ha).1
    have hdiv := div_sqfree_and_bound (N := N) (K := 120) (b := a) (a := a) (p := pOf a)
      (by omega) haI.2 haI.2 hpa.2.1 hpa.2.2 (hS a ha).2.2.2
    dsimp only at hdiv
    have hd2 : 2 ≤ dOf a := by
      by_contra hlt; push Not at hlt
      dsimp only [dOf] at hlt ⊢
      have hd1 : (a * a + 1) / (pOf a * pOf a) = 1 := by omega
      have heq : (pOf a) ^ 2 = a * a + 1 := by have := hdiv.2.2.2; rw [hd1, one_mul] at this; exact this
      have : a < pOf a := by nlinarith
      have : a + 1 ≤ pOf a := by omega
      nlinarith
    have hd_lt : dOf a < 14400 := by
      by_contra hge; push Not at hge
      dsimp only [dOf] at hge ⊢
      have h14400 : (a * a + 1) / (pOf a * pOf a) = 14400 := by omega
      have hsq : Squarefree 14400 := h14400 ▸ hdiv.2.2.1
      have h2 := hsq 2 ⟨3600, by norm_num⟩
      rw [Nat.isUnit_iff] at h2; omega
    exact ⟨hpa.1, hpa.2.1, hpa.2.2, hd2, hd_lt, hdiv.2.2.1, hdiv.2.2.2⟩
  have hadm : ∀ a ∈ S, isDiagAdmissible120 (dOf a) = true := by
    intro a ha
    have ⟨hpr, hbig, _, hd2, hd_lt, hsqf, heq⟩ := hspec a ha
    unfold isDiagAdmissible120
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq]
    refine ⟨⟨⟨⟨hd2, hd_lt⟩, isSqfreeBool_of_sqfree hsqf⟩, ?_⟩, ?_⟩
    · have hp_odd : pOf a % 2 = 1 := Nat.odd_iff.mp (hpr.odd_of_ne_two (by omega))
      have hp2_4 : (pOf a) ^ 2 % 4 = 1 := by
        rw [show pOf a = 2 * (pOf a / 2) + 1 by omega]; ring_nf; omega
      have ha4 : (a * a + 1) % 4 = 1 ∨ (a * a + 1) % 4 = 2 := by
        have h1 : (a * a) % 4 = ((a % 4) * (a % 4)) % 4 := Nat.mul_mod a a 4
        have hlt4 : a % 4 < 4 := Nat.mod_lt a (by decide)
        interval_cases (a % 4) <;> omega
      have hmul : (dOf a * (pOf a) ^ 2) % 4 = ((dOf a % 4) * ((pOf a) ^ 2 % 4)) % 4 := Nat.mul_mod _ _ 4
      rw [heq, hp2_4, mul_one, Nat.mod_mod] at hmul; omega
    · intro q hq hmod0
      have ⟨hqpr, hq3⟩ := hbad_pr q hq
      have hqd : q ∣ dOf a := Nat.dvd_of_mod_eq_zero hmod0
      have hqa : q ∣ a * a + 1 := heq ▸ dvd_mul_of_dvd_left hqd _
      have : Fact q.Prime := ⟨hqpr⟩
      have hsq : IsSquare (-1 : ZMod q) := by
        refine ⟨(a : ZMod q), ?_⟩
        have h0 : ((a * a + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hqa
        push_cast at h0; linear_combination -h0
      exact (ZMod.exists_sq_eq_neg_one_iff (p := q)).mp hsq hq3
  let kOf (a : ℕ) : ℕ :=
    if h : a ∈ S then
      Classical.choose (diag_band_of_eq (by omega) (Finset.mem_Icc.mp (hS a h).1).2
        (hspec a h).2.2.2.1 (by simpa [pow_two] using (hspec a h).2.2.2.2.2.2) (hspec a h).2.1)
    else 0
  have hk_spec : ∀ a ∈ S, kOf a < diagBands120 (dOf a) ∧
      2 ^ (kOf a) * N < 120 * pOf a ∧ 120 * pOf a ≤ 2 ^ (kOf a + 1) * N := by
    intro a ha
    simp only [kOf, ha, ↓reduceDIte]
    exact Classical.choose_spec (diag_band_of_eq (by omega) (Finset.mem_Icc.mp (hS a ha).1).2
      (hspec a ha).2.2.2.1 (by simpa [pow_two] using (hspec a ha).2.2.2.2.2.2) (hspec a ha).2.1)
  have hcard_helper : ∀ (L : List ℕ), L.Nodup → (∀ a ∈ S, dOf a ∈ L) → S.card ≤ (L.map diagBands120).sum := by
    intro L hnd hmemL
    let Target := L.toFinset.sigma (fun d => Finset.range (diagBands120 d))
    have hinj : Set.InjOn (fun a => (⟨dOf a, kOf a⟩ : Sigma fun _ => ℕ)) (S : Set ℕ) := by
      intro x hx y hy heq_pair
      have hd_eq : dOf x = dOf y := congrArg Sigma.fst heq_pair
      have hk_eq : kOf x = kOf y := eq_of_heq (Sigma.mk.inj heq_pair).2
      have ⟨_, h1x, h2x⟩ := hk_spec x hx
      have ⟨_, h1y, h2y⟩ := hk_spec y hy
      rw [hk_eq] at h1x h2x
      have hpx_eq := (hspec x hx).2.2.2.2.2.2
      have hpy_eq := (hspec y hy).2.2.2.2.2.2
      have hpx2 : 2 ≤ pOf x := (hspec x hx).1.two_le
      have hpy2 : 2 ≤ pOf y := (hspec y hy).1.two_le
      have hp_eq : pOf x = pOf y := by
        rcases lt_trichotomy (pOf x) (pOf y) with hlt | heq | hgt
        · exfalso
          have hle : pOf y ≤ 2 * pOf x := by
            have h2y' : 120 * pOf y ≤ 2 * (2 ^ kOf y * N) := by rw [pow_succ', mul_assoc] at h2y; exact h2y
            omega
          exact diagonal_gap hpx2 hlt hle (by simpa [pow_two] using hpx_eq.symm)
            (by rw [hd_eq]; simpa [pow_two] using hpy_eq.symm)
        · exact heq
        · exfalso
          have hle : pOf x ≤ 2 * pOf y := by
            have h2x' : 120 * pOf x ≤ 2 * (2 ^ kOf y * N) := by rw [pow_succ', mul_assoc] at h2x; exact h2x
            omega
          exact diagonal_gap hpy2 hgt hle (by simpa [pow_two] using hpy_eq.symm)
            (by rw [← hd_eq]; simpa [pow_two] using hpx_eq.symm)
      rw [hd_eq, hp_eq] at hpx_eq
      have : x * x = y * y := by omega
      nlinarith
    have hmaps : Set.MapsTo (fun a => (⟨dOf a, kOf a⟩ : Sigma fun _ => ℕ)) (S : Set ℕ) (Target : Set (Sigma fun _ => ℕ)) := by
      intro a ha
      exact Finset.mem_sigma.mpr ⟨List.mem_toFinset.mpr (hmemL a ha), Finset.mem_range.mpr (hk_spec a ha).1⟩
    have hcard1 : S.card ≤ Target.card := Finset.card_le_card_of_injOn _ hmaps hinj
    have hTarget : Target.card = (L.map diagBands120).sum := by
      rw [Finset.card_sigma]; simp only [Finset.card_range]
      exact List.sum_toFinset diagBands120 hnd
    omega
  refine (hcard_helper ((List.range 14400).filter isDiagAdmissible120) ((List.nodup_range (n := 14400)).filter _) ?_).trans
    diag_weight_120_le
  intro a ha
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (hspec a ha).2.2.2.2.1, hadm a ha⟩

private lemma large_prime_qr_master
    {N K b N_hi prod0 mult_base key_extra bound : ℕ}
    (qs tailList D0 : List ℕ) (w : ℕ → ℕ)
    (hNlo : K * K ≤ N) (hN_hi : N ≤ N_hi) (hN_ne : b = N_hi → 25 ∣ b) (hb : b ∈ Icc 1 N)
    (hqs_pr : ∀ q ∈ qs, q.Prime) (hqs_nd : qs.Nodup)
    (hprod0_dvd : prod0 ∣ b) (hprod0_pos : 0 < prod0) (hprod0_no25 : ¬ 25 ∣ prod0) (hdisj : ∀ q ∈ qs, ¬ q ∣ prod0)
    (htail_pos : ∀ x ∈ tailList, 0 < x)
    (htail_ch : tailList.IsChain (fun x y => ∀ q : ℕ, q.Prime → x < q → y ≤ q))
    (htail_cover : ∀ q : ℕ, q.Prime → q ∣ b → ¬ q ∣ prod0 → q ∉ qs → ∀ hne : tailList ≠ [], tailList.head hne ≤ q)
    (htail_prod : N_hi < tailList.prod)
    (hD0_nd : D0.Nodup)
    (hmult : (if 4 ∣ b then 2 else 1) * key_extra * 2 ^ prod0.primeFactors.card ≤ mult_base)
    (hcheck : checkQRTree N_hi tailList w mult_base bound qs prod0 0 D0 = true)
    (S : Finset ℕ)
    (hS : ∀ a ∈ S, a ∈ Icc 1 N ∧ (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ b * a + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ b * a + 1))
    (hD_mem : ∀ a ∈ S, ∀ p : ℕ, p.Prime → N < K * p → p * p ∣ b * a + 1 →
      (b * a + 1) / (p * p) ∈ D0)
    (hfibre : ∀ d ∈ D0, ∀ (T : Finset ℕ) (p : ℕ → ℕ),
      (∀ a ∈ T, a ∈ S ∧ d * (p a) ^ 2 = b * a + 1 ∧ N < K * p a) →
      (∀ x ∈ T, ∀ y ∈ T, (b : ℤ) ∣ 2 * ((p y : ℤ) - (p x : ℤ))) →
      T.card ≤ key_extra * w d) :
    S.card ≤ bound := by
  have hb_pos : 0 < b := (Finset.mem_Icc.mp hb).1
  have hb_le : b ≤ N := (Finset.mem_Icc.mp hb).2
  have hb_le_hi : b ≤ N_hi := le_trans hb_le hN_hi
  let pOf (a : ℕ) : ℕ := if h : a ∈ S then Classical.choose (hS a h).2.1 else 0
  let dOf (a : ℕ) : ℕ := (b * a + 1) / (pOf a * pOf a)
  let D' := D0.filter (fun d => qs.all (fun q => !(decide (q ∣ b)) || isQRBool q d))
  have hd_in_D' : ∀ a ∈ S, dOf a ∈ D' := by
    intro a ha
    have hpa : (pOf a).Prime ∧ N < K * pOf a ∧ pOf a * pOf a ∣ b * a + 1 := by
      simp only [pOf, ha, ↓reduceDIte]; exact Classical.choose_spec (hS a ha).2.1
    have hdiv := div_sqfree_and_bound hNlo (Finset.mem_Icc.mp (hS a ha).1).2 hb_le hpa.2.1 hpa.2.2 (hS a ha).2.2
    refine List.mem_filter.mpr ⟨hD_mem a ha (pOf a) hpa.1 hpa.2.1 hpa.2.2, ?_⟩
    rw [List.all_eq_true]
    intro q hq
    by_cases hqb : q ∣ b
    · simp only [hqb, decide_true, Bool.not_true, Bool.false_or]
      exact isQRBool_of_eq (hqs_pr q hq) hqb hdiv.2.2.2
    · simp [hqb]
  have hS_sub : S ⊆ D'.toFinset.biUnion (fun d => S.filter (fun a => dOf a = d)) := fun a ha =>
    Finset.mem_biUnion.mpr ⟨dOf a, List.mem_toFinset.mpr (hd_in_D' a ha), Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
  let Keys := b.divisors.filter (fun g => Nat.gcd g (b / g) ∣ 2)
  have hkeys_le : Keys.card ≤ (if 4 ∣ b then 2 else 1) * 2 ^ b.primeFactors.card := by
    split_ifs with h4
    · exact count_unitary_keys b hb_pos
    · simpa using count_unitary_keys_not_four_dvd hb_pos h4
  have hSd_le : ∀ d ∈ D'.toFinset, (S.filter (fun a => dOf a = d)).card ≤ Keys.card * (key_extra * w d) := by
    intro d hd
    let Sd := S.filter (fun a => dOf a = d)
    by_cases hne : Sd.Nonempty
    · obtain ⟨a₀, ha₀⟩ := hne
      let r := pOf a₀
      have heq_all : ∀ a ∈ Sd, d * (pOf a) ^ 2 = b * a + 1 ∧ N < K * pOf a := fun a ha => by
        have ⟨haS, hda⟩ := Finset.mem_filter.mp ha
        have hpa : (pOf a).Prime ∧ N < K * pOf a ∧ pOf a * pOf a ∣ b * a + 1 := by
          simp only [pOf, haS, ↓reduceDIte]; exact Classical.choose_spec (hS a haS).2.1
        have hdiv := div_sqfree_and_bound hNlo (Finset.mem_Icc.mp (hS a haS).1).2 hb_le hpa.2.1 hpa.2.2 (hS a haS).2.2
        exact ⟨hda ▸ hdiv.2.2.2, hpa.2.1⟩
      have hr_eq : (d : ℤ) * (r : ℤ) ^ 2 = (b : ℤ) * (a₀ : ℤ) + 1 := by exact_mod_cast (heq_all a₀ ha₀).1
      let gOf (a : ℕ) : ℕ := Int.gcd (b : ℤ) ((pOf a : ℤ) - (r : ℤ))
      have hSd_sub : Sd ⊆ Keys.biUnion (fun g => Sd.filter (fun a => gOf a = g)) := fun a ha => by
        have ha_eq : (d : ℤ) * (pOf a : ℤ) ^ 2 = (b : ℤ) * (a : ℤ) + 1 := by exact_mod_cast (heq_all a ha).1
        have hg_dvd : gOf a ∣ b := by
          have : ((gOf a : ℕ) : ℤ) ∣ (b : ℤ) := Int.gcd_dvd_left ..
          exact_mod_cast this
        have hg_mem : gOf a ∈ Keys :=
          Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hg_dvd, hb_pos.ne'⟩, root_key_valid hb_pos hr_eq ha_eq⟩
        exact Finset.mem_biUnion.mpr ⟨gOf a, hg_mem, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
      have hdD0 : d ∈ D0 := (List.mem_filter.mp (List.mem_toFinset.mp hd)).1
      calc Sd.card
          ≤ (Keys.biUnion (fun g => Sd.filter (fun a => gOf a = g))).card := Finset.card_le_card hSd_sub
        _ ≤ ∑ g ∈ Keys, (Sd.filter (fun a => gOf a = g)).card := Finset.card_biUnion_le
        _ ≤ ∑ _g ∈ Keys, (key_extra * w d) := by
            apply Finset.sum_le_sum; intro g _
            apply hfibre d hdD0 (Sd.filter (fun a => gOf a = g)) pOf
            · intro a ha
              have haSd := (Finset.mem_filter.mp ha).1
              exact ⟨(Finset.mem_filter.mp haSd).1, (heq_all a haSd).1, (heq_all a haSd).2⟩
            · intro x hx y hy
              have hxSd := (Finset.mem_filter.mp hx).1; have hySd := (Finset.mem_filter.mp hy).1
              have hgx : gOf x = g := (Finset.mem_filter.mp hx).2; have hgy : gOf y = g := (Finset.mem_filter.mp hy).2
              have hxZ : (d : ℤ) * (pOf x : ℤ) ^ 2 = (b : ℤ) * (x : ℤ) + 1 := by exact_mod_cast (heq_all x hxSd).1
              have hyZ : (d : ℤ) * (pOf y : ℤ) ^ 2 = (b : ℤ) * (y : ℤ) + 1 := by exact_mod_cast (heq_all y hySd).1
              exact roots_in_class hr_eq hxZ hyZ (by change gOf x = gOf y; omega)
        _ = Keys.card * (key_extra * w d) := by simp
    · change Sd.card ≤ _; rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  let S_qs := (qs.filter (fun q => decide (q ∣ b))).toFinset
  let T_tail := b.primeFactors \ (prod0.primeFactors ∪ S_qs)
  have hSqs_sub : S_qs ⊆ b.primeFactors := fun q hq => by
    have ⟨hqm, hqb⟩ := List.mem_filter.mp (List.mem_toFinset.mp hq)
    exact Nat.mem_primeFactors.mpr ⟨hqs_pr q hqm, of_decide_eq_true hqb, hb_pos.ne'⟩
  have hprod0_sub : prod0.primeFactors ⊆ b.primeFactors := Nat.primeFactors_mono hprod0_dvd hb_pos.ne'
  have hdisj_pS : Disjoint prod0.primeFactors S_qs := Finset.disjoint_left.mpr fun q h1 h2 => by
    have hqd := (Nat.mem_primeFactors.mp h1).2.1
    have hqm := (List.mem_filter.mp (List.mem_toFinset.mp h2)).1
    exact hdisj q hqm hqd
  have hpf_card : b.primeFactors.card = prod0.primeFactors.card + S_qs.card + T_tail.card := by
    have hsub : prod0.primeFactors ∪ S_qs ⊆ b.primeFactors := Finset.union_subset hprod0_sub hSqs_sub
    have h1 : T_tail.card + (prod0.primeFactors ∪ S_qs).card = b.primeFactors.card :=
      Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_union_of_disjoint hdisj_pS] at h1; omega
  have hprod_Sqs_dvd : prod0 * (∏ q ∈ S_qs, q) ∣ b := by
    have hcop : Nat.Coprime prod0 (∏ q ∈ S_qs, q) :=
      Nat.Coprime.prod_right fun q hq =>
        ((hqs_pr q (List.mem_filter.mp (List.mem_toFinset.mp hq)).1).coprime_iff_not_dvd.mpr
          (hdisj q (List.mem_filter.mp (List.mem_toFinset.mp hq)).1)).symm
    have hS_dvd : (∏ q ∈ S_qs, q) ∣ b := Finset.prod_primes_dvd b
      (fun q hq => (hqs_pr q (List.mem_filter.mp (List.mem_toFinset.mp hq)).1).prime)
      (fun q hq => of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hq)).2)
    exact hcop.mul_dvd_of_dvd_of_dvd hprod0_dvd hS_dvd
  have hT_dvd : (∏ q ∈ T_tail, q) ∣ b := Finset.prod_primes_dvd b
    (fun q hq => (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hq).1).1.prime)
    (fun q hq => (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hq).1).2.1)
  have hcop_T : Nat.Coprime (prod0 * ∏ q ∈ S_qs, q) (∏ q ∈ T_tail, q) := by
    apply Nat.Coprime.prod_right; intro q hq
    have ⟨hqb, hqnot⟩ := Finset.mem_sdiff.mp hq
    have hqpr := (Nat.mem_primeFactors.mp hqb).1
    have hqn1 : ¬ q ∣ prod0 := fun hd => hqnot (Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hqpr, hd, hprod0_pos.ne'⟩))
    have hqn2 : q ∉ S_qs := fun hm => hqnot (Finset.mem_union_right _ hm)
    apply Nat.Coprime.mul_left
    · exact (hqpr.coprime_iff_not_dvd.mpr hqn1).symm
    · apply Nat.Coprime.prod_left; intro r hr
      have hrpr := hqs_pr r (List.mem_filter.mp (List.mem_toFinset.mp hr)).1
      exact (hrpr.coprime_iff_not_dvd.mpr fun hd => by
        rcases hqpr.eq_one_or_self_of_dvd r hd with h1 | heq
        · exact hrpr.ne_one h1
        · exact hqn2 (heq ▸ hr))
  have hall_dvd : (prod0 * ∏ q ∈ S_qs, q) * (∏ q ∈ T_tail, q) ∣ b :=
    hcop_T.mul_dvd_of_dvd_of_dvd hprod_Sqs_dvd hT_dvd
  have hprod_Sqs_pos : 0 < prod0 * ∏ q ∈ S_qs, q :=
    Nat.mul_pos hprod0_pos (Finset.prod_pos fun q hq => (hqs_pr q (List.mem_filter.mp (List.mem_toFinset.mp hq)).1).pos)
  have hT_le_rem : (∏ q ∈ T_tail, q) ≤ N_hi / (prod0 * ∏ q ∈ S_qs, q) := by
    apply (Nat.le_div_iff_mul_le hprod_Sqs_pos).mpr; rw [mul_comm]
    exact le_trans (Nat.le_of_dvd hb_pos hall_dvd) hb_le_hi
  have hrem_lt : N_hi / (prod0 * ∏ q ∈ S_qs, q) < tailList.prod :=
    lt_of_le_of_lt (Nat.div_le_self _ _) htail_prod
  have hT_card : T_tail.card ≤ maxTailOfList tailList (N_hi / (prod0 * ∏ q ∈ S_qs, q)) := by
    apply tail_card_le_maxTail tailList htail_pos htail_ch
    · intro q hq; exact (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hq).1).1
    · intro hne q hq
      have ⟨hqb, hqnot⟩ := Finset.mem_sdiff.mp hq
      have ⟨hqpr, hqd, _⟩ := Nat.mem_primeFactors.mp hqb
      have hqn1 : ¬ q ∣ prod0 := fun hd => hqnot (Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hqpr, hd, hprod0_pos.ne'⟩))
      have hqnqs : q ∉ qs := fun hm => hqnot (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hm, decide_eq_true hqd⟩)))
      exact htail_cover q hqpr hqd hqn1 hqnqs hne
    · exact hT_le_rem
    · exact hrem_lt
  have hqr := qrTree_sound N_hi tailList w mult_base bound b hb_pos hb_le_hi hN_ne qs prod0 0 D0
    hqs_pr hqs_nd hprod0_dvd hprod0_pos hprod0_no25 hdisj hcheck
  dsimp only at hqr; simp only [zero_add] at hqr
  have hD'_nd : D'.Nodup := hD0_nd.filter _
  have hsum_D' : ∑ d ∈ D'.toFinset, w d = (D'.map w).sum := List.sum_toFinset w hD'_nd
  calc S.card
      ≤ (D'.toFinset.biUnion (fun d => S.filter (fun a => dOf a = d))).card := Finset.card_le_card hS_sub
    _ ≤ ∑ d ∈ D'.toFinset, (S.filter (fun a => dOf a = d)).card := Finset.card_biUnion_le
    _ ≤ ∑ d ∈ D'.toFinset, Keys.card * (key_extra * w d) := Finset.sum_le_sum hSd_le
    _ = Keys.card * key_extra * (∑ d ∈ D'.toFinset, w d) := by
        rw [← Finset.mul_sum]; ring_nf; rw [← Finset.mul_sum]; ring
    _ = Keys.card * key_extra * (D'.map w).sum := by rw [hsum_D']
    _ ≤ mult_base * 2 ^ (S_qs.card + maxTailOfList tailList (N_hi / (prod0 * ∏ q ∈ S_qs, q))) * (D'.map w).sum := by
        apply Nat.mul_le_mul_right
        calc Keys.card * key_extra
            ≤ (if 4 ∣ b then 2 else 1) * 2 ^ b.primeFactors.card * key_extra := Nat.mul_le_mul_right _ hkeys_le
          _ = ((if 4 ∣ b then 2 else 1) * key_extra * 2 ^ prod0.primeFactors.card) * 2 ^ (S_qs.card + T_tail.card) := by
              rw [hpf_card, pow_add, pow_add]; ring
          _ ≤ mult_base * 2 ^ (S_qs.card + maxTailOfList tailList (N_hi / (prod0 * ∏ q ∈ S_qs, q))) :=
              Nat.mul_le_mul hmult (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hT_card _))
    _ ≤ bound := hqr

/-- Helper for `mod25` fibre bound (`card ≤ 2` per key via `p % 25 ≤ 12` tag). -/
private lemma fibre_mod25_le_two {N K b d : ℕ} (hb : 0 < b) (hK : K ≤ 48) (hd : 2 ≤ d) (h5 : ¬ 5 ∣ b)
    (T : Finset ℕ) (p : ℕ → ℕ)
    (hdom : ∀ a ∈ T, a ≤ N)
    (heq : ∀ a ∈ T, d * (p a) ^ 2 = b * a + 1)
    (hmod2 : ∀ a ∈ T, (b * a + 1) % 25 = 2)
    (hbig : ∀ a ∈ T, N < K * p a)
    (hdiv : ∀ x ∈ T, ∀ y ∈ T, (b : ℤ) ∣ 2 * ((p y : ℤ) - (p x : ℤ))) :
    T.card ≤ 2 := by
  let T1 := T.filter (fun a => p a % 25 ≤ 12)
  let T2 := T.filter (fun a => ¬ p a % 25 ≤ 12)
  have hpart : T1.card + T2.card = T.card := Finset.card_filter_add_card_filter_not _
  have hone : ∀ (U : Finset ℕ), U ⊆ T → (∀ x ∈ U, ∀ y ∈ U, (p x % 25 ≤ 12) = (p y % 25 ≤ 12)) → U.card ≤ 1 := by
    intro U hUT htag
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra hne
    have hpx_ne : p x ≠ p y := fun hp => by
      have h1 := heq x (hUT hx); have h2 := heq y (hUT hy); rw [hp] at h1
      have : b * x = b * y := by omega
      exact hne (Nat.eq_of_mul_eq_mul_left hb this)
    suffices ∀ u v, u ∈ U → v ∈ U → p u < p v → False by
      rcases lt_or_gt_of_ne hpx_ne with h | h
      · exact this x y hx hy h
      · exact this y x hy hx h
    intro u v hu hv hlt
    have hbuv : b ∣ 2 * (p v - p u) := by
      have hZ := hdiv u (hUT hu) v (hUT hv)
      have hsub : (2 : ℤ) * ((p v : ℤ) - (p u : ℤ)) = ((2 * (p v - p u) : ℕ) : ℤ) := by
        zify [hlt.le]
      rw [hsub] at hZ; exact Int.natCast_dvd_natCast.mp hZ
    have h25uv : 25 ∣ 2 * (p v - p u) := by
      have hmod := root_tag_mod25 (heq u (hUT hu) ▸ hmod2 u (hUT hu)) (heq v (hUT hv) ▸ hmod2 v (hUT hv)) (htag u hu v hv)
      have h25_sub : 25 ∣ p v - p u := Nat.dvd_of_mod_eq_zero (by change p u % 25 = p v % 25 at hmod; omega)
      exact dvd_mul_of_dvd_right h25_sub 2
    have hcop25b : Nat.Coprime 25 b := by
      rw [show (25 : ℕ) = 5 ^ 2 by decide]
      exact (Nat.prime_five.coprime_iff_not_dvd.mpr h5).pow_left 2
    have h25b : 25 * b ∣ 2 * (p v - p u) := hcop25b.mul_dvd_of_dvd_of_dvd h25uv hbuv
    have hmod_25b : 2 * p u ≡ 2 * p v [MOD 25 * b] := by
      obtain ⟨k, hk⟩ := h25b
      have hsub : 2 * p v = 2 * p u + 25 * b * k := by omega
      change (2 * p u) % (25 * b) = (2 * p v) % (25 * b)
      rw [hsub, Nat.add_mul_mod_self_left]
    exact fibre_spacing_mod25 hb hK hd (hdom v (hUT hv)) (heq u (hUT hu)) (heq v (hUT hv))
      (hbig u (hUT hu)) hlt hmod_25b
  have h1 := hone T1 (Finset.filter_subset _ _) (fun x hx y hy => by
    simp [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2])
  have h2 := hone T2 (Finset.filter_subset _ _) (fun x hx y hy => by
    simp [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2])
  omega

/-- Helper for `large_any_odd` fibre bound (`card ≤ 1 + K / (2 * d)`). -/
private lemma fibre_odd_le {N K b d : ℕ} (hN : 0 < N) (hb : 0 < b) (hd : 0 < d) (hodd : ¬ 2 ∣ b)
    (T : Finset ℕ) (p : ℕ → ℕ)
    (hdom : ∀ a ∈ T, a ≤ N) (heq : ∀ a ∈ T, d * (p a) ^ 2 = b * a + 1)
    (hbig : ∀ a ∈ T, N < K * p a) (hdiv : ∀ x ∈ T, ∀ y ∈ T, (b : ℤ) ∣ 2 * ((p y : ℤ) - (p x : ℤ))) :
    T.card ≤ 1 + K / (2 * d) := by
  have hw : K * b ≤ 2 * d * b * (1 + K / (2 * d)) := by
    have h1 : K < (K / (2 * d)) * (2 * d) + 2 * d := Nat.lt_div_mul_add (by omega)
    have h2 : K ≤ 2 * d * (1 + K / (2 * d)) := by nlinarith
    calc K * b ≤ 2 * d * (1 + K / (2 * d)) * b := Nat.mul_le_mul_right b h2
      _ = 2 * d * b * (1 + K / (2 * d)) := by ring
  refine fibre_card_le_general hN hb hd hb hw T p hdom heq hbig (fun x hx y hy hle => ?_)
  have hZ := hdiv x hx y hy
  have hsub : (2 : ℤ) * ((p y : ℤ) - (p x : ℤ)) = ((2 * (p y - p x) : ℕ) : ℤ) := by zify [hle]
  rw [hsub] at hZ
  have hN2 : b ∣ 2 * (p y - p x) := Int.natCast_dvd_natCast.mp hZ
  have hcop : Nat.Coprime b 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).symm
  exact hcop.dvd_of_dvd_mul_left hN2

/-- Helper for `large_any_even` fibre bound (`card ≤ 1 + K / d`). -/
private lemma fibre_even_le {N K b d : ℕ} (hN : 0 < N) (hb : 0 < b) (hd : 0 < d) (heven : 2 ∣ b)
    (T : Finset ℕ) (p : ℕ → ℕ)
    (hdom : ∀ a ∈ T, a ≤ N) (heq : ∀ a ∈ T, d * (p a) ^ 2 = b * a + 1)
    (hbig : ∀ a ∈ T, N < K * p a) (hdiv : ∀ x ∈ T, ∀ y ∈ T, (b : ℤ) ∣ 2 * ((p y : ℤ) - (p x : ℤ))) :
    T.card ≤ 1 + K / d := by
  have hb2_pos : 0 < b / 2 := by obtain ⟨k, rfl⟩ := heven; omega
  have hb_eq : 2 * (b / 2) = b := Nat.mul_div_cancel' heven
  have hw : K * b ≤ 2 * d * (b / 2) * (1 + K / d) := by
    have h1 : K < (K / d) * d + d := Nat.lt_div_mul_add hd
    have h2 : K ≤ d * (1 + K / d) := by nlinarith
    calc K * b ≤ d * (1 + K / d) * b := Nat.mul_le_mul_right b h2
      _ = d * (2 * (b / 2)) * (1 + K / d) := by rw [hb_eq]; ring
      _ = 2 * d * (b / 2) * (1 + K / d) := by ring
  refine fibre_card_le_general hN hb hd hb2_pos hw T p hdom heq hbig (fun x hx y hy hle => ?_)
  have hZ := hdiv x hx y hy
  have hsub : (2 : ℤ) * ((p y : ℤ) - (p x : ℤ)) = ((2 * (p y - p x) : ℕ) : ℤ) := by zify [hle]
  rw [hsub] at hZ
  have hN2 : 2 * (b / 2) ∣ 2 * (p y - p x) := by rw [hb_eq]; exact Int.natCast_dvd_natCast.mp hZ
  exact (Nat.mul_dvd_mul_iff_left (by decide)).mp hN2

private lemma D_sqf_40_nd : D_sqf_40.Nodup := (List.nodup_range (n := 1601)).filter _
private lemma D_sqf_48_nd : D_sqf_48.Nodup := (List.nodup_range (n := 2305)).filter _
private lemma D_mod25_40_nd : D_mod25_40.Nodup := (List.nodup_range (n := 1601)).filter _
private lemma D_mod25_48_nd : D_mod25_48.Nodup := (List.nodup_range (n := 2305)).filter _

private lemma mem_D_sqf_of_div {K d : ℕ} (hK : K = 40 ∨ K = 48) (hd1 : 1 ≤ d) (hdle : d ≤ K * K) (hsq : Squarefree d) :
    (K = 40 → d ∈ D_sqf_40) ∧ (K = 48 → d ∈ D_sqf_48) := by
  refine ⟨fun h40 => ?_, fun h48 => ?_⟩
  · subst h40; exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [hd1, isSqfreeBool_of_sqfree hsq]⟩
  · subst h48; exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [hd1, isSqfreeBool_of_sqfree hsq]⟩

private lemma mem_D_mod25_of_div {K d p : ℕ} (hK : K = 40 ∨ K = 48) (hd1 : 1 ≤ d) (hdle : d ≤ K * K)
    (hsq : Squarefree d) (hmod2 : (d * p ^ 2) % 25 = 2) :
    (K = 40 → d ∈ D_mod25_40) ∧ (K = 48 → d ∈ D_mod25_48) := by
  have hd5 := mod25_div_rem hmod2
  refine ⟨fun h40 => ?_, fun h48 => ?_⟩
  · subst h40; refine List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
    exact ⟨⟨hd1, hd5⟩, isSqfreeBool_of_sqfree hsq⟩
  · subst h48; refine List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
    exact ⟨⟨hd1, hd5⟩, isSqfreeBool_of_sqfree hsq⟩

private lemma prime_cover_helper {q bound : ℕ} (L : List ℕ) (hq : q.Prime) (hnot : q ∉ L)
    (hchk : ∀ n : Fin bound, n.val.Prime → n.val ∈ L) : bound ≤ q := by
  by_contra hlt; push Not at hlt
  exact hnot (hchk ⟨q, hlt⟩ hq)

private lemma large_mod25_cop_impl {N K b : ℕ} (S : Finset ℕ) (hNlo : 5000000 < N) (hNhi : N < 160000000)
    (hb : b ∈ Icc 1 N) (h2b : ¬ 2 ∣ b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b)
    (hS : ∀ a ∈ S, a ∈ Icc 1 N ∧ (a * b + 1) % 25 = 2 ∧
      (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ a * b + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)) :
    (N ≤ 10000000 → K = 40 → S.card ≤ 6528) ∧
    (N ≤ 40000000 → K = 40 → S.card ≤ 13024) ∧
    (K = 48 → S.card ≤ 37440) := by
  have hb_pos : 0 < b := (Finset.mem_Icc.mp hb).1
  have hb_le : b ≤ N := (Finset.mem_Icc.mp hb).2
  have h4b : ¬ 4 ∣ b := fun h => h2b (dvd_trans ⟨2, rfl⟩ h)
  have hS' : ∀ a ∈ S, a ∈ Icc 1 N ∧ (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ b * a + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ b * a + 1) := fun a ha => by
    have ⟨h1, _, h3, h4⟩ := hS a ha; simpa [mul_comm b a] using And.intro h1 (And.intro h3 h4)
  have hDmem_base : ∀ (K0 : ℕ), K = K0 → (K0 = 40 ∨ K0 = 48) →
      ∀ a ∈ S, ∀ p : ℕ, p.Prime → N < K * p → p * p ∣ b * a + 1 →
      1 ≤ (b * a + 1) / (p * p) ∧ (b * a + 1) / (p * p) ≤ K0 * K0 ∧
      Squarefree ((b * a + 1) / (p * p)) ∧ (((b * a + 1) / (p * p)) * p ^ 2) % 25 = 2 := by
    intro K0 hKeq hK4048 a ha p _ hbig hpd
    have hdiv := div_sqfree_and_bound (by rcases hK4048 with rfl | rfl <;> omega)
      (Finset.mem_Icc.mp (hS a ha).1).2 hb_le (hKeq ▸ hbig) hpd (by simpa [hKeq, mul_comm b a] using (hS a ha).2.2.2)
    exact ⟨hdiv.1, hdiv.2.1, hdiv.2.2.1, by rw [hdiv.2.2.2, mul_comm b a]; exact (hS a ha).2.1⟩
  have hfib_base : ∀ (K0 : ℕ), K = K0 → K0 ≤ 48 → ∀ d, (d % 5 = 2 ∨ d % 5 = 3) →
      ∀ (T : Finset ℕ) (p : ℕ → ℕ),
      (∀ a ∈ T, a ∈ S ∧ d * (p a) ^ 2 = b * a + 1 ∧ N < K * p a) →
      (∀ x ∈ T, ∀ y ∈ T, (b : ℤ) ∣ 2 * ((p y : ℤ) - (p x : ℤ))) → T.card ≤ 2 * 1 := by
    intro K0 hKeq hK48 d hd5 T p hT hdiv
    have hd2 : 2 ≤ d := by omega
    simpa using fibre_mod25_le_two hb_pos hK48 hd2 h5b T p
      (fun a ha => (Finset.mem_Icc.mp (hS a (hT a ha).1).1).2)
      (fun a ha => (hT a ha).2.1)
      (fun a ha => by rw [mul_comm b a]; exact (hS a (hT a ha).1).2.1)
      (fun a ha => hKeq ▸ (hT a ha).2.2) hdiv
  refine ⟨fun h10 hK => ?_, fun h40 hK => ?_, fun hK => ?_⟩
  · refine large_prime_qr_master (K := 40) (N_hi := 10000000) (prod0 := 1) (mult_base := 2) (key_extra := 2)
      [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] [53, 59, 61, 67] D_mod25_40 (fun _ => 1)
      (by omega) h10 (fun heq => by subst heq; exact ⟨400000, by norm_num⟩) hb
      (by decide) (by decide) (one_dvd b) (by decide) (by decide) (by decide)
      (by decide) prime_chain_53 (fun q hq hqb _ hnot _ => by
        have hchk : ∀ n : Fin 53, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ) := by decide +kernel
        exact prime_cover_helper _ hq (fun hm => by
          rcases List.mem_cons.mp hm with rfl | hm1
          · exact h2b hqb
          · rcases List.mem_cons.mp hm1 with rfl | hm2
            · exact h3b hqb
            · rcases List.mem_cons.mp hm2 with rfl | hr
              · exact h5b hqb
              · exact hnot hr) hchk)
      (by decide) D_mod25_40_nd (by simp [h4b]) cert_ib_cop_10M S (hK ▸ hS')
      (fun a ha p hp hbig hpd => by
        have h := hDmem_base 40 hK (Or.inl rfl) a ha p hp (hK ▸ hbig) hpd
        exact (mem_D_mod25_of_div (Or.inl rfl) h.1 h.2.1 h.2.2.1 h.2.2.2).1 rfl)
      (fun d hd T p hT hdiv => hfib_base 40 hK (by decide) d (by
        have := (List.mem_filter.mp hd).2; simp at this; exact this.1.2) T p
        (fun a ha => ⟨(hT a ha).1, (hT a ha).2.1, hK ▸ (hT a ha).2.2⟩) hdiv)
  · refine large_prime_qr_master (K := 40) (N_hi := 40000000) (prod0 := 1) (mult_base := 2) (key_extra := 2)
      [7, 11, 13, 17, 19, 23, 29, 31] [37, 41, 43, 47, 53] D_mod25_40 (fun _ => 1)
      (by omega) h40 (fun heq => by subst heq; exact ⟨1600000, by norm_num⟩) hb
      (by decide) (by decide) (one_dvd b) (by decide) (by decide) (by decide)
      (by decide) prime_chain_37 (fun q hq hqb _ hnot _ => by
        have hchk : ∀ n : Fin 37, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by decide +kernel
        exact prime_cover_helper _ hq (fun hm => by
          rcases List.mem_cons.mp hm with rfl | hm1
          · exact h2b hqb
          · rcases List.mem_cons.mp hm1 with rfl | hm2
            · exact h3b hqb
            · rcases List.mem_cons.mp hm2 with rfl | hr
              · exact h5b hqb
              · exact hnot hr) hchk)
      (by decide) D_mod25_40_nd (by simp [h4b]) cert_ib_cop_40M S (hK ▸ hS')
      (fun a ha p hp hbig hpd => by
        have h := hDmem_base 40 hK (Or.inl rfl) a ha p hp (hK ▸ hbig) hpd
        exact (mem_D_mod25_of_div (Or.inl rfl) h.1 h.2.1 h.2.2.1 h.2.2.2).1 rfl)
      (fun d hd T p hT hdiv => hfib_base 40 hK (by decide) d (by
        have := (List.mem_filter.mp hd).2; simp at this; exact this.1.2) T p
        (fun a ha => ⟨(hT a ha).1, (hT a ha).2.1, hK ▸ (hT a ha).2.2⟩) hdiv)
  · refine large_prime_qr_master (K := 48) (N_hi := 160000000) (prod0 := 1) (mult_base := 2) (key_extra := 2)
      [7, 11, 13, 17, 19, 23] [29, 31, 37, 41, 43, 47] D_mod25_48 (fun _ => 1)
      (by omega) hNhi.le (fun heq => by subst heq; exact ⟨6400000, by norm_num⟩) hb
      (by decide) (by decide) (one_dvd b) (by decide) (by decide) (by decide)
      (by decide) prime_chain_29 (fun q hq hqb _ hnot _ => by
        have hchk : ∀ n : Fin 29, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ) := by decide +kernel
        exact prime_cover_helper _ hq (fun hm => by
          rcases List.mem_cons.mp hm with rfl | hm1
          · exact h2b hqb
          · rcases List.mem_cons.mp hm1 with rfl | hm2
            · exact h3b hqb
            · rcases List.mem_cons.mp hm2 with rfl | hr
              · exact h5b hqb
              · exact hnot hr) hchk)
      (by decide) D_mod25_48_nd (by simp [h4b]) cert_ib_cop_160M S (hK ▸ hS')
      (fun a ha p hp hbig hpd => by
        have h := hDmem_base 48 hK (Or.inr rfl) a ha p hp (hK ▸ hbig) hpd
        exact (mem_D_mod25_of_div (Or.inr rfl) h.1 h.2.1 h.2.2.1 h.2.2.2).2 rfl)
      (fun d hd T p hT hdiv => hfib_base 48 hK (by decide) d (by
        have := (List.mem_filter.mp hd).2; simp at this; exact this.1.2) T p
        (fun a ha => ⟨(hT a ha).1, (hT a ha).2.1, hK ▸ (hT a ha).2.2⟩) hdiv)

private lemma large_mod25_even_impl {N K b : ℕ} (S : Finset ℕ) (hNlo : 5000000 < N) (hNhi : N < 160000000)
    (hb : b ∈ Icc 1 N) (h2b : 2 ∣ b) (h5b : ¬ 5 ∣ b)
    (hS : ∀ a ∈ S, a ∈ Icc 1 N ∧ (a * b + 1) % 25 = 2 ∧
      (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ a * b + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)) :
    (N ≤ 10000000 → K = 40 → S.card ≤ 8896) ∧
    (N ≤ 40000000 → K = 40 → S.card ≤ 17792) ∧
    (K = 48 → S.card ≤ 49920) := by
  have hb_pos : 0 < b := (Finset.mem_Icc.mp hb).1
  have hb_le : b ≤ N := (Finset.mem_Icc.mp hb).2
  have hS' : ∀ a ∈ S, a ∈ Icc 1 N ∧ (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ b * a + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ b * a + 1) := fun a ha => by
    have ⟨h1, _, h3, h4⟩ := hS a ha; simpa [mul_comm b a] using And.intro h1 (And.intro h3 h4)
  have hDmem_base : ∀ (K0 : ℕ), K = K0 → (K0 = 40 ∨ K0 = 48) →
      ∀ a ∈ S, ∀ p : ℕ, p.Prime → N < K * p → p * p ∣ b * a + 1 →
      1 ≤ (b * a + 1) / (p * p) ∧ (b * a + 1) / (p * p) ≤ K0 * K0 ∧
      Squarefree ((b * a + 1) / (p * p)) ∧ (((b * a + 1) / (p * p)) * p ^ 2) % 25 = 2 ∧
      ((b * a + 1) / (p * p)) % 2 = 1 ∧ (4 ∣ b → ((b * a + 1) / (p * p)) % 4 = 1) := by
    intro K0 hKeq hK4048 a ha p hp hbig hpd
    have hdiv := div_sqfree_and_bound (by rcases hK4048 with rfl | rfl <;> omega)
      (Finset.mem_Icc.mp (hS a ha).1).2 hb_le (hKeq ▸ hbig) hpd (by simpa [hKeq, mul_comm b a] using (hS a ha).2.2.2)
    have hqr2 := isQRBool_of_eq Nat.prime_two h2b hdiv.2.2.2
    simp only [isQRBool, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hqr2
    have hp2 : 2 < p := by subst hKeq; rcases hK4048 with rfl | rfl <;> omega
    exact ⟨hdiv.1, hdiv.2.1, hdiv.2.2.1, by rw [hdiv.2.2.2, mul_comm b a]; exact (hS a ha).2.1,
      hqr2, fun h4 => div_mod4_eq_one_of_four_dvd h4 hp hp2 hdiv.2.2.2⟩
  have hfib_base : ∀ (K0 : ℕ), K = K0 → K0 ≤ 48 → ∀ d, (d % 5 = 2 ∨ d % 5 = 3) →
      ∀ (T : Finset ℕ) (p : ℕ → ℕ),
      (∀ a ∈ T, a ∈ S ∧ d * (p a) ^ 2 = b * a + 1 ∧ N < K * p a) →
      (∀ x ∈ T, ∀ y ∈ T, (b : ℤ) ∣ 2 * ((p y : ℤ) - (p x : ℤ))) → T.card ≤ 2 * 1 := by
    intro K0 hKeq hK48 d hd5 T p hT hdiv
    simpa using fibre_mod25_le_two hb_pos hK48 (by omega) h5b T p
      (fun a ha => (Finset.mem_Icc.mp (hS a (hT a ha).1).1).2)
      (fun a ha => (hT a ha).2.1)
      (fun a ha => by rw [mul_comm b a]; exact (hS a (hT a ha).1).2.1)
      (fun a ha => hKeq ▸ (hT a ha).2.2) hdiv
  refine ⟨fun h10 hK => ?_, fun h40 hK => ?_, fun hK => ?_⟩
  · by_cases h4b : 4 ∣ b
    · refine large_prime_qr_master (K := 40) (N_hi := 10000000) (prod0 := 4) (mult_base := 8) (key_extra := 2)
        [3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] [53, 59, 61, 67]
        (D_mod25_40.filter (fun d => d % 4 == 1)) (fun _ => 1)
        (by omega) h10 (fun heq => by subst heq; exact ⟨400000, by norm_num⟩) hb
        (by decide) (by decide) h4b (by decide) (by decide) (by decide)
        (by decide) prime_chain_53 (fun q hq hqb hqn4 hnot _ => by
          have hchk : ∀ n : Fin 53, n.val.Prime → n.val ∈ ([2, 5, 3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ) := by decide +kernel
          exact prime_cover_helper _ hq (fun hm => by
            rcases List.mem_cons.mp hm with rfl | hm1
            · exact hqn4 (by decide)
            · rcases List.mem_cons.mp hm1 with rfl | hr
              · exact h5b hqb
              · exact hnot hr) hchk)
        (by decide) (D_mod25_40_nd.filter _) (by simp [h4b]) cert_ib_even4_10M S (hK ▸ hS')
        (fun a ha p hp hbig hpd => by
          have h := hDmem_base 40 hK (Or.inl rfl) a ha p hp (hK ▸ hbig) hpd
          exact List.mem_filter.mpr ⟨(mem_D_mod25_of_div (Or.inl rfl) h.1 h.2.1 h.2.2.1 h.2.2.2.1).1 rfl, by simp [h.2.2.2.2.2 h4b]⟩)
        (fun d hd T p hT hdiv => hfib_base 40 hK (by decide) d (by
          have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; exact this.1.2) T p
          (fun a ha => ⟨(hT a ha).1, (hT a ha).2.1, hK ▸ (hT a ha).2.2⟩) hdiv)
    · refine le_trans (large_prime_qr_master (K := 40) (N_hi := 10000000) (prod0 := 2) (mult_base := 4) (key_extra := 2)
        [3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] [53, 59, 61, 67]
        (D_mod25_40.filter (fun d => d % 2 == 1)) (fun _ => 1)
        (by omega) h10 (fun heq => by subst heq; exact ⟨400000, by norm_num⟩) hb
        (by decide) (by decide) h2b (by decide) (by decide) (by decide)
        (by decide) prime_chain_53 (fun q hq hqb hqn2 hnot _ => by
          have hchk : ∀ n : Fin 53, n.val.Prime → n.val ∈ ([2, 5, 3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ) := by decide +kernel
          exact prime_cover_helper _ hq (fun hm => by
            rcases List.mem_cons.mp hm with rfl | hm1
            · exact hqn2 (by decide)
            · rcases List.mem_cons.mp hm1 with rfl | hr
              · exact h5b hqb
              · exact hnot hr) hchk)
        (by decide) (D_mod25_40_nd.filter _) (by simp [h4b]) cert_ib_even2_10M S (hK ▸ hS')
        (fun a ha p hp hbig hpd => by
          have h := hDmem_base 40 hK (Or.inl rfl) a ha p hp (hK ▸ hbig) hpd
          exact List.mem_filter.mpr ⟨(mem_D_mod25_of_div (Or.inl rfl) h.1 h.2.1 h.2.2.1 h.2.2.2.1).1 rfl, by simp [h.2.2.2.2.1]⟩)
        (fun d hd T p hT hdiv => hfib_base 40 hK (by decide) d (by
          have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; exact this.1.2) T p
          (fun a ha => ⟨(hT a ha).1, (hT a ha).2.1, hK ▸ (hT a ha).2.2⟩) hdiv)) (by decide)
  · by_cases h4b : 4 ∣ b
    · refine large_prime_qr_master (K := 40) (N_hi := 40000000) (prod0 := 4) (mult_base := 8) (key_extra := 2)
        [3, 7, 11, 13, 17, 19, 23, 29, 31] [37, 41, 43, 47, 53]
        (D_mod25_40.filter (fun d => d % 4 == 1)) (fun _ => 1)
        (by omega) h40 (fun heq => by subst heq; exact ⟨1600000, by norm_num⟩) hb
        (by decide) (by decide) h4b (by decide) (by decide) (by decide)
        (by decide) prime_chain_37 (fun q hq hqb hqn4 hnot _ => by
          have hchk : ∀ n : Fin 37, n.val.Prime → n.val ∈ ([2, 5, 3, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by decide +kernel
          exact prime_cover_helper _ hq (fun hm => by
            rcases List.mem_cons.mp hm with rfl | hm1
            · exact hqn4 (by decide)
            · rcases List.mem_cons.mp hm1 with rfl | hr
              · exact h5b hqb
              · exact hnot hr) hchk)
        (by decide) (D_mod25_40_nd.filter _) (by simp [h4b]) cert_ib_even4_40M S (hK ▸ hS')
        (fun a ha p hp hbig hpd => by
          have h := hDmem_base 40 hK (Or.inl rfl) a ha p hp (hK ▸ hbig) hpd
          exact List.mem_filter.mpr ⟨(mem_D_mod25_of_div (Or.inl rfl) h.1 h.2.1 h.2.2.1 h.2.2.2.1).1 rfl, by simp [h.2.2.2.2.2 h4b]⟩)
        (fun d hd T p hT hdiv => hfib_base 40 hK (by decide) d (by
          have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; exact this.1.2) T p
          (fun a ha => ⟨(hT a ha).1, (hT a ha).2.1, hK ▸ (hT a ha).2.2⟩) hdiv)
    · refine le_trans (large_prime_qr_master (K := 40) (N_hi := 40000000) (prod0 := 2) (mult_base := 4) (key_extra := 2)
        [3, 7, 11, 13, 17, 19, 23, 29, 31] [37, 41, 43, 47, 53]
        (D_mod25_40.filter (fun d => d % 2 == 1)) (fun _ => 1)
        (by omega) h40 (fun heq => by subst heq; exact ⟨1600000, by norm_num⟩) hb
        (by decide) (by decide) h2b (by decide) (by decide) (by decide)
        (by decide) prime_chain_37 (fun q hq hqb hqn2 hnot _ => by
          have hchk : ∀ n : Fin 37, n.val.Prime → n.val ∈ ([2, 5, 3, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by decide +kernel
          exact prime_cover_helper _ hq (fun hm => by
            rcases List.mem_cons.mp hm with rfl | hm1
            · exact hqn2 (by decide)
            · rcases List.mem_cons.mp hm1 with rfl | hr
              · exact h5b hqb
              · exact hnot hr) hchk)
        (by decide) (D_mod25_40_nd.filter _) (by simp [h4b]) cert_ib_even2_40M S (hK ▸ hS')
        (fun a ha p hp hbig hpd => by
          have h := hDmem_base 40 hK (Or.inl rfl) a ha p hp (hK ▸ hbig) hpd
          exact List.mem_filter.mpr ⟨(mem_D_mod25_of_div (Or.inl rfl) h.1 h.2.1 h.2.2.1 h.2.2.2.1).1 rfl, by simp [h.2.2.2.2.1]⟩)
        (fun d hd T p hT hdiv => hfib_base 40 hK (by decide) d (by
          have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; exact this.1.2) T p
          (fun a ha => ⟨(hT a ha).1, (hT a ha).2.1, hK ▸ (hT a ha).2.2⟩) hdiv)) (by decide)
  · by_cases h4b : 4 ∣ b
    · refine le_trans (large_prime_qr_master (K := 48) (N_hi := 160000000) (prod0 := 4) (mult_base := 8) (key_extra := 2)
        [3, 7, 11, 13, 17, 19, 23] [29, 31, 37, 41, 43, 47]
        (D_mod25_48.filter (fun d => d % 4 == 1)) (fun _ => 1)
        (by omega) hNhi.le (fun heq => by subst heq; exact ⟨6400000, by norm_num⟩) hb
        (by decide) (by decide) h4b (by decide) (by decide) (by decide)
        (by decide) prime_chain_29 (fun q hq hqb hqn4 hnot _ => by
          have hchk : ∀ n : Fin 29, n.val.Prime → n.val ∈ ([2, 5, 3, 7, 11, 13, 17, 19, 23] : List ℕ) := by decide +kernel
          exact prime_cover_helper _ hq (fun hm => by
            rcases List.mem_cons.mp hm with rfl | hm1
            · exact hqn4 (by decide)
            · rcases List.mem_cons.mp hm1 with rfl | hr
              · exact h5b hqb
              · exact hnot hr) hchk)
        (by decide) (D_mod25_48_nd.filter _) (by simp [h4b]) cert_ib_even4_160M S (hK ▸ hS')
        (fun a ha p hp hbig hpd => by
          have h := hDmem_base 48 hK (Or.inr rfl) a ha p hp (hK ▸ hbig) hpd
          exact List.mem_filter.mpr ⟨(mem_D_mod25_of_div (Or.inr rfl) h.1 h.2.1 h.2.2.1 h.2.2.2.1).2 rfl, by simp [h.2.2.2.2.2 h4b]⟩)
        (fun d hd T p hT hdiv => hfib_base 48 hK (by decide) d (by
          have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; exact this.1.2) T p
          (fun a ha => ⟨(hT a ha).1, (hT a ha).2.1, hK ▸ (hT a ha).2.2⟩) hdiv)) (by decide)
    · refine large_prime_qr_master (K := 48) (N_hi := 160000000) (prod0 := 2) (mult_base := 4) (key_extra := 2)
        [3, 7, 11, 13, 17, 19, 23] [29, 31, 37, 41, 43, 47]
        (D_mod25_48.filter (fun d => d % 2 == 1)) (fun _ => 1)
        (by omega) hNhi.le (fun heq => by subst heq; exact ⟨6400000, by norm_num⟩) hb
        (by decide) (by decide) h2b (by decide) (by decide) (by decide)
        (by decide) prime_chain_29 (fun q hq hqb hqn2 hnot _ => by
          have hchk : ∀ n : Fin 29, n.val.Prime → n.val ∈ ([2, 5, 3, 7, 11, 13, 17, 19, 23] : List ℕ) := by decide +kernel
          exact prime_cover_helper _ hq (fun hm => by
            rcases List.mem_cons.mp hm with rfl | hm1
            · exact hqn2 (by decide)
            · rcases List.mem_cons.mp hm1 with rfl | hr
              · exact h5b hqb
              · exact hnot hr) hchk)
        (by decide) (D_mod25_48_nd.filter _) (by simp [h4b]) cert_ib_even2_160M S (hK ▸ hS')
        (fun a ha p hp hbig hpd => by
          have h := hDmem_base 48 hK (Or.inr rfl) a ha p hp (hK ▸ hbig) hpd
          exact List.mem_filter.mpr ⟨(mem_D_mod25_of_div (Or.inr rfl) h.1 h.2.1 h.2.2.1 h.2.2.2.1).2 rfl, by simp [h.2.2.2.2.1]⟩)
        (fun d hd T p hT hdiv => hfib_base 48 hK (by decide) d (by
          have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; exact this.1.2) T p
          (fun a ha => ⟨(hT a ha).1, (hT a ha).2.1, hK ▸ (hT a ha).2.2⟩) hdiv)

private lemma large_mod25_div3_impl {N K b : ℕ} (S : Finset ℕ) (hNlo : 5000000 < N) (hNhi : N < 160000000)
    (hb : b ∈ Icc 1 N) (h2b : ¬ 2 ∣ b) (h3b : 3 ∣ b) (h5b : ¬ 5 ∣ b)
    (hS : ∀ a ∈ S, a ∈ Icc 1 N ∧ (a * b + 1) % 25 = 2 ∧
      (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ a * b + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)) :
    (N ≤ 10000000 → K = 40 → S.card ≤ 4928) ∧
    (N ≤ 40000000 → K = 40 → S.card ≤ 10112) ∧
    (K = 48 → S.card ≤ 28288) := by
  have hb_pos : 0 < b := (Finset.mem_Icc.mp hb).1
  have hb_le : b ≤ N := (Finset.mem_Icc.mp hb).2
  have h4b : ¬ 4 ∣ b := fun h => h2b (dvd_trans ⟨2, rfl⟩ h)
  have hS' : ∀ a ∈ S, a ∈ Icc 1 N ∧ (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ b * a + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ b * a + 1) := fun a ha => by
    have ⟨h1, _, h3, h4⟩ := hS a ha; simpa [mul_comm b a] using And.intro h1 (And.intro h3 h4)
  have hDmem_base : ∀ (K0 : ℕ), K = K0 → (K0 = 40 ∨ K0 = 48) →
      ∀ a ∈ S, ∀ p : ℕ, p.Prime → N < K * p → p * p ∣ b * a + 1 →
      1 ≤ (b * a + 1) / (p * p) ∧ (b * a + 1) / (p * p) ≤ K0 * K0 ∧
      Squarefree ((b * a + 1) / (p * p)) ∧ (((b * a + 1) / (p * p)) * p ^ 2) % 25 = 2 ∧
      ((b * a + 1) / (p * p)) % 3 = 1 := by
    intro K0 hKeq hK4048 a ha p _ hbig hpd
    have hdiv := div_sqfree_and_bound (by rcases hK4048 with rfl | rfl <;> omega)
      (Finset.mem_Icc.mp (hS a ha).1).2 hb_le (hKeq ▸ hbig) hpd (by simpa [hKeq, mul_comm b a] using (hS a ha).2.2.2)
    have hqr3 := isQRBool_of_eq Nat.prime_three h3b hdiv.2.2.2
    have hqr3' : ((b * a + 1) / (p * p)) % 3 ≠ 0 ∧ (((b * a + 1) / (p * p)) % 3) ^ 1 % 3 = 1 := by
      simpa [isQRBool] using hqr3
    have hd3 : ((b * a + 1) / (p * p)) % 3 = 1 := by
      have h2 := hqr3'.2; rwa [pow_one, Nat.mod_mod] at h2
    exact ⟨hdiv.1, hdiv.2.1, hdiv.2.2.1, by rw [hdiv.2.2.2, mul_comm b a]; exact (hS a ha).2.1, hd3⟩
  have hfib_base : ∀ (K0 : ℕ), K = K0 → K0 ≤ 48 → ∀ d, (d % 5 = 2 ∨ d % 5 = 3) →
      ∀ (T : Finset ℕ) (p : ℕ → ℕ),
      (∀ a ∈ T, a ∈ S ∧ d * (p a) ^ 2 = b * a + 1 ∧ N < K * p a) →
      (∀ x ∈ T, ∀ y ∈ T, (b : ℤ) ∣ 2 * ((p y : ℤ) - (p x : ℤ))) → T.card ≤ 2 * 1 := by
    intro K0 hKeq hK48 d hd5 T p hT hdiv
    simpa using fibre_mod25_le_two hb_pos hK48 (by omega) h5b T p
      (fun a ha => (Finset.mem_Icc.mp (hS a (hT a ha).1).1).2)
      (fun a ha => (hT a ha).2.1)
      (fun a ha => by rw [mul_comm b a]; exact (hS a (hT a ha).1).2.1)
      (fun a ha => hKeq ▸ (hT a ha).2.2) hdiv
  refine ⟨fun h10 hK => ?_, fun h40 hK => ?_, fun hK => ?_⟩
  · refine large_prime_qr_master (K := 40) (N_hi := 10000000) (prod0 := 3) (mult_base := 4) (key_extra := 2)
      [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] [53, 59, 61, 67]
      (D_mod25_40.filter (fun d => d % 3 == 1)) (fun _ => 1)
      (by omega) h10 (fun heq => by subst heq; exact ⟨400000, by norm_num⟩) hb
      (by decide) (by decide) h3b (by decide) (by decide) (by decide)
      (by decide) prime_chain_53 (fun q hq hqb hqn3 hnot _ => by
        have hchk : ∀ n : Fin 53, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ) := by decide +kernel
        exact prime_cover_helper _ hq (fun hm => by
          rcases List.mem_cons.mp hm with rfl | hm1
          · exact h2b hqb
          · rcases List.mem_cons.mp hm1 with rfl | hm2
            · exact hqn3 (dvd_refl 3)
            · rcases List.mem_cons.mp hm2 with rfl | hr
              · exact h5b hqb
              · exact hnot hr) hchk)
      (by decide) (D_mod25_40_nd.filter _) (by simp [h4b]) cert_ib_div3_10M S (hK ▸ hS')
      (fun a ha p hp hbig hpd => by
        have h := hDmem_base 40 hK (Or.inl rfl) a ha p hp (hK ▸ hbig) hpd
        exact List.mem_filter.mpr ⟨(mem_D_mod25_of_div (Or.inl rfl) h.1 h.2.1 h.2.2.1 h.2.2.2.1).1 rfl, by simp [h.2.2.2.2]⟩)
      (fun d hd T p hT hdiv => hfib_base 40 hK (by decide) d (by
        have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; exact this.1.2) T p
        (fun a ha => ⟨(hT a ha).1, (hT a ha).2.1, hK ▸ (hT a ha).2.2⟩) hdiv)
  · refine large_prime_qr_master (K := 40) (N_hi := 40000000) (prod0 := 3) (mult_base := 4) (key_extra := 2)
      [7, 11, 13, 17, 19, 23, 29, 31] [37, 41, 43, 47, 53]
      (D_mod25_40.filter (fun d => d % 3 == 1)) (fun _ => 1)
      (by omega) h40 (fun heq => by subst heq; exact ⟨1600000, by norm_num⟩) hb
      (by decide) (by decide) h3b (by decide) (by decide) (by decide)
      (by decide) prime_chain_37 (fun q hq hqb hqn3 hnot _ => by
        have hchk : ∀ n : Fin 37, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by decide +kernel
        exact prime_cover_helper _ hq (fun hm => by
          rcases List.mem_cons.mp hm with rfl | hm1
          · exact h2b hqb
          · rcases List.mem_cons.mp hm1 with rfl | hm2
            · exact hqn3 (dvd_refl 3)
            · rcases List.mem_cons.mp hm2 with rfl | hr
              · exact h5b hqb
              · exact hnot hr) hchk)
      (by decide) (D_mod25_40_nd.filter _) (by simp [h4b]) cert_ib_div3_40M S (hK ▸ hS')
      (fun a ha p hp hbig hpd => by
        have h := hDmem_base 40 hK (Or.inl rfl) a ha p hp (hK ▸ hbig) hpd
        exact List.mem_filter.mpr ⟨(mem_D_mod25_of_div (Or.inl rfl) h.1 h.2.1 h.2.2.1 h.2.2.2.1).1 rfl, by simp [h.2.2.2.2]⟩)
      (fun d hd T p hT hdiv => hfib_base 40 hK (by decide) d (by
        have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; exact this.1.2) T p
        (fun a ha => ⟨(hT a ha).1, (hT a ha).2.1, hK ▸ (hT a ha).2.2⟩) hdiv)
  · refine large_prime_qr_master (K := 48) (N_hi := 160000000) (prod0 := 3) (mult_base := 4) (key_extra := 2)
      [7, 11, 13, 17, 19, 23] [29, 31, 37, 41, 43, 47]
      (D_mod25_48.filter (fun d => d % 3 == 1)) (fun _ => 1)
      (by omega) hNhi.le (fun heq => by subst heq; exact ⟨6400000, by norm_num⟩) hb
      (by decide) (by decide) h3b (by decide) (by decide) (by decide)
      (by decide) prime_chain_29 (fun q hq hqb hqn3 hnot _ => by
        have hchk : ∀ n : Fin 29, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ) := by decide +kernel
        exact prime_cover_helper _ hq (fun hm => by
          rcases List.mem_cons.mp hm with rfl | hm1
          · exact h2b hqb
          · rcases List.mem_cons.mp hm1 with rfl | hm2
            · exact hqn3 (dvd_refl 3)
            · rcases List.mem_cons.mp hm2 with rfl | hr
              · exact h5b hqb
              · exact hnot hr) hchk)
      (by decide) (D_mod25_48_nd.filter _) (by simp [h4b]) cert_ib_div3_160M S (hK ▸ hS')
      (fun a ha p hp hbig hpd => by
        have h := hDmem_base 48 hK (Or.inr rfl) a ha p hp (hK ▸ hbig) hpd
        exact List.mem_filter.mpr ⟨(mem_D_mod25_of_div (Or.inr rfl) h.1 h.2.1 h.2.2.1 h.2.2.2.1).2 rfl, by simp [h.2.2.2.2]⟩)
      (fun d hd T p hT hdiv => hfib_base 48 hK (by decide) d (by
        have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; exact this.1.2) T p
        (fun a ha => ⟨(hT a ha).1, (hT a ha).2.1, hK ▸ (hT a ha).2.2⟩) hdiv)

private lemma large_any_odd_impl {N K b : ℕ} (S : Finset ℕ) (hNlo : 5000000 < N) (hNhi : N < 160000000)
    (hb : b ∈ Icc 1 N) (h2b : ¬ 2 ∣ b)
    (hS : ∀ a ∈ S, a ∈ Icc 1 N ∧
      (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ a * b + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)) :
    (N ≤ 10000000 → K = 40 → S.card ≤ 8240) ∧
    (N ≤ 40000000 → K = 40 → S.card ≤ 16480) ∧
    (K = 48 → S.card ≤ 46944) := by
  have hb_pos : 0 < b := (Finset.mem_Icc.mp hb).1
  have hb_le : b ≤ N := (Finset.mem_Icc.mp hb).2
  have h4b : ¬ 4 ∣ b := fun h => h2b (dvd_trans ⟨2, rfl⟩ h)
  have hS' : ∀ a ∈ S, a ∈ Icc 1 N ∧ (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ b * a + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ b * a + 1) := fun a ha => by
    have ⟨h1, h3, h4⟩ := hS a ha; simpa [mul_comm b a] using And.intro h1 (And.intro h3 h4)
  refine ⟨fun h10 hK => ?_, fun h40 hK => ?_, fun hK => ?_⟩
  · refine large_prime_qr_master (K := 40) (N_hi := 10000000) (prod0 := 1) (mult_base := 1) (key_extra := 1)
      [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] [53, 59, 61, 67]
      D_sqf_40 (fun d => 1 + 40 / (2 * d))
      (by omega) h10 (fun heq => by subst heq; exact ⟨400000, by norm_num⟩) hb
      (by decide) (by decide) (one_dvd b) (by decide) (by decide) (by decide)
      (by decide) prime_chain_53 (fun q hq hqb _ hnot _ => by
        have hchk : ∀ n : Fin 53, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ) := by decide +kernel
        exact prime_cover_helper _ hq (fun hm => by
          rcases List.mem_cons.mp hm with rfl | hr
          · exact h2b hqb
          · exact hnot hr) hchk)
      (by decide) D_sqf_40_nd (by simp [h4b]) cert_gen_odd_10M S (hK ▸ hS')
      (fun a ha p _ hbig hpd => by
        have hdiv := div_sqfree_and_bound (K := 40) (by omega) (Finset.mem_Icc.mp (hS a ha).1).2 hb_le hbig hpd
          (by simpa [hK, mul_comm b a] using (hS a ha).2.2)
        exact (mem_D_sqf_of_div (Or.inl rfl) hdiv.1 hdiv.2.1 hdiv.2.2.1).1 rfl)
      (fun d hd T p hT hdiv => by
        have hd1 : 0 < d := by have := (List.mem_filter.mp hd).2; simp at this; omega
        simpa using fibre_odd_le (by omega) hb_pos hd1 h2b T p
          (fun a ha => (Finset.mem_Icc.mp (hS a (hT a ha).1).1).2)
          (fun a ha => (hT a ha).2.1) (fun a ha => (hT a ha).2.2) hdiv)
  · refine large_prime_qr_master (K := 40) (N_hi := 40000000) (prod0 := 1) (mult_base := 1) (key_extra := 1)
      [3, 5, 7, 11, 13, 17, 19, 23, 29, 31] [37, 41, 43, 47, 53]
      D_sqf_40 (fun d => 1 + 40 / (2 * d))
      (by omega) h40 (fun heq => by subst heq; exact ⟨1600000, by norm_num⟩) hb
      (by decide) (by decide) (one_dvd b) (by decide) (by decide) (by decide)
      (by decide) prime_chain_37 (fun q hq hqb _ hnot _ => by
        have hchk : ∀ n : Fin 37, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by decide +kernel
        exact prime_cover_helper _ hq (fun hm => by
          rcases List.mem_cons.mp hm with rfl | hr
          · exact h2b hqb
          · exact hnot hr) hchk)
      (by decide) D_sqf_40_nd (by simp [h4b]) cert_gen_odd_40M S (hK ▸ hS')
      (fun a ha p _ hbig hpd => by
        have hdiv := div_sqfree_and_bound (K := 40) (by omega) (Finset.mem_Icc.mp (hS a ha).1).2 hb_le hbig hpd
          (by simpa [hK, mul_comm b a] using (hS a ha).2.2)
        exact (mem_D_sqf_of_div (Or.inl rfl) hdiv.1 hdiv.2.1 hdiv.2.2.1).1 rfl)
      (fun d hd T p hT hdiv => by
        have hd1 : 0 < d := by have := (List.mem_filter.mp hd).2; simp at this; omega
        simpa using fibre_odd_le (by omega) hb_pos hd1 h2b T p
          (fun a ha => (Finset.mem_Icc.mp (hS a (hT a ha).1).1).2)
          (fun a ha => (hT a ha).2.1) (fun a ha => (hT a ha).2.2) hdiv)
  · refine large_prime_qr_master (K := 48) (N_hi := 160000000) (prod0 := 1) (mult_base := 1) (key_extra := 1)
      [3, 5, 7, 11, 13, 17, 19, 23] [29, 31, 37, 41, 43, 47]
      D_sqf_48 (fun d => 1 + 48 / (2 * d))
      (by omega) hNhi.le (fun heq => by subst heq; exact ⟨6400000, by norm_num⟩) hb
      (by decide) (by decide) (one_dvd b) (by decide) (by decide) (by decide)
      (by decide) prime_chain_29 (fun q hq hqb _ hnot _ => by
        have hchk : ∀ n : Fin 29, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ) := by decide +kernel
        exact prime_cover_helper _ hq (fun hm => by
          rcases List.mem_cons.mp hm with rfl | hr
          · exact h2b hqb
          · exact hnot hr) hchk)
      (by decide) D_sqf_48_nd (by simp [h4b]) cert_gen_odd_160M S (hK ▸ hS')
      (fun a ha p _ hbig hpd => by
        have hdiv := div_sqfree_and_bound (K := 48) (by omega) (Finset.mem_Icc.mp (hS a ha).1).2 hb_le hbig hpd
          (by simpa [hK, mul_comm b a] using (hS a ha).2.2)
        exact (mem_D_sqf_of_div (Or.inr rfl) hdiv.1 hdiv.2.1 hdiv.2.2.1).2 rfl)
      (fun d hd T p hT hdiv => by
        have hd1 : 0 < d := by have := (List.mem_filter.mp hd).2; simp at this; omega
        simpa using fibre_odd_le (by omega) hb_pos hd1 h2b T p
          (fun a ha => (Finset.mem_Icc.mp (hS a (hT a ha).1).1).2)
          (fun a ha => (hT a ha).2.1) (fun a ha => (hT a ha).2.2) hdiv)

private lemma large_any_even_impl {N K b : ℕ} (S : Finset ℕ) (hNlo : 5000000 < N) (hNhi : N < 160000000)
    (hb : b ∈ Icc 1 N) (h2b : 2 ∣ b)
    (hS : ∀ a ∈ S, a ∈ Icc 1 N ∧
      (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ a * b + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)) :
    (N ≤ 10000000 → K = 40 → S.card ≤ 12416) ∧
    (N ≤ 40000000 → K = 40 → S.card ≤ 24320) ∧
    (K = 48 → S.card ≤ 66496) := by
  have hb_pos : 0 < b := (Finset.mem_Icc.mp hb).1
  have hb_le : b ≤ N := (Finset.mem_Icc.mp hb).2
  have hS' : ∀ a ∈ S, a ∈ Icc 1 N ∧ (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ b * a + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ b * a + 1) := fun a ha => by
    have ⟨h1, h3, h4⟩ := hS a ha; simpa [mul_comm b a] using And.intro h1 (And.intro h3 h4)
  have hDmem_base : ∀ (K0 : ℕ), K = K0 → (K0 = 40 ∨ K0 = 48) →
      ∀ a ∈ S, ∀ p : ℕ, p.Prime → N < K * p → p * p ∣ b * a + 1 →
      1 ≤ (b * a + 1) / (p * p) ∧ (b * a + 1) / (p * p) ≤ K0 * K0 ∧
      Squarefree ((b * a + 1) / (p * p)) ∧
      ((b * a + 1) / (p * p)) % 2 = 1 ∧ (4 ∣ b → ((b * a + 1) / (p * p)) % 4 = 1) := by
    intro K0 hKeq hK4048 a ha p hp hbig hpd
    have hdiv := div_sqfree_and_bound (by rcases hK4048 with rfl | rfl <;> omega)
      (Finset.mem_Icc.mp (hS a ha).1).2 hb_le (hKeq ▸ hbig) hpd (by simpa [hKeq, mul_comm b a] using (hS a ha).2.2)
    have hqr2 := isQRBool_of_eq Nat.prime_two h2b hdiv.2.2.2
    simp only [isQRBool, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hqr2
    have hp2 : 2 < p := by subst hKeq; rcases hK4048 with rfl | rfl <;> omega
    exact ⟨hdiv.1, hdiv.2.1, hdiv.2.2.1, hqr2, fun h4 => div_mod4_eq_one_of_four_dvd h4 hp hp2 hdiv.2.2.2⟩
  refine ⟨fun h10 hK => ?_, fun h40 hK => ?_, fun hK => ?_⟩
  · by_cases h4b : 4 ∣ b
    · refine large_prime_qr_master (K := 40) (N_hi := 10000000) (prod0 := 4) (mult_base := 4) (key_extra := 1)
        [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] [53, 59, 61, 67]
        (D_sqf_40.filter (fun d => d % 4 == 1)) (fun d => 1 + 40 / d)
        (by omega) h10 (fun heq => by subst heq; exact ⟨400000, by norm_num⟩) hb
        (by decide) (by decide) h4b (by decide) (by decide) (by decide)
        (by decide) prime_chain_53 (fun q hq _ hqn4 hnot _ => by
          have hchk : ∀ n : Fin 53, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ) := by decide +kernel
          exact prime_cover_helper _ hq (fun hm => by
            rcases List.mem_cons.mp hm with rfl | hr
            · exact hqn4 (by decide)
            · exact hnot hr) hchk)
        (by decide) (D_sqf_40_nd.filter _) (by simp [h4b]) cert_gen_even4_10M S (hK ▸ hS')
        (fun a ha p hp hbig hpd => by
          have h := hDmem_base 40 hK (Or.inl rfl) a ha p hp (hK ▸ hbig) hpd
          exact List.mem_filter.mpr ⟨(mem_D_sqf_of_div (Or.inl rfl) h.1 h.2.1 h.2.2.1).1 rfl, by simp [h.2.2.2.2 h4b]⟩)
        (fun d hd T p hT hdiv => by
          have hd1 : 0 < d := by have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; omega
          simpa using fibre_even_le (by omega) hb_pos hd1 h2b T p
            (fun a ha => (Finset.mem_Icc.mp (hS a (hT a ha).1).1).2)
            (fun a ha => (hT a ha).2.1) (fun a ha => (hT a ha).2.2) hdiv)
    · refine le_trans (large_prime_qr_master (K := 40) (N_hi := 10000000) (prod0 := 2) (mult_base := 2) (key_extra := 1)
        [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] [53, 59, 61, 67]
        (D_sqf_40.filter (fun d => d % 2 == 1)) (fun d => 1 + 40 / d)
        (by omega) h10 (fun heq => by subst heq; exact ⟨400000, by norm_num⟩) hb
        (by decide) (by decide) h2b (by decide) (by decide) (by decide)
        (by decide) prime_chain_53 (fun q hq _ hqn2 hnot _ => by
          have hchk : ∀ n : Fin 53, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ) := by decide +kernel
          exact prime_cover_helper _ hq (fun hm => by
            rcases List.mem_cons.mp hm with rfl | hr
            · exact hqn2 (by decide)
            · exact hnot hr) hchk)
        (by decide) (D_sqf_40_nd.filter _) (by simp [h4b]) cert_gen_even2_10M S (hK ▸ hS')
        (fun a ha p hp hbig hpd => by
          have h := hDmem_base 40 hK (Or.inl rfl) a ha p hp (hK ▸ hbig) hpd
          exact List.mem_filter.mpr ⟨(mem_D_sqf_of_div (Or.inl rfl) h.1 h.2.1 h.2.2.1).1 rfl, by simp [h.2.2.2.1]⟩)
        (fun d hd T p hT hdiv => by
          have hd1 : 0 < d := by have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; omega
          simpa using fibre_even_le (by omega) hb_pos hd1 h2b T p
            (fun a ha => (Finset.mem_Icc.mp (hS a (hT a ha).1).1).2)
            (fun a ha => (hT a ha).2.1) (fun a ha => (hT a ha).2.2) hdiv)) (by decide)
  · by_cases h4b : 4 ∣ b
    · refine large_prime_qr_master (K := 40) (N_hi := 40000000) (prod0 := 4) (mult_base := 4) (key_extra := 1)
        [3, 5, 7, 11, 13, 17, 19, 23, 29, 31] [37, 41, 43, 47, 53]
        (D_sqf_40.filter (fun d => d % 4 == 1)) (fun d => 1 + 40 / d)
        (by omega) h40 (fun heq => by subst heq; exact ⟨1600000, by norm_num⟩) hb
        (by decide) (by decide) h4b (by decide) (by decide) (by decide)
        (by decide) prime_chain_37 (fun q hq _ hqn4 hnot _ => by
          have hchk : ∀ n : Fin 37, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by decide +kernel
          exact prime_cover_helper _ hq (fun hm => by
            rcases List.mem_cons.mp hm with rfl | hr
            · exact hqn4 (by decide)
            · exact hnot hr) hchk)
        (by decide) (D_sqf_40_nd.filter _) (by simp [h4b]) cert_gen_even4_40M S (hK ▸ hS')
        (fun a ha p hp hbig hpd => by
          have h := hDmem_base 40 hK (Or.inl rfl) a ha p hp (hK ▸ hbig) hpd
          exact List.mem_filter.mpr ⟨(mem_D_sqf_of_div (Or.inl rfl) h.1 h.2.1 h.2.2.1).1 rfl, by simp [h.2.2.2.2 h4b]⟩)
        (fun d hd T p hT hdiv => by
          have hd1 : 0 < d := by have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; omega
          simpa using fibre_even_le (by omega) hb_pos hd1 h2b T p
            (fun a ha => (Finset.mem_Icc.mp (hS a (hT a ha).1).1).2)
            (fun a ha => (hT a ha).2.1) (fun a ha => (hT a ha).2.2) hdiv)
    · refine le_trans (large_prime_qr_master (K := 40) (N_hi := 40000000) (prod0 := 2) (mult_base := 2) (key_extra := 1)
        [3, 5, 7, 11, 13, 17, 19, 23, 29, 31] [37, 41, 43, 47, 53]
        (D_sqf_40.filter (fun d => d % 2 == 1)) (fun d => 1 + 40 / d)
        (by omega) h40 (fun heq => by subst heq; exact ⟨1600000, by norm_num⟩) hb
        (by decide) (by decide) h2b (by decide) (by decide) (by decide)
        (by decide) prime_chain_37 (fun q hq _ hqn2 hnot _ => by
          have hchk : ∀ n : Fin 37, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by decide +kernel
          exact prime_cover_helper _ hq (fun hm => by
            rcases List.mem_cons.mp hm with rfl | hr
            · exact hqn2 (by decide)
            · exact hnot hr) hchk)
        (by decide) (D_sqf_40_nd.filter _) (by simp [h4b]) cert_gen_even2_40M S (hK ▸ hS')
        (fun a ha p hp hbig hpd => by
          have h := hDmem_base 40 hK (Or.inl rfl) a ha p hp (hK ▸ hbig) hpd
          exact List.mem_filter.mpr ⟨(mem_D_sqf_of_div (Or.inl rfl) h.1 h.2.1 h.2.2.1).1 rfl, by simp [h.2.2.2.1]⟩)
        (fun d hd T p hT hdiv => by
          have hd1 : 0 < d := by have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; omega
          simpa using fibre_even_le (by omega) hb_pos hd1 h2b T p
            (fun a ha => (Finset.mem_Icc.mp (hS a (hT a ha).1).1).2)
            (fun a ha => (hT a ha).2.1) (fun a ha => (hT a ha).2.2) hdiv)) (by decide)
  · by_cases h4b : 4 ∣ b
    · refine le_trans (large_prime_qr_master (K := 48) (N_hi := 160000000) (prod0 := 4) (mult_base := 4) (key_extra := 1)
        [3, 5, 7, 11, 13, 17, 19, 23] [29, 31, 37, 41, 43, 47]
        (D_sqf_48.filter (fun d => d % 4 == 1)) (fun d => 1 + 48 / d)
        (by omega) hNhi.le (fun heq => by subst heq; exact ⟨6400000, by norm_num⟩) hb
        (by decide) (by decide) h4b (by decide) (by decide) (by decide)
        (by decide) prime_chain_29 (fun q hq _ hqn4 hnot _ => by
          have hchk : ∀ n : Fin 29, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ) := by decide +kernel
          exact prime_cover_helper _ hq (fun hm => by
            rcases List.mem_cons.mp hm with rfl | hr
            · exact hqn4 (by decide)
            · exact hnot hr) hchk)
        (by decide) (D_sqf_48_nd.filter _) (by simp [h4b]) cert_gen_even4_160M S (hK ▸ hS')
        (fun a ha p hp hbig hpd => by
          have h := hDmem_base 48 hK (Or.inr rfl) a ha p hp (hK ▸ hbig) hpd
          exact List.mem_filter.mpr ⟨(mem_D_sqf_of_div (Or.inr rfl) h.1 h.2.1 h.2.2.1).2 rfl, by simp [h.2.2.2.2 h4b]⟩)
        (fun d hd T p hT hdiv => by
          have hd1 : 0 < d := by have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; omega
          simpa using fibre_even_le (by omega) hb_pos hd1 h2b T p
            (fun a ha => (Finset.mem_Icc.mp (hS a (hT a ha).1).1).2)
            (fun a ha => (hT a ha).2.1) (fun a ha => (hT a ha).2.2) hdiv)) (by decide)
    · refine large_prime_qr_master (K := 48) (N_hi := 160000000) (prod0 := 2) (mult_base := 2) (key_extra := 1)
        [3, 5, 7, 11, 13, 17, 19, 23] [29, 31, 37, 41, 43, 47]
        (D_sqf_48.filter (fun d => d % 2 == 1)) (fun d => 1 + 48 / d)
        (by omega) hNhi.le (fun heq => by subst heq; exact ⟨6400000, by norm_num⟩) hb
        (by decide) (by decide) h2b (by decide) (by decide) (by decide)
        (by decide) prime_chain_29 (fun q hq _ hqn2 hnot _ => by
          have hchk : ∀ n : Fin 29, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ) := by decide +kernel
          exact prime_cover_helper _ hq (fun hm => by
            rcases List.mem_cons.mp hm with rfl | hr
            · exact hqn2 (by decide)
            · exact hnot hr) hchk)
        (by decide) (D_sqf_48_nd.filter _) (by simp [h4b]) cert_gen_even2_160M S (hK ▸ hS')
        (fun a ha p hp hbig hpd => by
          have h := hDmem_base 48 hK (Or.inr rfl) a ha p hp (hK ▸ hbig) hpd
          exact List.mem_filter.mpr ⟨(mem_D_sqf_of_div (Or.inr rfl) h.1 h.2.1 h.2.2.1).2 rfl, by simp [h.2.2.2.1]⟩)
        (fun d hd T p hT hdiv => by
          have hd1 : 0 < d := by have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; omega
          simpa using fibre_even_le (by omega) hb_pos hd1 h2b T p
            (fun a ha => (Finset.mem_Icc.mp (hS a (hT a ha).1).1).2)
            (fun a ha => (hT a ha).2.1) (fun a ha => (hT a ha).2.2) hdiv)


structure VerifiedEngine where
  -- Section 1 (quarter-bit prime counting up to 32768)
  pi_32k : ∀ {X : ℕ}, 32768 ≤ X → 60 * (Nat.primesLE X).card ≤ 8 * X + 60 * 428
  pi_32k_mod4 : ∀ {X : ℕ}, 32768 ≤ X → 60 * ((Nat.primesLE X).filter (fun p => p % 4 = 1)).card + 60 * 1338 ≤ 8 * X
  pi_3162 : (Nat.primesLE 3162).card ≤ 446
  pi_4096 : (Nat.primesLE 4096).card ≤ 564
  pi_8192 : (Nat.primesLE 8192).card ≤ 1028
  pi_16384 : (Nat.primesLE 16384).card ≤ 1900
  pi4_4096 : ((Nat.primesLE 4096).filter (fun p => p % 4 = 1)).card ≤ 276
  pi4_8192 : ((Nat.primesLE 8192).filter (fun p => p % 4 = 1)).card ≤ 509
  pi4_16384 : ((Nat.primesLE 16384).filter (fun p => p % 4 = 1)).card ≤ 941
  pi4_32768 : ((Nat.primesLE 32768).filter (fun p => p % 4 = 1)).card ≤ 1746
  pi4_wheel60 : ∀ {X : ℕ}, 32768 ≤ X →
    ((Nat.primesLE X).filter (fun p => 32768 < p ∧ p % 4 = 1)).card ≤ 8 * ((X - 32768) / 60 + 1)
  -- Section 2 (modular, CRT, reciprocal sums)
  exists_prime_sq_dvd : ∀ {n : ℕ}, ¬ Squarefree n → ∃ p, p.Prime ∧ p * p ∣ n
  not_sq_dvd_of_dvd : ∀ {p a b : ℕ}, p.Prime → p ∣ b → ¬ p * p ∣ a * b + 1
  prime_sq_dvd_mul_add_one_iff : ∀ {p b : ℕ}, p.Prime → ¬ p ∣ b → ∃ c < p * p, ∀ a, p * p ∣ a * b + 1 ↔ a % (p * p) = c
  card_Icc_mod_le : ∀ (N m r : ℕ), ((Finset.Icc 1 N).filter (fun a => a % m = r)).card ≤ N / m + 1
  card_Icc_mod_le_one : ∀ {N m r : ℕ}, N < m → ((Finset.Icc 1 N).filter (fun a => a % m = r)).card ≤ 1
  card_Icc_mod_coprime_le : ∀ {N m₁ m₂ r₁ r₂ : ℕ}, Nat.Coprime m₁ m₂ →
    ((Finset.Icc 1 N).filter (fun a => a % m₁ = r₁ ∧ a % m₂ = r₂)).card ≤ N / (m₁ * m₂) + 1
  c7_lower : ∀ (N : ℕ), (N - 7) / 25 ≤ ((Finset.Icc 1 N).filter (fun a => a % 25 = 7)).card
  crt_237_union_le : ∀ (N r c₂ c₃ c₇ : ℕ), r < 25 → c₂ < 4 → c₃ < 9 → c₇ < 49 →
    ((Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ (a % 4 = c₂ ∨ a % 9 = c₃ ∨ a % 49 = c₇))).card ≤
      612 * (N / 44100 + 1)
  crt_23_union_le : ∀ (N r c₂ c₃ : ℕ), r < 25 → c₂ < 4 → c₃ < 9 →
    ((Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ (a % 4 = c₂ ∨ a % 9 = c₃))).card ≤
      12 * (N / 900 + 1)
  sum_ge11 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 11 ≤ p) → ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 317 / 10000
  sum_no25 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 5) → ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1632 / 10000
  sum_no35 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≠ 3 ∧ p ≠ 5) → ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 3021 / 10000
  sum_1m4_ge13 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p % 4 = 1 ∧ 13 ≤ p) → ∑ p ∈ P, (2 : ℝ) / (p : ℝ) ^ 2 ≤ 286 / 10000
  sum_1m4_ge29 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p % 4 = 1 ∧ 29 ≤ p) → ∑ p ∈ P, (2 : ℝ) / (p : ℝ) ^ 2 ≤ 98 / 10000
  sum_1m4_le400 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p % 4 = 1 ∧ 13 ≤ p ∧ p ≤ 400) → ∑ p ∈ P, (2 : ℝ) / (p : ℝ) ^ 2 ≤ 273 / 10000
  sum_1m4_37_400 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p % 4 = 1 ∧ 37 ≤ p ∧ p ≤ 400) → ∑ p ∈ P, (2 : ℝ) / (p : ℝ) ^ 2 ≤ 62 / 10000
  sum_1m4_gt400 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p % 4 = 1 ∧ 401 ≤ p) → ∑ p ∈ P, (2 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 792
  pi4_400 : ((Nat.primesLE 400).filter (fun p => p % 4 = 1 ∧ 13 ≤ p)).card ≤ 36
  pi4_37_400 : ((Nat.primesLE 400).filter (fun p => p % 4 = 1 ∧ 37 ≤ p)).card ≤ 33
  -- Section 3–5A (large-prime bounds from QR-tree certs + diagonal bounds)
  large_mod25_cop : ∀ {N K b : ℕ} (S : Finset ℕ), 5000000 < N → N < 160000000 →
    b ∈ Icc 1 N → ¬ 2 ∣ b → ¬ 3 ∣ b → ¬ 5 ∣ b →
    (∀ a ∈ S, a ∈ Icc 1 N ∧ (a * b + 1) % 25 = 2 ∧
      (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ a * b + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)) →
    (N ≤ 10000000 → K = 40 → S.card ≤ 6528) ∧
    (N ≤ 40000000 → K = 40 → S.card ≤ 13024) ∧
    (K = 48 → S.card ≤ 37440)
  large_mod25_even : ∀ {N K b : ℕ} (S : Finset ℕ), 5000000 < N → N < 160000000 →
    b ∈ Icc 1 N → 2 ∣ b → ¬ 5 ∣ b →
    (∀ a ∈ S, a ∈ Icc 1 N ∧ (a * b + 1) % 25 = 2 ∧
      (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ a * b + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)) →
    (N ≤ 10000000 → K = 40 → S.card ≤ 8896) ∧
    (N ≤ 40000000 → K = 40 → S.card ≤ 17792) ∧
    (K = 48 → S.card ≤ 49920)
  large_mod25_div3 : ∀ {N K b : ℕ} (S : Finset ℕ), 5000000 < N → N < 160000000 →
    b ∈ Icc 1 N → ¬ 2 ∣ b → 3 ∣ b → ¬ 5 ∣ b →
    (∀ a ∈ S, a ∈ Icc 1 N ∧ (a * b + 1) % 25 = 2 ∧
      (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ a * b + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)) →
    (N ≤ 10000000 → K = 40 → S.card ≤ 4928) ∧
    (N ≤ 40000000 → K = 40 → S.card ≤ 10112) ∧
    (K = 48 → S.card ≤ 28288)
  large_any_odd : ∀ {N K b : ℕ} (S : Finset ℕ), 5000000 < N → N < 160000000 →
    b ∈ Icc 1 N → ¬ 2 ∣ b →
    (∀ a ∈ S, a ∈ Icc 1 N ∧
      (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ a * b + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)) →
    (N ≤ 10000000 → K = 40 → S.card ≤ 8240) ∧
    (N ≤ 40000000 → K = 40 → S.card ≤ 16480) ∧
    (K = 48 → S.card ≤ 46944)
  large_any_even : ∀ {N K b : ℕ} (S : Finset ℕ), 5000000 < N → N < 160000000 →
    b ∈ Icc 1 N → 2 ∣ b →
    (∀ a ∈ S, a ∈ Icc 1 N ∧
      (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ a * b + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)) →
    (N ≤ 10000000 → K = 40 → S.card ≤ 12416) ∧
    (N ≤ 40000000 → K = 40 → S.card ≤ 24320) ∧
    (K = 48 → S.card ≤ 66496)
  diag_prime_mod4_ge13 : ∀ {a p : ℕ}, (a % 25 ≠ 7 ∧ a % 25 ≠ 18) → p.Prime → p * p ∣ a * a + 1 → p % 4 = 1 ∧ 13 ≤ p
  diag_two_roots : ∀ {p : ℕ}, p.Prime → p ≠ 2 → ∃ r₁ r₂ : ℕ, ∀ a, p * p ∣ a * a + 1 → a % (p * p) = r₁ ∨ a % (p * p) = r₂
  diag_single_root : ∀ {N p : ℕ}, p.Prime → p ≠ 2 → 2 * N < p * p → ((Finset.Icc 1 N).filter (fun a => p * p ∣ a * a + 1)).card ≤ 1
  card_IsStar_mod4_psq_le : ∀ {N p r c : ℕ}, p.Prime → 13 ≤ p → r < 4 → c < p * p →
    (((Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % 4 = r ∧ a % (p * p) = c)).card : ℝ) ≤
      (23 / 100 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2 + 5
  card_IsStar_psq_le : ∀ {N p c : ℕ}, p.Prime → 13 ≤ p → c < p * p →
    (((Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % (p * p) = c)).card : ℝ) ≤
      (23 / 25 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2 + 5
  diag_large_120 : ∀ {N : ℕ} (S : Finset ℕ), 5000000 < N →
    (∀ a ∈ S, a ∈ Icc 1 N ∧ (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧
      (∃ p, p.Prime ∧ N < 120 * p ∧ p * p ∣ a * a + 1) ∧
      (∀ q, q.Prime → 120 * q ≤ N → ¬ q * q ∣ a * a + 1)) →
    S.card ≤ 3744

open scoped Classical

private lemma nat_div_le_real (a b : ℕ) (hb : 0 < b) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

/-- Helper: split any `S ⊆ Icc 1 N` of non-squarefree `a*b+1` into `p ∈ Q` (`K*p ≤ N`) and `S_large`. -/
private lemma split_by_small_primes (E : VerifiedEngine) {N K b : ℕ} (hK : 0 < K) (S : Finset ℕ)
    (hS : ∀ a ∈ S, a ∈ Icc 1 N ∧ ¬ Squarefree (a * b + 1))
    (P_ok : ℕ → Prop) [DecidablePred P_ok]
    (hPok : ∀ a ∈ S, ∀ p, p.Prime → p * p ∣ a * b + 1 → P_ok p) :
    let Q := (Nat.primesLE (N / K)).filter (fun p => ¬ p ∣ b ∧ P_ok p)
    let S_large := S.filter (fun a => ∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)
    S.card ≤ (∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * b + 1)).card) + S_large.card ∧
    (∀ a ∈ S_large, a ∈ Icc 1 N ∧
      (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ a * b + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)) := by
  intro Q S_large
  have hsub : S ⊆ (Q.biUnion (fun p => S.filter (fun a => p * p ∣ a * b + 1))) ∪ S_large := by
    intro a ha
    by_cases hsm : ∃ q, q.Prime ∧ K * q ≤ N ∧ q * q ∣ a * b + 1
    · obtain ⟨q, hq, hKq, hqd⟩ := hsm
      apply Finset.mem_union_left
      refine Finset.mem_biUnion.mpr ⟨q, ?_, Finset.mem_filter.mpr ⟨ha, hqd⟩⟩
      have hqle : q ≤ N / K := (Nat.le_div_iff_mul_le hK).mpr (by rw [mul_comm]; exact hKq)
      have hqnb : ¬ q ∣ b := fun hqb => E.not_sq_dvd_of_dvd hq hqb hqd
      exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hqle, hq⟩, hqnb, hPok a ha q hq hqd⟩
    · push Not at hsm
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, hsm⟩)
  have hcard : S.card ≤ (∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * b + 1)).card) + S_large.card :=
    calc S.card ≤ ((Q.biUnion (fun p => S.filter (fun a => p * p ∣ a * b + 1))) ∪ S_large).card := Finset.card_le_card hsub
      _ ≤ (Q.biUnion (fun p => S.filter (fun a => p * p ∣ a * b + 1))).card + S_large.card := Finset.card_union_le _ _
      _ ≤ (∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * b + 1)).card) + S_large.card := Nat.add_le_add_right Finset.card_biUnion_le _
  refine ⟨hcard, fun a ha => ?_⟩
  have ⟨haS, hno⟩ := Finset.mem_filter.mp ha
  have ⟨haI, hnsq⟩ := hS a haS
  obtain ⟨p, hp, hpd⟩ := E.exists_prime_sq_dvd hnsq
  have hbig : N < K * p := by
    by_contra hle; push Not at hle
    exact hno p hp hle hpd
  exact ⟨haI, ⟨p, hp, hbig, hpd⟩, hno⟩

/-- Helper: bound `∑ p ∈ Q, ((Icc 1 N).filter (a % 25 = r ∧ p^2 ∣ a*b+1)).card` using `sum_inv_sq`. -/
private lemma sum_Q_mod25_le (E : VerifiedEngine) {N b r : ℕ} {S_bound : ℝ} (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 5 ∧ ¬ p ∣ b)
    (hsum : ∑ p ∈ Q, (1 : ℝ) / (p : ℝ) ^ 2 ≤ S_bound) :
    ((∑ p ∈ Q, ((Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ p * p ∣ a * b + 1)).card : ℕ) : ℝ) ≤
      (N : ℝ) / 25 * S_bound + (Q.card : ℝ) := by
  rw [Nat.cast_sum]
  have hterm : ∀ p ∈ Q,
      (((Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ p * p ∣ a * b + 1)).card : ℝ) ≤
        (N : ℝ) / 25 * ((1 : ℝ) / (p : ℝ) ^ 2) + 1 := by
    intro p hp
    have ⟨hpr, hne5, hnb⟩ := hQ p hp
    obtain ⟨c, _, hc⟩ := E.prime_sq_dvd_mul_add_one_iff hpr hnb
    have hcop : Nat.Coprime 25 (p * p) := by
      rw [show (25 : ℕ) = 5 ^ 2 by decide, ← pow_two]
      exact ((Nat.prime_five.coprime_iff_not_dvd.mpr (fun h => by
        rcases hpr.eq_one_or_self_of_dvd 5 h with h1 | h2 <;> omega)).pow_left 2).pow_right 2
    have hfilt : (Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ p * p ∣ a * b + 1) =
        (Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ a % (p * p) = c) := by
      ext a; simp [hc]
    rw [hfilt]
    have hle := E.card_Icc_mod_coprime_le (N := N) (r₁ := r) (r₂ := c) hcop
    have hleR : (((Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ a % (p * p) = c)).card : ℝ) ≤
        ((N / (25 * (p * p)) : ℕ) : ℝ) + 1 := by exact_mod_cast hle
    have hdiv := nat_div_le_real N (25 * (p * p)) (Nat.mul_pos (by decide) (Nat.mul_pos hpr.pos hpr.pos))
    have heq : (N : ℝ) / ((25 * (p * p) : ℕ) : ℝ) = (N : ℝ) / 25 * ((1 : ℝ) / (p : ℝ) ^ 2) := by
      push_cast; ring
    linarith
  calc ∑ p ∈ Q, (((Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ p * p ∣ a * b + 1)).card : ℝ)
      ≤ ∑ p ∈ Q, ((N : ℝ) / 25 * ((1 : ℝ) / (p : ℝ) ^ 2) + 1) := Finset.sum_le_sum hterm
    _ = (N : ℝ) / 25 * (∑ p ∈ Q, (1 : ℝ) / (p : ℝ) ^ 2) + (Q.card : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
    _ ≤ (N : ℝ) / 25 * S_bound + (Q.card : ℝ) := by
        have hNnn : (0 : ℝ) ≤ (N : ℝ) / 25 := by positivity
        nlinarith

/-- Helper: `pi_32k` gives `(Nat.primesLE (N / K)).card ≤ (2 / 15) * (N / K) + 428` as a real inequality. -/
private lemma pi_NK_real (E : VerifiedEngine) {N K : ℕ} (hK : 0 < K) (h32 : 32768 ≤ N / K) :
    ((Nat.primesLE (N / K)).card : ℝ) ≤ (2 / 15 : ℝ) * ((N : ℝ) / (K : ℝ)) + 428 := by
  have h1 := E.pi_32k h32
  have h1R : (60 : ℝ) * ((Nat.primesLE (N / K)).card : ℝ) ≤ 8 * ((N / K : ℕ) : ℝ) + 60 * 428 := by exact_mod_cast h1
  have hdiv := nat_div_le_real N K hK
  linarith

/-- Case Ib `one_class`: for `5000000 < N < 160000000`, `b ∈ Icc 1 N`, `¬ 5 ∣ b`, `r < 25`,
`(r * b + 1) % 25 = 2`, we have `2 * ((Icc 1 N).filter (a % 25 = r ∧ ¬ Squarefree (a * b + 1))).card ≤ (N - 7) / 25`. -/
private lemma one_class_caseIb (E : VerifiedEngine) {N b r : ℕ} (hNlo : 5000000 < N) (hNhi : N < 160000000)
    (hb : b ∈ Icc 1 N) (h5 : ¬ 5 ∣ b) (hr : r < 25) (hprod : (r * b + 1) % 25 = 2) :
    2 * ((Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ ¬ Squarefree (a * b + 1))).card ≤ (N - 7) / 25 := by
  let S := (Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ ¬ Squarefree (a * b + 1))
  change 2 * S.card ≤ (N - 7) / 25
  have hmod2 : ∀ a ∈ S, (a * b + 1) % 25 = 2 := by
    intro a ha
    have har : a % 25 = r := (Finset.mem_filter.mp ha).2.1
    have h1 : (a * b + 1) % 25 = ((a % 25) * (b % 25) + 1) % 25 := by
      rw [Nat.add_mod, Nat.mul_mod]; simp [Nat.add_mod]
    have h2 : (r * b + 1) % 25 = (r * (b % 25) + 1) % 25 := by
      rw [Nat.add_mod, Nat.mul_mod]; simp [Nat.add_mod, Nat.mod_eq_of_lt hr]
    rw [h1, har, ← h2, hprod]
  have hno5 : ∀ a ∈ S, ∀ p, p.Prime → p * p ∣ a * b + 1 → p ≠ 5 := by
    intro a ha p _ hd h5'
    subst h5'
    have := Nat.mod_eq_zero_of_dvd hd
    have := hmod2 a ha
    omega
  suffices hR : (S.card : ℝ) ≤ (N : ℝ) / 50 - 2 by
    have hN7 : ((N : ℝ) - 32) / 25 ≤ (((N - 7) / 25 : ℕ) : ℝ) := by
      have h1 : N - 7 < ((N - 7) / 25) * 25 + 25 := Nat.lt_div_mul_add (by decide)
      have h2 : (N : ℝ) - 7 ≤ ((((N - 7) / 25) * 25 + 25 : ℕ) : ℝ) := by
        have : N - 7 ≤ ((N - 7) / 25) * 25 + 25 := h1.le
        have hcast : ((N - 7 : ℕ) : ℝ) ≤ (((N - 7) / 25 * 25 + 25 : ℕ) : ℝ) := by exact_mod_cast this
        rw [Nat.cast_sub (by omega)] at hcast; simpa using hcast
      push_cast at h2; linarith
    have hgoalR : (2 * S.card : ℝ) ≤ (((N - 7) / 25 : ℕ) : ℝ) := by linarith
    exact_mod_cast hgoalR
  have hK_bound : ∀ K : ℕ, (K = 40 ∧ N ≤ 40000000 ∨ K = 48 ∧ 40000000 < N) → (S.card : ℝ) ≤ (N : ℝ) / 50 - 2 := by
    intro K hKspec
    have hKpos : 0 < K := by rcases hKspec with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    have h32 : 32768 ≤ N / K := by rcases hKspec with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    have hpi := pi_NK_real E hKpos h32
    by_cases h2b : 2 ∣ b
    · -- Branch 1: 2 ∣ b
      have hsplit := split_by_small_primes E (K := K) hKpos S
        (fun a ha => ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.2⟩)
        (fun p => p ≠ 2 ∧ p ≠ 5)
        (fun a ha p hp hd => ⟨fun h2 => E.not_sq_dvd_of_dvd (h2 ▸ hp) h2b (h2 ▸ hd), hno5 a ha p hp hd⟩)
      let Q := (Nat.primesLE (N / K)).filter (fun p => ¬ p ∣ b ∧ p ≠ 2 ∧ p ≠ 5)
      let S_large := S.filter (fun a => ∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)
      have hsumQ : ((∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) ≤
          (N : ℝ) / 25 * (1632 / 10000 : ℝ) + (Q.card : ℝ) := by
        have hle_sum : ∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * b + 1)).card ≤
            ∑ p ∈ Q, ((Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ p * p ∣ a * b + 1)).card :=
          Finset.sum_le_sum fun p _ => Finset.card_le_card fun a ha => by
            have ⟨haS, hpd⟩ := Finset.mem_filter.mp ha
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp haS).1, (Finset.mem_filter.mp haS).2.1, hpd⟩
        have hleR : ((∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) ≤
            ((∑ p ∈ Q, ((Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ p * p ∣ a * b + 1)).card : ℕ) : ℝ) := by
          exact_mod_cast hle_sum
        refine hleR.trans (sum_Q_mod25_le E Q ?_ (E.sum_no25 Q ?_))
        · intro p hp
          have ⟨hm, hnb, h2, h5'⟩ := Finset.mem_filter.mp hp
          exact ⟨(Nat.mem_primesLE.mp hm).2, h5', hnb⟩
        · intro p hp
          have ⟨hm, _, h2, h5'⟩ := Finset.mem_filter.mp hp
          exact ⟨(Nat.mem_primesLE.mp hm).2, h2, h5'⟩
      have hQle : (Q.card : ℝ) ≤ ((Nat.primesLE (N / K)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      have hSL := E.large_mod25_even (K := K) S_large hNlo hNhi hb h2b h5 (fun a ha => by
        have ⟨haI, hex, hno⟩ := hsplit.2 a ha
        exact ⟨haI, hmod2 a (Finset.mem_filter.mp ha).1, hex, hno⟩)
      have hScardR : (S.card : ℝ) ≤ ((∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) + (S_large.card : ℝ) := by
        exact_mod_cast hsplit.1
      rcases hKspec with ⟨rfl, hN40⟩ | ⟨rfl, hN40⟩
      · by_cases hN10 : N ≤ 10000000
        · have hR : (S_large.card : ℝ) ≤ 8896 := by exact_mod_cast hSL.1 hN10 rfl
          have hNloR : (5000000 : ℝ) < N := by exact_mod_cast hNlo
          linarith
        · have hR : (S_large.card : ℝ) ≤ 17792 := by exact_mod_cast hSL.2.1 hN40 rfl
          have hN10R : (10000000 : ℝ) < N := by exact_mod_cast (show 10000000 < N by omega)
          linarith
      · have hR : (S_large.card : ℝ) ≤ 49920 := by exact_mod_cast hSL.2.2 rfl
        have hN40R : (40000000 : ℝ) < N := by exact_mod_cast hN40
        linarith
    · by_cases h3b : 3 ∣ b
      · -- Branch 2: ¬ 2 ∣ b ∧ 3 ∣ b
        have hsplit := split_by_small_primes E (K := K) hKpos S
          (fun a ha => ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.2⟩)
          (fun p => p ≠ 3 ∧ p ≠ 5)
          (fun a ha p hp hd => ⟨fun h3 => E.not_sq_dvd_of_dvd (h3 ▸ hp) h3b (h3 ▸ hd), hno5 a ha p hp hd⟩)
        let Q := (Nat.primesLE (N / K)).filter (fun p => ¬ p ∣ b ∧ p ≠ 3 ∧ p ≠ 5)
        let S_large := S.filter (fun a => ∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)
        have hsumQ : ((∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) ≤
            (N : ℝ) / 25 * (3021 / 10000 : ℝ) + (Q.card : ℝ) := by
          have hle_sum : ∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * b + 1)).card ≤
              ∑ p ∈ Q, ((Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ p * p ∣ a * b + 1)).card :=
            Finset.sum_le_sum fun p _ => Finset.card_le_card fun a ha => by
              have ⟨haS, hpd⟩ := Finset.mem_filter.mp ha
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp haS).1, (Finset.mem_filter.mp haS).2.1, hpd⟩
          have hleR : ((∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) ≤
              ((∑ p ∈ Q, ((Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ p * p ∣ a * b + 1)).card : ℕ) : ℝ) := by
            exact_mod_cast hle_sum
          refine hleR.trans (sum_Q_mod25_le E Q ?_ (E.sum_no35 Q ?_))
          · intro p hp; have ⟨hm, hnb, h3, h5'⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h5', hnb⟩
          · intro p hp; have ⟨hm, _, h3, h5'⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h3, h5'⟩
        have hQle : (Q.card : ℝ) ≤ ((Nat.primesLE (N / K)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        have hSL := E.large_mod25_div3 (K := K) S_large hNlo hNhi hb h2b h3b h5 (fun a ha => by
          have ⟨haI, hex, hno⟩ := hsplit.2 a ha
          exact ⟨haI, hmod2 a (Finset.mem_filter.mp ha).1, hex, hno⟩)
        have hScardR : (S.card : ℝ) ≤ ((∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) + (S_large.card : ℝ) := by
          exact_mod_cast hsplit.1
        rcases hKspec with ⟨rfl, hN40⟩ | ⟨rfl, hN40⟩
        · by_cases hN10 : N ≤ 10000000
          · have hR : (S_large.card : ℝ) ≤ 4928 := by exact_mod_cast hSL.1 hN10 rfl
            have hNloR : (5000000 : ℝ) < N := by exact_mod_cast hNlo
            linarith
          · have hR : (S_large.card : ℝ) ≤ 10112 := by exact_mod_cast hSL.2.1 hN40 rfl
            have hN10R : (10000000 : ℝ) < N := by exact_mod_cast (show 10000000 < N by omega)
            linarith
        · have hR : (S_large.card : ℝ) ≤ 28288 := by exact_mod_cast hSL.2.2 rfl
          have hN40R : (40000000 : ℝ) < N := by exact_mod_cast hN40
          linarith
      · -- Branch 3: ¬ 2 ∣ b ∧ ¬ 3 ∣ b ∧ ¬ 5 ∣ b — split on 7 ∣ b vs ¬ 7 ∣ b using CRT complement!
        obtain ⟨c₂, hc₂, hc₂_iff⟩ := E.prime_sq_dvd_mul_add_one_iff Nat.prime_two h2b
        obtain ⟨c₃, hc₃, hc₃_iff⟩ := E.prime_sq_dvd_mul_add_one_iff Nat.prime_three h3b
        by_cases h7b : 7 ∣ b
        · -- Subbranch 3a: 7 ∣ b -> CRT on {2, 3} + primes ≥ 11 + S_large
          let S_23 := S.filter (fun a => 4 ∣ a * b + 1 ∨ 9 ∣ a * b + 1)
          let S_ge11 := S.filter (fun a => ¬ (4 ∣ a * b + 1 ∨ 9 ∣ a * b + 1))
          have hpart : S.card = S_23.card + S_ge11.card := (Finset.card_filter_add_card_filter_not _).symm
          have h23_card : S_23.card ≤ 12 * (N / 900 + 1) := by
            have hsub : S_23 ⊆ (Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ (a % 4 = c₂ ∨ a % 9 = c₃)) := by
              intro a ha
              have ⟨haS, hor⟩ := Finset.mem_filter.mp ha
              refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp haS).1, (Finset.mem_filter.mp haS).2.1, ?_⟩
              rcases hor with h4 | h9
              · exact Or.inl ((hc₂_iff a).mp h4)
              · exact Or.inr ((hc₃_iff a).mp h9)
            exact (Finset.card_le_card hsub).trans (E.crt_23_union_le N r c₂ c₃ hr hc₂ hc₃)
          have hsplit := split_by_small_primes E (K := K) hKpos S_ge11
            (fun a ha => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1, (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.2⟩)
            (fun p => 11 ≤ p)
            (fun a ha p hp hd => by
              have ⟨haS, hno23⟩ := Finset.mem_filter.mp ha
              have hne5 := hno5 a haS p hp hd
              have hne2 : p ≠ 2 := fun h => hno23 (Or.inl (by simpa [h] using hd))
              have hne3 : p ≠ 3 := fun h => hno23 (Or.inr (by simpa [h] using hd))
              have hne7 : p ≠ 7 := fun h => E.not_sq_dvd_of_dvd (h ▸ hp) h7b (h ▸ hd)
              by_contra hlt; push Not at hlt
              have : p ≤ 10 := by omega
              interval_cases p <;> first | omega | exact absurd hp (by decide))
          let Q := (Nat.primesLE (N / K)).filter (fun p => ¬ p ∣ b ∧ 11 ≤ p)
          let S_large := S_ge11.filter (fun a => ∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)
          have hsumQ : ((∑ p ∈ Q, (S_ge11.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) ≤
              (N : ℝ) / 25 * (317 / 10000 : ℝ) + (Q.card : ℝ) := by
            have hle_sum : ∑ p ∈ Q, (S_ge11.filter (fun a => p * p ∣ a * b + 1)).card ≤
                ∑ p ∈ Q, ((Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ p * p ∣ a * b + 1)).card :=
              Finset.sum_le_sum fun p _ => Finset.card_le_card fun a ha => by
                have ⟨ha1, hpd⟩ := Finset.mem_filter.mp ha
                have haS := (Finset.mem_filter.mp ha1).1
                exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp haS).1, (Finset.mem_filter.mp haS).2.1, hpd⟩
            have hleR : ((∑ p ∈ Q, (S_ge11.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) ≤
                ((∑ p ∈ Q, ((Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ p * p ∣ a * b + 1)).card : ℕ) : ℝ) := by
              exact_mod_cast hle_sum
            refine hleR.trans (sum_Q_mod25_le E Q ?_ (E.sum_ge11 Q ?_))
            · intro p hp; have ⟨hm, hnb, h11⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, by omega, hnb⟩
            · intro p hp; have ⟨hm, _, h11⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h11⟩
          have hQle : (Q.card : ℝ) ≤ ((Nat.primesLE (N / K)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
          have hSL := E.large_mod25_cop (K := K) S_large hNlo hNhi hb h2b h3b h5 (fun a ha => by
            have ⟨haI, hex, hno⟩ := hsplit.2 a ha
            exact ⟨haI, hmod2 a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1, hex, hno⟩)
          have h23R : (S_23.card : ℝ) ≤ 12 * ((N : ℝ) / 900 + 1) := by
            have h1 : (S_23.card : ℝ) ≤ 12 * (((N / 900 : ℕ) : ℝ) + 1) := by exact_mod_cast h23_card
            have h2 := nat_div_le_real N 900 (by decide)
            linarith
          have hScardR : (S.card : ℝ) ≤ (S_23.card : ℝ) + ((∑ p ∈ Q, (S_ge11.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) + (S_large.card : ℝ) := by
            have hsp : S_ge11.card ≤ (∑ p ∈ Q, (S_ge11.filter (fun a => p * p ∣ a * b + 1)).card) + S_large.card := hsplit.1
            have : S.card ≤ S_23.card + (∑ p ∈ Q, (S_ge11.filter (fun a => p * p ∣ a * b + 1)).card) + S_large.card := by omega
            exact_mod_cast this
          rcases hKspec with ⟨rfl, hN40⟩ | ⟨rfl, hN40⟩
          · by_cases hN10 : N ≤ 10000000
            · have hR : (S_large.card : ℝ) ≤ 6528 := by exact_mod_cast hSL.1 hN10 rfl
              have hNloR : (5000000 : ℝ) < N := by exact_mod_cast hNlo
              linarith
            · have hR : (S_large.card : ℝ) ≤ 13024 := by exact_mod_cast hSL.2.1 hN40 rfl
              have hN10R : (10000000 : ℝ) < N := by exact_mod_cast (show 10000000 < N by omega)
              linarith
          · have hR : (S_large.card : ℝ) ≤ 37440 := by exact_mod_cast hSL.2.2 rfl
            have hN40R : (40000000 : ℝ) < N := by exact_mod_cast hN40
            linarith
        · -- Subbranch 3b: ¬ 7 ∣ b -> CRT on {2, 3, 7} + primes ≥ 11 + S_large
          obtain ⟨c₇, hc₇, hc₇_iff⟩ := E.prime_sq_dvd_mul_add_one_iff (by decide : Nat.Prime 7) h7b
          let S_237 := S.filter (fun a => 4 ∣ a * b + 1 ∨ 9 ∣ a * b + 1 ∨ 49 ∣ a * b + 1)
          let S_ge11 := S.filter (fun a => ¬ (4 ∣ a * b + 1 ∨ 9 ∣ a * b + 1 ∨ 49 ∣ a * b + 1))
          have hpart : S.card = S_237.card + S_ge11.card := (Finset.card_filter_add_card_filter_not _).symm
          have h237_card : S_237.card ≤ 612 * (N / 44100 + 1) := by
            have hsub : S_237 ⊆ (Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ (a % 4 = c₂ ∨ a % 9 = c₃ ∨ a % 49 = c₇)) := by
              intro a ha
              have ⟨haS, hor⟩ := Finset.mem_filter.mp ha
              refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp haS).1, (Finset.mem_filter.mp haS).2.1, ?_⟩
              rcases hor with h4 | h9 | h49
              · exact Or.inl ((hc₂_iff a).mp h4)
              · exact Or.inr (Or.inl ((hc₃_iff a).mp h9))
              · exact Or.inr (Or.inr ((hc₇_iff a).mp h49))
            exact (Finset.card_le_card hsub).trans (E.crt_237_union_le N r c₂ c₃ c₇ hr hc₂ hc₃ hc₇)
          have hsplit := split_by_small_primes E (K := K) hKpos S_ge11
            (fun a ha => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1, (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.2⟩)
            (fun p => 11 ≤ p)
            (fun a ha p hp hd => by
              have ⟨haS, hno237⟩ := Finset.mem_filter.mp ha
              have hne5 := hno5 a haS p hp hd
              have hne2 : p ≠ 2 := fun h => hno237 (Or.inl (by simpa [h] using hd))
              have hne3 : p ≠ 3 := fun h => hno237 (Or.inr (Or.inl (by simpa [h] using hd)))
              have hne7 : p ≠ 7 := fun h => hno237 (Or.inr (Or.inr (by simpa [h] using hd)))
              by_contra hlt; push Not at hlt
              have : p ≤ 10 := by omega
              interval_cases p <;> first | omega | exact absurd hp (by decide))
          let Q := (Nat.primesLE (N / K)).filter (fun p => ¬ p ∣ b ∧ 11 ≤ p)
          let S_large := S_ge11.filter (fun a => ∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)
          have hsumQ : ((∑ p ∈ Q, (S_ge11.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) ≤
              (N : ℝ) / 25 * (317 / 10000 : ℝ) + (Q.card : ℝ) := by
            have hle_sum : ∑ p ∈ Q, (S_ge11.filter (fun a => p * p ∣ a * b + 1)).card ≤
                ∑ p ∈ Q, ((Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ p * p ∣ a * b + 1)).card :=
              Finset.sum_le_sum fun p _ => Finset.card_le_card fun a ha => by
                have ⟨ha1, hpd⟩ := Finset.mem_filter.mp ha
                have haS := (Finset.mem_filter.mp ha1).1
                exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp haS).1, (Finset.mem_filter.mp haS).2.1, hpd⟩
            have hleR : ((∑ p ∈ Q, (S_ge11.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) ≤
                ((∑ p ∈ Q, ((Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ p * p ∣ a * b + 1)).card : ℕ) : ℝ) := by
              exact_mod_cast hle_sum
            refine hleR.trans (sum_Q_mod25_le E Q ?_ (E.sum_ge11 Q ?_))
            · intro p hp; have ⟨hm, hnb, h11⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, by omega, hnb⟩
            · intro p hp; have ⟨hm, _, h11⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h11⟩
          have hQle : (Q.card : ℝ) ≤ ((Nat.primesLE (N / K)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
          have hSL := E.large_mod25_cop (K := K) S_large hNlo hNhi hb h2b h3b h5 (fun a ha => by
            have ⟨haI, hex, hno⟩ := hsplit.2 a ha
            exact ⟨haI, hmod2 a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1, hex, hno⟩)
          have h237R : (S_237.card : ℝ) ≤ 612 * ((N : ℝ) / 44100 + 1) := by
            have h1 : (S_237.card : ℝ) ≤ 612 * (((N / 44100 : ℕ) : ℝ) + 1) := by exact_mod_cast h237_card
            have h2 := nat_div_le_real N 44100 (by norm_num)
            linarith
          have hScardR : (S.card : ℝ) ≤ (S_237.card : ℝ) + ((∑ p ∈ Q, (S_ge11.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) + (S_large.card : ℝ) := by
            have hsp : S_ge11.card ≤ (∑ p ∈ Q, (S_ge11.filter (fun a => p * p ∣ a * b + 1)).card) + S_large.card := hsplit.1
            have : S.card ≤ S_237.card + (∑ p ∈ Q, (S_ge11.filter (fun a => p * p ∣ a * b + 1)).card) + S_large.card := by omega
            exact_mod_cast this
          rcases hKspec with ⟨rfl, hN40⟩ | ⟨rfl, hN40⟩
          · by_cases hN10 : N ≤ 10000000
            · have hR : (S_large.card : ℝ) ≤ 6528 := by exact_mod_cast hSL.1 hN10 rfl
              have hNloR : (5000000 : ℝ) < N := by exact_mod_cast hNlo
              linarith
            · have hR : (S_large.card : ℝ) ≤ 13024 := by exact_mod_cast hSL.2.1 hN40 rfl
              have hN10R : (10000000 : ℝ) < N := by exact_mod_cast (show 10000000 < N by omega)
              linarith
          · have hR : (S_large.card : ℝ) ≤ 37440 := by exact_mod_cast hSL.2.2 rfl
            have hN40R : (40000000 : ℝ) < N := by exact_mod_cast hN40
            linarith
  by_cases hN40 : N ≤ 40000000
  · exact hK_bound 40 (Or.inl ⟨rfl, hN40⟩)
  · exact hK_bound 48 (Or.inr ⟨rfl, by omega⟩)

/- ### Helper: General `badCount` over `m` residue classes mod `M` (`4 ∤ ab+1`, `25 ∤ ab+1`) -/

private lemma not_four_dvd_of_even_or_same_odd {a b : ℕ}
    (h : b % 2 = 0 ∨ a % 2 = 0 ∨ (a % 4 = 1 ∧ b % 4 = 1) ∨ (a % 4 = 3 ∧ b % 4 = 3)) :
    ¬ 4 ∣ a * b + 1 := by
  intro h4
  have hm : (a * b + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
  have hmul : (a * b) % 4 = ((a % 4) * (b % 4)) % 4 := Nat.mul_mod a b 4
  rcases h with hb0 | ha0 | ⟨ha1, hb1⟩ | ⟨ha3, hb3⟩
  · have : (a * b) % 2 = 0 := by
      rw [Nat.mul_mod, hb0, mul_zero]; rfl
    omega
  · have : (a * b) % 2 = 0 := by
      rw [Nat.mul_mod, ha0, zero_mul]; rfl
    omega
  · rw [ha1, hb1] at hmul; omega
  · rw [ha3, hb3] at hmul; omega

private lemma not_25_dvd_of_isStar_7_18 {a b : ℕ}
    (ha : a % 25 = 7 ∨ a % 25 = 18) (hb : b % 25 ≠ 7 ∧ b % 25 ≠ 18) :
    ¬ 25 ∣ a * b + 1 := by
  intro h25
  have hm : (a * b + 1) % 25 = 0 := Nat.mod_eq_zero_of_dvd h25
  have h1 : ((a % 25) * (b % 25) + 1) % 25 = 0 := by
    have : (a * b) % 25 = ((a % 25) * (b % 25)) % 25 := Nat.mul_mod a b 25
    omega
  have hchk : ∀ y : Fin 25, (7 * y.val + 1) % 25 = 0 ∨ (18 * y.val + 1) % 25 = 0 →
      y.val = 7 ∨ y.val = 18 := by decide
  have hy : (7 * (b % 25) + 1) % 25 = 0 ∨ (18 * (b % 25) + 1) % 25 = 0 := by
    rcases ha with h7 | h18
    · left; rwa [h7] at h1
    · right; rwa [h18] at h1
  rcases hchk ⟨b % 25, Nat.mod_lt _ (by decide)⟩ hy with h7 | h18
  · exact hb.1 h7
  · exact hb.2 h18

/-- Bound `∑ p ∈ Q, (S.filter (p^2 ∣ a*b+1)).card` when `S` lies in `rs` mod `M` (`M ∣ 100`),
splitting `Q` at `p^2 ≤ N` (`Q_sm`) vs `N < p^2` (`Q_lg`, at most 1 per prime!). -/
private lemma sum_Q_classes_le (E : VerifiedEngine) {N b M : ℕ} (hM : 0 < M) (hM100 : M ∣ 100)
    (rs : List ℕ) (hrs : 1 ≤ rs.length)
    (S : Finset ℕ) (hS_mod : ∀ a ∈ S, a ∈ Icc 1 N ∧ ∃ r ∈ rs, a % M = r)
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧ ¬ p ∣ b)
    (pi_sq : ℕ) (hQsm : (Q.filter (fun p => p * p ≤ N)).card ≤ pi_sq) :
    ((∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) ≤
      ((rs.length : ℝ) / (M : ℝ)) * (N : ℝ) * (1632 / 10000 : ℝ) +
      ((rs.length - 1 : ℕ) : ℝ) * (pi_sq : ℝ) + (Q.card : ℝ) := by
  let Q_sm := Q.filter (fun p => p * p ≤ N)
  let Q_lg := Q.filter (fun p => ¬ p * p ≤ N)
  have hpart_sum : ∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * b + 1)).card =
      (∑ p ∈ Q_sm, (S.filter (fun a => p * p ∣ a * b + 1)).card) +
      (∑ p ∈ Q_lg, (S.filter (fun a => p * p ∣ a * b + 1)).card) :=
    (Finset.sum_filter_add_sum_filter_not Q (fun p => p * p ≤ N) _).symm
  have hpart_card : Q_sm.card + Q_lg.card = Q.card := Finset.card_filter_add_card_filter_not _
  have hlg : ∑ p ∈ Q_lg, (S.filter (fun a => p * p ∣ a * b + 1)).card ≤ Q_lg.card := by
    calc ∑ p ∈ Q_lg, (S.filter (fun a => p * p ∣ a * b + 1)).card
        ≤ ∑ _p ∈ Q_lg, 1 := by
          apply Finset.sum_le_sum
          intro p hp
          have ⟨hpQ, hgt⟩ := Finset.mem_filter.mp hp
          have ⟨hpr, _, _, hnb⟩ := hQ p hpQ
          obtain ⟨c, _, hc⟩ := E.prime_sq_dvd_mul_add_one_iff hpr hnb
          have hsub : S.filter (fun a => p * p ∣ a * b + 1) ⊆
              (Finset.Icc 1 N).filter (fun a => a % (p * p) = c) := by
            intro a ha
            have ⟨haS, hpd⟩ := Finset.mem_filter.mp ha
            exact Finset.mem_filter.mpr ⟨(hS_mod a haS).1, (hc a).mp hpd⟩
          exact (Finset.card_le_card hsub).trans (E.card_Icc_mod_le_one (by omega))
      _ = Q_lg.card := by simp
  have hsm : ((∑ p ∈ Q_sm, (S.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) ≤
      ((rs.length : ℝ) / (M : ℝ)) * (N : ℝ) * (1632 / 10000 : ℝ) + (rs.length : ℝ) * (Q_sm.card : ℝ) := by
    rw [Nat.cast_sum]
    have hterm : ∀ p ∈ Q_sm,
        ((S.filter (fun a => p * p ∣ a * b + 1)).card : ℝ) ≤
          ((rs.length : ℝ) / (M : ℝ)) * (N : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2) + (rs.length : ℝ) := by
      intro p hp
      have ⟨hpQ, _⟩ := Finset.mem_filter.mp hp
      have ⟨hpr, hne2, hne5, hnb⟩ := hQ p hpQ
      obtain ⟨c, _, hc⟩ := E.prime_sq_dvd_mul_add_one_iff hpr hnb
      have hcop100 : Nat.Coprime 100 (p * p) := by
        have h2 : Nat.Coprime 4 (p * p) := by
          rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_two]
          exact ((Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by
            rcases hpr.eq_one_or_self_of_dvd 2 h with h1 | h2 <;> omega)).pow_left 2).pow_right 2
        have h5 : Nat.Coprime 25 (p * p) := by
          rw [show (25 : ℕ) = 5 ^ 2 by decide, ← pow_two]
          exact ((Nat.prime_five.coprime_iff_not_dvd.mpr (fun h => by
            rcases hpr.eq_one_or_self_of_dvd 5 h with h1 | h2 <;> omega)).pow_left 2).pow_right 2
        exact (show (100 : ℕ) = 4 * 25 by decide) ▸ h2.mul_left h5
      have hcopM : Nat.Coprime M (p * p) := hcop100.coprime_dvd_left hM100
      have hsub : S.filter (fun a => p * p ∣ a * b + 1) ⊆
          rs.toFinset.biUnion (fun r => (Finset.Icc 1 N).filter (fun a => a % M = r ∧ a % (p * p) = c)) := by
        intro a ha
        have ⟨haS, hpd⟩ := Finset.mem_filter.mp ha
        obtain ⟨haI, r, hr, har⟩ := hS_mod a haS
        exact Finset.mem_biUnion.mpr ⟨r, List.mem_toFinset.mpr hr,
          Finset.mem_filter.mpr ⟨haI, har, (hc a).mp hpd⟩⟩
      have hcard_le : (S.filter (fun a => p * p ∣ a * b + 1)).card ≤ rs.length * (N / (M * (p * p)) + 1) :=
        calc (S.filter (fun a => p * p ∣ a * b + 1)).card
            ≤ (rs.toFinset.biUnion (fun r => (Finset.Icc 1 N).filter (fun a => a % M = r ∧ a % (p * p) = c))).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ r ∈ rs.toFinset, ((Finset.Icc 1 N).filter (fun a => a % M = r ∧ a % (p * p) = c)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _r ∈ rs.toFinset, (N / (M * (p * p)) + 1) :=
              Finset.sum_le_sum fun _ _ => E.card_Icc_mod_coprime_le hcopM
          _ = rs.toFinset.card * (N / (M * (p * p)) + 1) := by simp
          _ ≤ rs.length * (N / (M * (p * p)) + 1) := Nat.mul_le_mul_right _ (List.toFinset_card_le rs)
      have hcardR : ((S.filter (fun a => p * p ∣ a * b + 1)).card : ℝ) ≤
          (rs.length : ℝ) * (((N / (M * (p * p)) : ℕ) : ℝ) + 1) := by exact_mod_cast hcard_le
      have hdiv := nat_div_le_real N (M * (p * p)) (Nat.mul_pos hM (Nat.mul_pos hpr.pos hpr.pos))
      have heq : (rs.length : ℝ) * ((N : ℝ) / ((M * (p * p) : ℕ) : ℝ)) =
          ((rs.length : ℝ) / (M : ℝ)) * (N : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2) := by
        push_cast; ring
      have hlen_nn : (0 : ℝ) ≤ (rs.length : ℝ) := by positivity
      nlinarith
    have hsum_no25 := E.sum_no25 Q_sm (fun p hp => by
      have ⟨hpr, h2, h5, _⟩ := hQ p (Finset.mem_filter.mp hp).1
      exact ⟨hpr, h2, h5⟩)
    calc ∑ p ∈ Q_sm, ((S.filter (fun a => p * p ∣ a * b + 1)).card : ℝ)
        ≤ ∑ p ∈ Q_sm, (((rs.length : ℝ) / (M : ℝ)) * (N : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2) + (rs.length : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = ((rs.length : ℝ) / (M : ℝ)) * (N : ℝ) * (∑ p ∈ Q_sm, (1 : ℝ) / (p : ℝ) ^ 2) + (rs.length : ℝ) * (Q_sm.card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [mul_comm]
      _ ≤ ((rs.length : ℝ) / (M : ℝ)) * (N : ℝ) * (1632 / 10000 : ℝ) + (rs.length : ℝ) * (Q_sm.card : ℝ) := by
          have hnn : (0 : ℝ) ≤ ((rs.length : ℝ) / (M : ℝ)) * (N : ℝ) := by positivity
          nlinarith
  have hpart_sumR : ((∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) =
      ((∑ p ∈ Q_sm, (S.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) +
      ((∑ p ∈ Q_lg, (S.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) := by exact_mod_cast hpart_sum
  have hlgR : ((∑ p ∈ Q_lg, (S.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) ≤ (Q_lg.card : ℝ) := by
    exact_mod_cast hlg
  have hpart_cardR : (Q_sm.card : ℝ) + (Q_lg.card : ℝ) = (Q.card : ℝ) := by exact_mod_cast hpart_card
  have hQsmR : (Q_sm.card : ℝ) ≤ (pi_sq : ℝ) := by exact_mod_cast hQsm
  have hsub1 : ((rs.length - 1 : ℕ) : ℝ) = (rs.length : ℝ) - 1 := by rw [Nat.cast_sub hrs]; simp
  rw [hpart_sumR, hsub1]
  have hnn : (0 : ℝ) ≤ (rs.length : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (rs.length : ℝ) := by exact_mod_cast hrs
    linarith
  nlinarith

/-- Helper: bound `Q_sm.card ≤ pi_sq` by regime (`N ≤ 10M → 446`, `N ≤ 40M → 1028`, `N < 160M → 1900`). -/
private lemma primes_sq_le_card (E : VerifiedEngine) {N : ℕ} (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) :
    (N ≤ 10000000 → (Q.filter (fun p => p * p ≤ N)).card ≤ 446) ∧
    (N ≤ 40000000 → (Q.filter (fun p => p * p ≤ N)).card ≤ 1028) ∧
    (N < 160000000 → (Q.filter (fun p => p * p ≤ N)).card ≤ 1900) := by
  refine ⟨fun h10 => ?_, fun h40 => ?_, fun h160 => ?_⟩
  · have hsub : Q.filter (fun p => p * p ≤ N) ⊆ Nat.primesLE 3162 := fun p hp => by
      have ⟨hpQ, hsq⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨by nlinarith, hQ p hpQ⟩
    exact (Finset.card_le_card hsub).trans E.pi_3162
  · have hsub : Q.filter (fun p => p * p ≤ N) ⊆ Nat.primesLE 8192 := fun p hp => by
      have ⟨hpQ, hsq⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨by nlinarith, hQ p hpQ⟩
    exact (Finset.card_le_card hsub).trans E.pi_8192
  · have hsub : Q.filter (fun p => p * p ≤ N) ⊆ Nat.primesLE 16384 := fun p hp => by
      have ⟨hpQ, hsq⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨by nlinarith, hQ p hpQ⟩
    exact (Finset.card_le_card hsub).trans E.pi_16384

private lemma primes4_2sq_le_card (E : VerifiedEngine) {N : ℕ} (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime ∧ p % 4 = 1) :
    (N ≤ 10000000 → (Q.filter (fun p => p * p ≤ 2 * N)).card ≤ 509) ∧
    (N ≤ 40000000 → (Q.filter (fun p => p * p ≤ 2 * N)).card ≤ 941) ∧
    (N < 160000000 → (Q.filter (fun p => p * p ≤ 2 * N)).card ≤ 1746) := by
  refine ⟨fun h10 => ?_, fun h40 => ?_, fun h160 => ?_⟩
  · have hsub : Q.filter (fun p => p * p ≤ 2 * N) ⊆ (Nat.primesLE 8192).filter (fun p => p % 4 = 1) := fun p hp => by
      have ⟨hpQ, hsq⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by nlinarith, (hQ p hpQ).1⟩, (hQ p hpQ).2⟩
    exact (Finset.card_le_card hsub).trans E.pi4_8192
  · have hsub : Q.filter (fun p => p * p ≤ 2 * N) ⊆ (Nat.primesLE 16384).filter (fun p => p % 4 = 1) := fun p hp => by
      have ⟨hpQ, hsq⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by nlinarith, (hQ p hpQ).1⟩, (hQ p hpQ).2⟩
    exact (Finset.card_le_card hsub).trans E.pi4_16384
  · have hsub : Q.filter (fun p => p * p ≤ 2 * N) ⊆ (Nat.primesLE 32768).filter (fun p => p % 4 = 1) := fun p hp => by
      have ⟨hpQ, hsq⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by nlinarith, (hQ p hpQ).1⟩, (hQ p hpQ).2⟩
    exact (Finset.card_le_card hsub).trans E.pi4_32768

/-- Sharp `vCount (IsStar ∧ x % 4 = r)` bound for `r ∈ {1, 3}` across `5M < N < 160M`. -/
private lemma vCount_mod4_le (E : VerifiedEngine) {N r : ℕ} (hNlo : 5000000 < N) (hNhi : N < 160000000)
    (hr : r = 1 ∨ r = 3) :
    let S := (Finset.Icc 1 N).filter (fun a => ((a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % 4 = r) ∧ ¬ Squarefree (a * a + 1))
    (N ≤ 10000000 → (S.card : ℝ) ≤ (23 / 100 * (273 / 10000) + 1 / 4 * (1 / 792) : ℝ) * (N : ℝ) +
      1746 + 8 * (((N : ℝ) / 120 - 32768) / 60 + 1) + 3744 + 360 + 509) ∧
    (N ≤ 40000000 → (S.card : ℝ) ≤ (23 / 100 * (273 / 10000) + 1 / 4 * (1 / 792) : ℝ) * (N : ℝ) +
      (2 / 15 : ℝ) * ((N : ℝ) / 120) - 1338 + 3744 + 360 + 941) ∧
    ((S.card : ℝ) ≤ (23 / 100 * (273 / 10000) + 1 / 4 * (1 / 792) : ℝ) * (N : ℝ) +
      (2 / 15 : ℝ) * ((N : ℝ) / 120) - 1338 + 3744 + 360 + 1746) := by
  intro S
  let Q := (Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1 ∧ 13 ≤ p)
  let S_large := S.filter (fun a => ∀ q, q.Prime → 120 * q ≤ N → ¬ q * q ∣ a * a + 1)
  have hsub : S ⊆ (Q.biUnion (fun p => S.filter (fun a => p * p ∣ a * a + 1))) ∪ S_large := by
    intro a ha
    by_cases hsm : ∃ q, q.Prime ∧ 120 * q ≤ N ∧ q * q ∣ a * a + 1
    · obtain ⟨q, hq, h120q, hqd⟩ := hsm
      apply Finset.mem_union_left
      have ⟨hq4, hq13⟩ := E.diag_prime_mod4_ge13 (Finset.mem_filter.mp ha).2.1.1 hq hqd
      have hqle : q ≤ N / 120 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
      exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hqle, hq⟩, hq4, hq13⟩,
        Finset.mem_filter.mpr ⟨ha, hqd⟩⟩
    · push Not at hsm
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, hsm⟩)
  have hScard : S.card ≤ (∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * a + 1)).card) + S_large.card :=
    calc S.card ≤ ((Q.biUnion (fun p => S.filter (fun a => p * p ∣ a * a + 1))) ∪ S_large).card := Finset.card_le_card hsub
      _ ≤ (Q.biUnion (fun p => S.filter (fun a => p * p ∣ a * a + 1))).card + S_large.card := Finset.card_union_le _ _
      _ ≤ (∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * a + 1)).card) + S_large.card := Nat.add_le_add_right Finset.card_biUnion_le _
  have hSL : S_large.card ≤ 3744 := by
    apply E.diag_large_120 S_large hNlo
    intro a ha
    have ⟨haS, hno⟩ := Finset.mem_filter.mp ha
    have ⟨haI, ⟨hstar, _⟩, hnsq⟩ := Finset.mem_filter.mp haS
    obtain ⟨p, hp, hpd⟩ := E.exists_prime_sq_dvd hnsq
    have hbig : N < 120 * p := by by_contra hle; push Not at hle; exact hno p hp hle hpd
    exact ⟨haI, hstar, ⟨p, hp, hbig, hpd⟩, hno⟩
  -- Split Q into Q_400 (p ≤ 400), Q_mid (400 < p ∧ p^2 ≤ 2N), Q_hi (2N < p^2)
  let Q_le := Q.filter (fun p => p * p ≤ 2 * N)
  let Q_hi := Q.filter (fun p => ¬ p * p ≤ 2 * N)
  let Q_400 := Q_le.filter (fun p => p ≤ 400)
  let Q_mid := Q_le.filter (fun p => ¬ p ≤ 400)
  have hQ_sum : ∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * a + 1)).card =
      (∑ p ∈ Q_400, (S.filter (fun a => p * p ∣ a * a + 1)).card) +
      (∑ p ∈ Q_mid, (S.filter (fun a => p * p ∣ a * a + 1)).card) +
      (∑ p ∈ Q_hi, (S.filter (fun a => p * p ∣ a * a + 1)).card) := by
    rw [← Finset.sum_filter_add_sum_filter_not Q (fun p => p * p ≤ 2 * N),
        ← Finset.sum_filter_add_sum_filter_not Q_le (fun p => p ≤ 400)]
  have hQ_card : Q_mid.card + Q_hi.card ≤ Q.card := by
    have h1 : Q_le.card + Q_hi.card = Q.card := Finset.card_filter_add_card_filter_not _
    have h2 : Q_mid.card ≤ Q_le.card := Finset.card_le_card (Finset.filter_subset _ _)
    omega
  have hQ400_card : Q_400.card ≤ 36 := by
    have hsub400 : Q_400 ⊆ (Nat.primesLE 400).filter (fun p => p % 4 = 1 ∧ 13 ≤ p) := fun p hp => by
      have ⟨hpLe, h400⟩ := Finset.mem_filter.mp hp
      have ⟨hpQ, _⟩ := Finset.mem_filter.mp hpLe
      have ⟨hm, h4, h13⟩ := Finset.mem_filter.mp hpQ
      exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨h400, (Nat.mem_primesLE.mp hm).2⟩, h4, h13⟩
    exact (Finset.card_le_card hsub400).trans E.pi4_400
  have hQ400_sum : ((∑ p ∈ Q_400, (S.filter (fun a => p * p ∣ a * a + 1)).card : ℕ) : ℝ) ≤
      (23 / 100 : ℝ) * (273 / 10000 : ℝ) * (N : ℝ) + 360 := by
    rw [Nat.cast_sum]
    have hterm : ∀ p ∈ Q_400, ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ) ≤
        (23 / 100 : ℝ) * (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) + 10 := by
      intro p hp
      have ⟨hpLe, _⟩ := Finset.mem_filter.mp hp
      have ⟨hm, h4, h13⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hpLe).1
      have hpr := (Nat.mem_primesLE.mp hm).2
      obtain ⟨r₁, r₂, hroots⟩ := E.diag_two_roots hpr (by omega)
      have hpp : 0 < p * p := Nat.mul_pos hpr.pos hpr.pos
      have hsub1 : S.filter (fun a => p * p ∣ a * a + 1) ⊆
          ((Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % 4 = r ∧ a % (p * p) = r₁ % (p * p))) ∪
          ((Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % 4 = r ∧ a % (p * p) = r₂ % (p * p))) := by
        intro a ha
        have ⟨haS, hpd⟩ := Finset.mem_filter.mp ha
        have ⟨haI, ⟨hstar, har⟩, _⟩ := Finset.mem_filter.mp haS
        rcases hroots a hpd with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haI, hstar, har, by rw [h1, Nat.mod_eq_of_lt (h1 ▸ Nat.mod_lt a hpp)]⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haI, hstar, har, by rw [h2, Nat.mod_eq_of_lt (h2 ▸ Nat.mod_lt a hpp)]⟩)
      have hleU : (S.filter (fun a => p * p ∣ a * a + 1)).card ≤
          ((Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % 4 = r ∧ a % (p * p) = r₁ % (p * p))).card +
          ((Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % 4 = r ∧ a % (p * p) = r₂ % (p * p))).card :=
        (Finset.card_le_card hsub1).trans (Finset.card_union_le _ _)
      have hleR : ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ) ≤
          (((Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % 4 = r ∧ a % (p * p) = r₁ % (p * p))).card : ℝ) +
          (((Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % 4 = r ∧ a % (p * p) = r₂ % (p * p))).card : ℝ) := by
        exact_mod_cast hleU
      have hr1 := E.card_IsStar_mod4_psq_le (N := N) (r := r) hpr h13 (by omega) (Nat.mod_lt r₁ hpp)
      have hr2 := E.card_IsStar_mod4_psq_le (N := N) (r := r) hpr h13 (by omega) (Nat.mod_lt r₂ hpp)
      linarith [show 2 * ((23 / 100 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2) = (23 / 100 : ℝ) * (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) by ring]
    have hsum400 := E.sum_1m4_le400 Q_400 (fun p hp => by
      have ⟨hpLe, h400⟩ := Finset.mem_filter.mp hp
      have ⟨hm, h4, h13⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hpLe).1
      exact ⟨(Nat.mem_primesLE.mp hm).2, h4, h13, h400⟩)
    have hQ400R : (Q_400.card : ℝ) ≤ 36 := by exact_mod_cast hQ400_card
    calc ∑ p ∈ Q_400, ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ)
        ≤ ∑ p ∈ Q_400, ((23 / 100 : ℝ) * (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) + 10) := Finset.sum_le_sum hterm
      _ = (23 / 100 : ℝ) * (N : ℝ) * (∑ p ∈ Q_400, (2 : ℝ) / (p : ℝ) ^ 2) + 10 * (Q_400.card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [mul_comm]
      _ ≤ (23 / 100 : ℝ) * (273 / 10000 : ℝ) * (N : ℝ) + 360 := by
          have hnn : (0 : ℝ) ≤ (23 / 100 : ℝ) * (N : ℝ) := by positivity
          nlinarith
  have hQmid_sum : ((∑ p ∈ Q_mid, (S.filter (fun a => p * p ∣ a * a + 1)).card : ℕ) : ℝ) ≤
      (1 / 4 : ℝ) * (1 / 792 : ℝ) * (N : ℝ) + 2 * (Q_mid.card : ℝ) := by
    rw [Nat.cast_sum]
    have hterm : ∀ p ∈ Q_mid, ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ) ≤
        (1 / 4 : ℝ) * (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) + 2 := by
      intro p hp
      have ⟨hpLe, hgt⟩ := Finset.mem_filter.mp hp
      have ⟨hm, h4, h13⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hpLe).1
      have hpr := (Nat.mem_primesLE.mp hm).2
      obtain ⟨r₁, r₂, hroots⟩ := E.diag_two_roots hpr (by omega)
      have hcop4 : Nat.Coprime 4 (p * p) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_two]
        exact ((Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by
          rcases hpr.eq_one_or_self_of_dvd 2 h with h1 | h2 <;> omega)).pow_left 2).pow_right 2
      have hsub1 : S.filter (fun a => p * p ∣ a * a + 1) ⊆
          ((Finset.Icc 1 N).filter (fun a => a % 4 = r ∧ a % (p * p) = r₁)) ∪
          ((Finset.Icc 1 N).filter (fun a => a % 4 = r ∧ a % (p * p) = r₂)) := by
        intro a ha
        have ⟨haS, hpd⟩ := Finset.mem_filter.mp ha
        have ⟨haI, ⟨_, har⟩, _⟩ := Finset.mem_filter.mp haS
        rcases hroots a hpd with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haI, har, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haI, har, h2⟩)
      have hleU : (S.filter (fun a => p * p ∣ a * a + 1)).card ≤ 2 * (N / (4 * (p * p)) + 1) := by
        have h1 := (Finset.card_le_card hsub1).trans (Finset.card_union_le _ _)
        have h2 := E.card_Icc_mod_coprime_le (N := N) (r₁ := r) (r₂ := r₁) hcop4
        have h3 := E.card_Icc_mod_coprime_le (N := N) (r₁ := r) (r₂ := r₂) hcop4
        omega
      have hleR : ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ) ≤ 2 * (((N / (4 * (p * p)) : ℕ) : ℝ) + 1) := by
        exact_mod_cast hleU
      have hdiv := nat_div_le_real N (4 * (p * p)) (Nat.mul_pos (by decide) (Nat.mul_pos hpr.pos hpr.pos))
      have heq : 2 * ((N : ℝ) / ((4 * (p * p) : ℕ) : ℝ)) = (1 / 4 : ℝ) * (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) := by
        push_cast; ring
      linarith
    have hsum_gt := E.sum_1m4_gt400 Q_mid (fun p hp => by
      have ⟨hpLe, hgt⟩ := Finset.mem_filter.mp hp
      have ⟨hm, h4, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hpLe).1
      exact ⟨(Nat.mem_primesLE.mp hm).2, h4, by omega⟩)
    calc ∑ p ∈ Q_mid, ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ)
        ≤ ∑ p ∈ Q_mid, ((1 / 4 : ℝ) * (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) + 2) := Finset.sum_le_sum hterm
      _ = (1 / 4 : ℝ) * (N : ℝ) * (∑ p ∈ Q_mid, (2 : ℝ) / (p : ℝ) ^ 2) + 2 * (Q_mid.card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [mul_comm]
      _ ≤ (1 / 4 : ℝ) * (1 / 792 : ℝ) * (N : ℝ) + 2 * (Q_mid.card : ℝ) := by
          have hnn : (0 : ℝ) ≤ (1 / 4 : ℝ) * (N : ℝ) := by positivity
          nlinarith
  have hQhi_sum : ∑ p ∈ Q_hi, (S.filter (fun a => p * p ∣ a * a + 1)).card ≤ Q_hi.card := by
    calc ∑ p ∈ Q_hi, (S.filter (fun a => p * p ∣ a * a + 1)).card
        ≤ ∑ _p ∈ Q_hi, 1 := by
          apply Finset.sum_le_sum
          intro p hp
          have ⟨hpQ, hgt⟩ := Finset.mem_filter.mp hp
          have ⟨hm, _, h13⟩ := Finset.mem_filter.mp hpQ
          have hpr := (Nat.mem_primesLE.mp hm).2
          have hsub1 : S.filter (fun a => p * p ∣ a * a + 1) ⊆ (Finset.Icc 1 N).filter (fun a => p * p ∣ a * a + 1) :=
            fun a ha => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1, (Finset.mem_filter.mp ha).2⟩
          exact (Finset.card_le_card hsub1).trans (E.diag_single_root hpr (by omega) (by omega))
      _ = Q_hi.card := by simp
  have hQ_sub : Q ⊆ (Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1) := fun p hp => by
    have ⟨hm, h4, _⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hm, h4⟩
  have hQ_le_pi4 : Q.card ≤ ((Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1)).card := Finset.card_le_card hQ_sub
  have hpi4_cheb : (((Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1)).card : ℝ) ≤
      (2 / 15 : ℝ) * ((N : ℝ) / 120) - 1338 := by
    have h1 := E.pi_32k_mod4 (X := N / 120) (by omega)
    have h1R : (60 : ℝ) * (((Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1)).card : ℝ) + 60 * 1338 ≤
        8 * ((N / 120 : ℕ) : ℝ) := by exact_mod_cast h1
    have hdiv := nat_div_le_real N 120 (by decide)
    linarith
  have hpi4_wheel : (((Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1)).card : ℝ) ≤
      1746 + 8 * (((N : ℝ) / 120 - 32768) / 60 + 1) := by
    have hsubW : (Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1) ⊆
        ((Nat.primesLE 32768).filter (fun p => p % 4 = 1)) ∪
        ((Nat.primesLE (N / 120)).filter (fun p => 32768 < p ∧ p % 4 = 1)) := by
      intro p hp
      have ⟨hm, h4⟩ := Finset.mem_filter.mp hp
      by_cases hgt : 32768 < p
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, hgt, h4⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega, (Nat.mem_primesLE.mp hm).2⟩, h4⟩)
    have hc1 := (Finset.card_le_card hsubW).trans (Finset.card_union_le _ _)
    have hc2 := E.pi4_32768
    have hc3 := E.pi4_wheel60 (X := N / 120) (by omega)
    have hcR : (((Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1)).card : ℝ) ≤
        1746 + 8 * ((((N / 120 - 32768) / 60 : ℕ) : ℝ) + 1) := by
      have : ((Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1)).card ≤
          1746 + 8 * ((N / 120 - 32768) / 60 + 1) := by omega
      exact_mod_cast this
    have hdiv1 := nat_div_le_real (N / 120 - 32768) 60 (by decide)
    have hdiv2 := nat_div_le_real N 120 (by decide)
    have hsub_cast : (((N / 120 - 32768 : ℕ) : ℝ)) = ((N / 120 : ℕ) : ℝ) - 32768 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [hsub_cast] at hdiv1
    linarith
  have hQmid_le_Qle : Q_mid.card ≤ (Q.filter (fun p => p * p ≤ 2 * N)).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hQ4 := primes4_2sq_le_card E (N := N) Q (fun p hp => by
    have ⟨hm, h4, _⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h4⟩)
  have hScardR : (S.card : ℝ) ≤
      ((∑ p ∈ Q_400, (S.filter (fun a => p * p ∣ a * a + 1)).card : ℕ) : ℝ) +
      ((∑ p ∈ Q_mid, (S.filter (fun a => p * p ∣ a * a + 1)).card : ℕ) : ℝ) +
      ((∑ p ∈ Q_hi, (S.filter (fun a => p * p ∣ a * a + 1)).card : ℕ) : ℝ) +
      (S_large.card : ℝ) := by
    have : S.card ≤ (∑ p ∈ Q_400, (S.filter (fun a => p * p ∣ a * a + 1)).card) +
        (∑ p ∈ Q_mid, (S.filter (fun a => p * p ∣ a * a + 1)).card) +
        (∑ p ∈ Q_hi, (S.filter (fun a => p * p ∣ a * a + 1)).card) + S_large.card := by omega
    exact_mod_cast this
  have hQhiR : ((∑ p ∈ Q_hi, (S.filter (fun a => p * p ∣ a * a + 1)).card : ℕ) : ℝ) ≤ (Q_hi.card : ℝ) := by
    exact_mod_cast hQhi_sum
  have hSLR : (S_large.card : ℝ) ≤ 3744 := by exact_mod_cast hSL
  have hQcardR : (Q_mid.card : ℝ) + (Q_hi.card : ℝ) ≤ (((Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1)).card : ℝ) := by
    exact_mod_cast hQ_card.trans hQ_le_pi4
  refine ⟨fun h10 => ?_, fun h40 => ?_, ?_⟩
  · have hm : (Q_mid.card : ℝ) ≤ 509 := by exact_mod_cast hQmid_le_Qle.trans (hQ4.1 h10)
    linarith
  · have hm : (Q_mid.card : ℝ) ≤ 941 := by exact_mod_cast hQmid_le_Qle.trans (hQ4.2.1 h40)
    linarith
  · have hm : (Q_mid.card : ℝ) ≤ 1746 := by exact_mod_cast hQmid_le_Qle.trans (hQ4.2.2 hNhi)
    linarith

/-- Case III.2b7 & III.2b18 unified bound (for `r7 = 7, r18 = 18` or `r7 = 18, r18 = 7`). -/
private lemma caseIII2b_bound (E : VerifiedEngine) {N b b' r r₁ r₂ : ℕ}
    (hNlo : 5000000 < N) (hNhi : N < 160000000)
    (hb : b ∈ Icc 1 N) (hstar : b % 25 ≠ 7 ∧ b % 25 ≠ 18) (hbr : b % 4 = r) (hr : r = 1 ∨ r = 3)
    (hb' : b' ∈ Icc 1 N) (hbe' : b' % 2 = 0)
    (hr12 : (r₁ = 7 ∧ r₂ = 18 ∧ b' % 25 = 7) ∨ (r₁ = 18 ∧ r₂ = 7 ∧ b' % 25 = 18)) :
    ((Icc 1 N).filter (fun a => a % 25 = r₁ ∧ a % 4 = 4 - r)).card +
    ((Icc 1 N).filter (fun a => (a % 25 = r₁ ∧ (a % 4 = r ∨ a % 2 = 0)) ∧ ¬ Squarefree (a * b + 1))).card +
    ((Icc 1 N).filter (fun a => a % 25 = r₂ ∧ ¬ Squarefree (a * b' + 1))).card +
    ((Icc 1 N).filter (fun x => ((x % 25 ≠ 7 ∧ x % 25 ≠ 18) ∧ x % 4 = r) ∧ ¬ Squarefree (x * x + 1))).card ≤
    ((Icc 1 N).filter (fun a => a % 25 = 7)).card := by
  have hc7 := E.c7_lower N
  -- Term 1: classCount (a % 25 = r₁ ∧ a % 4 = 4 - r) ≤ N / 100 + 1
  have hT1 : ((Icc 1 N).filter (fun a => a % 25 = r₁ ∧ a % 4 = 4 - r)).card ≤ N / 100 + 1 :=
    E.card_Icc_mod_coprime_le (by decide : Nat.Coprime 25 4)
  have hT1R : (((Icc 1 N).filter (fun a => a % 25 = r₁ ∧ a % 4 = 4 - r)).card : ℝ) ≤ (N : ℝ) / 100 + 1 := by
    have h1 : (((Icc 1 N).filter (fun a => a % 25 = r₁ ∧ a % 4 = 4 - r)).card : ℝ) ≤ ((N / 100 : ℕ) : ℝ) + 1 := by
      exact_mod_cast hT1
    linarith [nat_div_le_real N 100 (by decide)]
  -- Term 2: badCount (a % 25 = r₁ ∧ (a % 4 = r ∨ a % 2 = 0)) b  (3 classes mod 100, b odd, IsStar b)
  let S2 := (Icc 1 N).filter (fun a => (a % 25 = r₁ ∧ (a % 4 = r ∨ a % 2 = 0)) ∧ ¬ Squarefree (a * b + 1))
  -- Term 3: badCount (a % 25 = r₂) b'  (1 class mod 25, b' even, (r₂*b'+1)%25 = 2)
  let S3 := (Icc 1 N).filter (fun a => a % 25 = r₂ ∧ ¬ Squarefree (a * b' + 1))
  -- Term 4: vCount (IsStar ∧ x % 4 = r)
  let S4 := (Icc 1 N).filter (fun x => ((x % 25 ≠ 7 ∧ x % 25 ≠ 18) ∧ x % 4 = r) ∧ ¬ Squarefree (x * x + 1))
  have hb_odd : ¬ 2 ∣ b := by omega
  have hb'_even : 2 ∣ b' := Nat.dvd_of_mod_eq_zero hbe'
  have hb'_no5 : ¬ 5 ∣ b' := by rcases hr12 with ⟨_, _, h7⟩ | ⟨_, _, h18⟩ <;> omega
  have hS3_mod2 : ∀ a ∈ S3, (a * b' + 1) % 25 = 2 := by
    intro a ha
    have har2 : a % 25 = r₂ := (Finset.mem_filter.mp ha).2.1
    have h1 : (a * b' + 1) % 25 = ((a % 25) * (b' % 25) + 1) % 25 := by
      rw [Nat.add_mod, Nat.mul_mod]; simp [Nat.add_mod]
    rcases hr12 with ⟨_, rfl, h7⟩ | ⟨_, rfl, h18⟩
    · rw [h1, har2, h7]
    · rw [h1, har2, h18]
  have hS2_ok : ∀ a ∈ S2, ∀ p, p.Prime → p * p ∣ a * b + 1 → p ≠ 2 ∧ p ≠ 5 := by
    intro a ha p _ hd
    have ⟨_, ⟨har1, ha4⟩, _⟩ := Finset.mem_filter.mp ha
    refine ⟨fun h2 => ?_, fun h5 => ?_⟩
    · subst h2
      apply not_four_dvd_of_even_or_same_odd (a := a) (b := b) _ hd
      rcases ha4 with har | hae
      · rcases hr with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl ⟨har, hbr⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨har, hbr⟩))
      · exact Or.inr (Or.inl hae)
    · subst h5
      have ha718 : a % 25 = 7 ∨ a % 25 = 18 := by rcases hr12 with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> omega
      exact not_25_dvd_of_isStar_7_18 ha718 hstar hd
  have hS3_ok : ∀ a ∈ S3, ∀ p, p.Prime → p * p ∣ a * b' + 1 → p ≠ 2 ∧ p ≠ 5 := by
    intro a ha p hp hd
    refine ⟨fun h2 => E.not_sq_dvd_of_dvd (h2 ▸ hp) hb'_even (h2 ▸ hd), fun h5 => ?_⟩
    subst h5
    have := Nat.mod_eq_zero_of_dvd hd
    have := hS3_mod2 a ha
    omega
  -- List of 3 residues mod 100 for `a % 25 = r₁ ∧ (a % 4 = r ∨ a % 2 = 0)`
  let rs2 : List ℕ :=
    [(Nat.chineseRemainder (by decide : Nat.Coprime 25 4) r₁ r).val % 100,
     (Nat.chineseRemainder (by decide : Nat.Coprime 25 4) r₁ 0).val % 100,
     (Nat.chineseRemainder (by decide : Nat.Coprime 25 4) r₁ 2).val % 100]
  have hS2_mod : ∀ a ∈ S2, a ∈ Icc 1 N ∧ ∃ r0 ∈ rs2, a % 100 = r0 := by
    intro a ha
    have ⟨haI, ⟨har1, ha4⟩, _⟩ := Finset.mem_filter.mp ha
    refine ⟨haI, ?_⟩
    have hcrt_hit : ∀ t < 4, a % 4 = t →
        a % 100 = (Nat.chineseRemainder (by decide : Nat.Coprime 25 4) r₁ t).val % 100 := by
      intro t ht hat
      let hx := Nat.chineseRemainder (by decide : Nat.Coprime 25 4) r₁ t
      have hm25 : a ≡ hx.val [MOD 25] := by
        have h1 : a ≡ r₁ [MOD 25] := by change a % 25 = r₁ % 25; rw [har1, Nat.mod_eq_of_lt (by rcases hr12 with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> omega)]
        exact h1.trans hx.property.1.symm
      have hm4 : a ≡ hx.val [MOD 4] := by
        have h1 : a ≡ t [MOD 4] := by change a % 4 = t % 4; rw [hat, Nat.mod_eq_of_lt ht]
        exact h1.trans hx.property.2.symm
      exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 25 4)).mp ⟨hm25, hm4⟩
    rcases ha4 with har | hae
    · exact ⟨_, by simp [rs2], hcrt_hit r (by omega) har⟩
    · have : a % 4 = 0 ∨ a % 4 = 2 := by omega
      rcases this with h0 | h2
      · exact ⟨_, by simp [rs2], hcrt_hit 0 (by decide) h0⟩
      · exact ⟨_, by simp [rs2], hcrt_hit 2 (by decide) h2⟩
  -- Assemble real bound and conclude via `c7_lower`
  suffices hsumR : ((((Icc 1 N).filter (fun a => a % 25 = r₁ ∧ a % 4 = 4 - r)).card : ℕ) : ℝ) +
      (S2.card : ℝ) + (S3.card : ℝ) + (S4.card : ℝ) ≤ (N : ℝ) / 25 - 2 by
    have hN7 : (N : ℝ) / 25 - 2 ≤ (((N - 7) / 25 : ℕ) : ℝ) := by
      have h1 : N - 7 < ((N - 7) / 25) * 25 + 25 := Nat.lt_div_mul_add (by decide)
      have h2 : (N : ℝ) - 7 ≤ (((N - 7) / 25 * 25 + 25 : ℕ) : ℝ) := by
        have hcast : ((N - 7 : ℕ) : ℝ) ≤ (((N - 7) / 25 * 25 + 25 : ℕ) : ℝ) := by exact_mod_cast h1.le
        rw [Nat.cast_sub (by omega)] at hcast; simpa using hcast
      push_cast at h2; linarith
    have hgoalR : ((((Icc 1 N).filter (fun a => a % 25 = r₁ ∧ a % 4 = 4 - r)).card + S2.card + S3.card + S4.card : ℕ) : ℝ) ≤
        (((N - 7) / 25 : ℕ) : ℝ) := by push_cast; linarith
    exact le_trans (by exact_mod_cast hgoalR) hc7
  have hK_bound : ∀ K : ℕ, (K = 40 ∧ N ≤ 40000000 ∨ K = 48 ∧ 40000000 < N) →
      ((((Icc 1 N).filter (fun a => a % 25 = r₁ ∧ a % 4 = 4 - r)).card : ℕ) : ℝ) +
      (S2.card : ℝ) + (S3.card : ℝ) + (S4.card : ℝ) ≤ (N : ℝ) / 25 - 2 := by
    intro K hKspec
    have hKpos : 0 < K := by rcases hKspec with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    have h32 : 32768 ≤ N / K := by rcases hKspec with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    have hpi := pi_NK_real E hKpos h32
    have hsp2 := split_by_small_primes E (K := K) hKpos S2
      (fun a ha => ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.2⟩)
      (fun p => p ≠ 2 ∧ p ≠ 5) hS2_ok
    have hsp3 := split_by_small_primes E (K := K) hKpos S3
      (fun a ha => ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.2⟩)
      (fun p => p ≠ 2 ∧ p ≠ 5) hS3_ok
    let Q2 := (Nat.primesLE (N / K)).filter (fun p => ¬ p ∣ b ∧ p ≠ 2 ∧ p ≠ 5)
    let S2_lg := S2.filter (fun a => ∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)
    let Q3 := (Nat.primesLE (N / K)).filter (fun p => ¬ p ∣ b' ∧ p ≠ 2 ∧ p ≠ 5)
    let S3_lg := S3.filter (fun a => ∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b' + 1)
    have hQ2_card : (Q2.card : ℝ) ≤ ((Nat.primesLE (N / K)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hQ3_card : (Q3.card : ℝ) ≤ ((Nat.primesLE (N / K)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hQ2_sq := primes_sq_le_card E (N := N) Q2 (fun p hp => (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2)
    have hSL2 := E.large_any_odd (K := K) S2_lg hNlo hNhi hb hb_odd hsp2.2
    have hSL3 := E.large_mod25_even (K := K) S3_lg hNlo hNhi hb' hb'_even hb'_no5 (fun a ha => by
      have ⟨haI, hex, hno⟩ := hsp3.2 a ha
      exact ⟨haI, hS3_mod2 a (Finset.mem_filter.mp ha).1, hex, hno⟩)
    have hQ3_sum : ((∑ p ∈ Q3, (S3.filter (fun a => p * p ∣ a * b' + 1)).card : ℕ) : ℝ) ≤
        (1 / 25 : ℝ) * (N : ℝ) * (1632 / 10000 : ℝ) + (Q3.card : ℝ) := by
      have h := sum_Q_classes_le E (M := 25) (by decide) (by decide) [r₂] (by simp) S3
        (fun a ha => ⟨(Finset.mem_filter.mp ha).1, r₂, by simp, (Finset.mem_filter.mp ha).2.1⟩)
        Q3 (fun p hp => by have ⟨hm, hnb, h2, h5⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h2, h5, hnb⟩)
        Q3.card (Finset.card_le_card (Finset.filter_subset _ _))
      simpa using h
    have hS2R : (S2.card : ℝ) ≤ ((∑ p ∈ Q2, (S2.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) + (S2_lg.card : ℝ) := by
      exact_mod_cast hsp2.1
    have hS3R : (S3.card : ℝ) ≤ ((∑ p ∈ Q3, (S3.filter (fun a => p * p ∣ a * b' + 1)).card : ℕ) : ℝ) + (S3_lg.card : ℝ) := by
      exact_mod_cast hsp3.1
    have hV4 := vCount_mod4_le E hNlo hNhi hr
    rcases hKspec with ⟨rfl, hN40⟩ | ⟨rfl, hN40⟩
    · by_cases hN10 : N ≤ 10000000
      · have hQ2_s := sum_Q_classes_le E (M := 100) (by decide) (dvd_refl 100) rs2 (by simp [rs2]) S2 hS2_mod
          Q2 (fun p hp => by have ⟨hm, hnb, h2, h5⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h2, h5, hnb⟩)
          446 (hQ2_sq.1 hN10)
        simp only [rs2, List.length_cons, List.length_nil] at hQ2_s
        have hR2 : (S2_lg.card : ℝ) ≤ 8240 := by exact_mod_cast hSL2.1 hN10 rfl
        have hR3 : (S3_lg.card : ℝ) ≤ 8896 := by exact_mod_cast hSL3.1 hN10 rfl
        have hS4R := hV4.1 hN10
        have hNloR : (5000000 : ℝ) < N := by exact_mod_cast hNlo
        norm_num [-Nat.cast_sum] at hQ2_s ⊢
        linarith
      · have hQ2_s := sum_Q_classes_le E (M := 100) (by decide) (dvd_refl 100) rs2 (by simp [rs2]) S2 hS2_mod
          Q2 (fun p hp => by have ⟨hm, hnb, h2, h5⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h2, h5, hnb⟩)
          1028 (hQ2_sq.2.1 hN40)
        simp only [rs2, List.length_cons, List.length_nil] at hQ2_s
        have hR2 : (S2_lg.card : ℝ) ≤ 16480 := by exact_mod_cast hSL2.2.1 hN40 rfl
        have hR3 : (S3_lg.card : ℝ) ≤ 17792 := by exact_mod_cast hSL3.2.1 hN40 rfl
        have hS4R := hV4.2.1 hN40
        have hN10R : (10000000 : ℝ) < N := by exact_mod_cast (show 10000000 < N by omega)
        norm_num [-Nat.cast_sum] at hQ2_s ⊢
        linarith
    · have hQ2_s := sum_Q_classes_le E (M := 100) (by decide) (dvd_refl 100) rs2 (by simp [rs2]) S2 hS2_mod
        Q2 (fun p hp => by have ⟨hm, hnb, h2, h5⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h2, h5, hnb⟩)
        1900 (hQ2_sq.2.2 hNhi)
      simp only [rs2, List.length_cons, List.length_nil] at hQ2_s
      have hR2 : (S2_lg.card : ℝ) ≤ 46944 := by exact_mod_cast hSL2.2.2 rfl
      have hR3 : (S3_lg.card : ℝ) ≤ 49920 := by exact_mod_cast hSL3.2.2 rfl
      have hS4R := hV4.2.2
      have hN40R : (40000000 : ℝ) < N := by exact_mod_cast hN40
      norm_num [-Nat.cast_sum] at hQ2_s ⊢
      linarith
  by_cases hN40 : N ≤ 40000000
  · exact hK_bound 40 (Or.inl ⟨rfl, hN40⟩)
  · exact hK_bound 48 (Or.inr ⟨rfl, by omega⟩)

/-- Sharp `vCount (IsStar ∧ x % 2 = 1)` bound across `5M < N < 160M` (shares a single `S_large` and `Q_hi`). -/
private lemma vCount_odd_le (E : VerifiedEngine) {N : ℕ} (hNlo : 5000000 < N) (hNhi : N < 160000000) :
    let S := (Finset.Icc 1 N).filter (fun a => ((a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % 2 = 1) ∧ ¬ Squarefree (a * a + 1))
    (N ≤ 10000000 → (S.card : ℝ) ≤ (46 / 100 * (273 / 10000) + 1 / 2 * (1 / 792) : ℝ) * (N : ℝ) +
      1746 + 8 * (((N : ℝ) / 120 - 32768) / 60 + 1) + 3744 + 720 + 509) ∧
    (N ≤ 40000000 → (S.card : ℝ) ≤ (46 / 100 * (273 / 10000) + 1 / 2 * (1 / 792) : ℝ) * (N : ℝ) +
      (2 / 15 : ℝ) * ((N : ℝ) / 120) - 1338 + 3744 + 720 + 941) ∧
    ((S.card : ℝ) ≤ (46 / 100 * (273 / 10000) + 1 / 2 * (1 / 792) : ℝ) * (N : ℝ) +
      (2 / 15 : ℝ) * ((N : ℝ) / 120) - 1338 + 3744 + 720 + 1746) := by
  intro S
  let Q := (Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1 ∧ 13 ≤ p)
  let S_large := S.filter (fun a => ∀ q, q.Prime → 120 * q ≤ N → ¬ q * q ∣ a * a + 1)
  have hsub : S ⊆ (Q.biUnion (fun p => S.filter (fun a => p * p ∣ a * a + 1))) ∪ S_large := by
    intro a ha
    by_cases hsm : ∃ q, q.Prime ∧ 120 * q ≤ N ∧ q * q ∣ a * a + 1
    · obtain ⟨q, hq, h120q, hqd⟩ := hsm
      apply Finset.mem_union_left
      have ⟨hq4, hq13⟩ := E.diag_prime_mod4_ge13 (Finset.mem_filter.mp ha).2.1.1 hq hqd
      have hqle : q ≤ N / 120 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
      exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hqle, hq⟩, hq4, hq13⟩,
        Finset.mem_filter.mpr ⟨ha, hqd⟩⟩
    · push Not at hsm
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, hsm⟩)
  have hScard : S.card ≤ (∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * a + 1)).card) + S_large.card :=
    calc S.card ≤ ((Q.biUnion (fun p => S.filter (fun a => p * p ∣ a * a + 1))) ∪ S_large).card := Finset.card_le_card hsub
      _ ≤ (Q.biUnion (fun p => S.filter (fun a => p * p ∣ a * a + 1))).card + S_large.card := Finset.card_union_le _ _
      _ ≤ (∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * a + 1)).card) + S_large.card := Nat.add_le_add_right Finset.card_biUnion_le _
  have hSL : S_large.card ≤ 3744 := by
    apply E.diag_large_120 S_large hNlo
    intro a ha
    have ⟨haS, hno⟩ := Finset.mem_filter.mp ha
    have ⟨haI, ⟨hstar, _⟩, hnsq⟩ := Finset.mem_filter.mp haS
    obtain ⟨p, hp, hpd⟩ := E.exists_prime_sq_dvd hnsq
    have hbig : N < 120 * p := by by_contra hle; push Not at hle; exact hno p hp hle hpd
    exact ⟨haI, hstar, ⟨p, hp, hbig, hpd⟩, hno⟩
  let Q_le := Q.filter (fun p => p * p ≤ 2 * N)
  let Q_hi := Q.filter (fun p => ¬ p * p ≤ 2 * N)
  let Q_400 := Q_le.filter (fun p => p ≤ 400)
  let Q_mid := Q_le.filter (fun p => ¬ p ≤ 400)
  have hQ_sum : ∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * a + 1)).card =
      (∑ p ∈ Q_400, (S.filter (fun a => p * p ∣ a * a + 1)).card) +
      (∑ p ∈ Q_mid, (S.filter (fun a => p * p ∣ a * a + 1)).card) +
      (∑ p ∈ Q_hi, (S.filter (fun a => p * p ∣ a * a + 1)).card) := by
    rw [← Finset.sum_filter_add_sum_filter_not Q (fun p => p * p ≤ 2 * N),
        ← Finset.sum_filter_add_sum_filter_not Q_le (fun p => p ≤ 400)]
  have hQ_card : Q_mid.card + Q_hi.card ≤ Q.card := by
    have h1 : Q_le.card + Q_hi.card = Q.card := Finset.card_filter_add_card_filter_not _
    have h2 : Q_mid.card ≤ Q_le.card := Finset.card_le_card (Finset.filter_subset _ _)
    omega
  have hQ400_card : Q_400.card ≤ 36 := by
    have hsub400 : Q_400 ⊆ (Nat.primesLE 400).filter (fun p => p % 4 = 1 ∧ 13 ≤ p) := fun p hp => by
      have ⟨hpLe, h400⟩ := Finset.mem_filter.mp hp
      have ⟨hm, h4, h13⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hpLe).1
      exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨h400, (Nat.mem_primesLE.mp hm).2⟩, h4, h13⟩
    exact (Finset.card_le_card hsub400).trans E.pi4_400
  have hQ400_sum : ((∑ p ∈ Q_400, (S.filter (fun a => p * p ∣ a * a + 1)).card : ℕ) : ℝ) ≤
      (46 / 100 : ℝ) * (273 / 10000 : ℝ) * (N : ℝ) + 720 := by
    rw [Nat.cast_sum]
    have hterm : ∀ p ∈ Q_400, ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ) ≤
        (46 / 100 : ℝ) * (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) + 20 := by
      intro p hp
      have ⟨hpLe, _⟩ := Finset.mem_filter.mp hp
      have ⟨hm, _, h13⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hpLe).1
      have hpr := (Nat.mem_primesLE.mp hm).2
      obtain ⟨r₁, r₂, hroots⟩ := E.diag_two_roots hpr (by omega)
      have hpp : 0 < p * p := Nat.mul_pos hpr.pos hpr.pos
      let F := fun r c => (Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % 4 = r ∧ a % (p * p) = c)
      have hsub1 : S.filter (fun a => p * p ∣ a * a + 1) ⊆
          (F 1 (r₁ % (p * p)) ∪ F 3 (r₁ % (p * p))) ∪ (F 1 (r₂ % (p * p)) ∪ F 3 (r₂ % (p * p))) := by
        intro a ha
        have ⟨haS, hpd⟩ := Finset.mem_filter.mp ha
        have ⟨haI, ⟨hstar, ha2⟩, _⟩ := Finset.mem_filter.mp haS
        have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by omega
        rcases hroots a hpd with h1 | h2
        · apply Finset.mem_union_left
          rcases ha4 with h41 | h43
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haI, hstar, h41, by rw [h1, Nat.mod_eq_of_lt (h1 ▸ Nat.mod_lt a hpp)]⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haI, hstar, h43, by rw [h1, Nat.mod_eq_of_lt (h1 ▸ Nat.mod_lt a hpp)]⟩)
        · apply Finset.mem_union_right
          rcases ha4 with h41 | h43
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haI, hstar, h41, by rw [h2, Nat.mod_eq_of_lt (h2 ▸ Nat.mod_lt a hpp)]⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haI, hstar, h43, by rw [h2, Nat.mod_eq_of_lt (h2 ▸ Nat.mod_lt a hpp)]⟩)
      have hleU : (S.filter (fun a => p * p ∣ a * a + 1)).card ≤
          (F 1 (r₁ % (p * p))).card + (F 3 (r₁ % (p * p))).card +
          (F 1 (r₂ % (p * p))).card + (F 3 (r₂ % (p * p))).card := by
        have h1 := (Finset.card_le_card hsub1).trans (Finset.card_union_le _ _)
        have h2 := Finset.card_union_le (F 1 (r₁ % (p * p))) (F 3 (r₁ % (p * p)))
        have h3 := Finset.card_union_le (F 1 (r₂ % (p * p))) (F 3 (r₂ % (p * p)))
        omega
      have hleR : ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ) ≤
          ((F 1 (r₁ % (p * p))).card : ℝ) + ((F 3 (r₁ % (p * p))).card : ℝ) +
          ((F 1 (r₂ % (p * p))).card : ℝ) + ((F 3 (r₂ % (p * p))).card : ℝ) := by exact_mod_cast hleU
      have hr11 := E.card_IsStar_mod4_psq_le (N := N) (r := 1) hpr h13 (by decide) (Nat.mod_lt r₁ hpp)
      have hr31 := E.card_IsStar_mod4_psq_le (N := N) (r := 3) hpr h13 (by decide) (Nat.mod_lt r₁ hpp)
      have hr12 := E.card_IsStar_mod4_psq_le (N := N) (r := 1) hpr h13 (by decide) (Nat.mod_lt r₂ hpp)
      have hr32 := E.card_IsStar_mod4_psq_le (N := N) (r := 3) hpr h13 (by decide) (Nat.mod_lt r₂ hpp)
      linarith [show 4 * ((23 / 100 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2) = (46 / 100 : ℝ) * (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) by ring]
    have hsum400 := E.sum_1m4_le400 Q_400 (fun p hp => by
      have ⟨hpLe, h400⟩ := Finset.mem_filter.mp hp
      have ⟨hm, h4, h13⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hpLe).1
      exact ⟨(Nat.mem_primesLE.mp hm).2, h4, h13, h400⟩)
    have hQ400R : (Q_400.card : ℝ) ≤ 36 := by exact_mod_cast hQ400_card
    calc ∑ p ∈ Q_400, ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ)
        ≤ ∑ p ∈ Q_400, ((46 / 100 : ℝ) * (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) + 20) := Finset.sum_le_sum hterm
      _ = (46 / 100 : ℝ) * (N : ℝ) * (∑ p ∈ Q_400, (2 : ℝ) / (p : ℝ) ^ 2) + 20 * (Q_400.card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [mul_comm]
      _ ≤ (46 / 100 : ℝ) * (273 / 10000 : ℝ) * (N : ℝ) + 720 := by
          have hnn : (0 : ℝ) ≤ (46 / 100 : ℝ) * (N : ℝ) := by positivity
          nlinarith
  have hQmid_sum : ((∑ p ∈ Q_mid, (S.filter (fun a => p * p ∣ a * a + 1)).card : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) * (1 / 792 : ℝ) * (N : ℝ) + 2 * (Q_mid.card : ℝ) := by
    rw [Nat.cast_sum]
    have hterm : ∀ p ∈ Q_mid, ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ) ≤
        (1 / 2 : ℝ) * (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) + 2 := by
      intro p hp
      have ⟨hpLe, _⟩ := Finset.mem_filter.mp hp
      have ⟨hm, _, h13⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hpLe).1
      have hpr := (Nat.mem_primesLE.mp hm).2
      obtain ⟨r₁, r₂, hroots⟩ := E.diag_two_roots hpr (by omega)
      have hcop2 : Nat.Coprime 2 (p * p) := by
        rw [← pow_two]
        exact (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by
          rcases hpr.eq_one_or_self_of_dvd 2 h with h1 | h2 <;> omega)).pow_right 2
      have hsub1 : S.filter (fun a => p * p ∣ a * a + 1) ⊆
          ((Finset.Icc 1 N).filter (fun a => a % 2 = 1 ∧ a % (p * p) = r₁)) ∪
          ((Finset.Icc 1 N).filter (fun a => a % 2 = 1 ∧ a % (p * p) = r₂)) := by
        intro a ha
        have ⟨haS, hpd⟩ := Finset.mem_filter.mp ha
        have ⟨haI, ⟨_, ha2⟩, _⟩ := Finset.mem_filter.mp haS
        rcases hroots a hpd with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haI, ha2, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haI, ha2, h2⟩)
      have hleU : (S.filter (fun a => p * p ∣ a * a + 1)).card ≤ 2 * (N / (2 * (p * p)) + 1) := by
        have h1 := (Finset.card_le_card hsub1).trans (Finset.card_union_le _ _)
        have h2 := E.card_Icc_mod_coprime_le (N := N) (r₁ := 1) (r₂ := r₁) hcop2
        have h3 := E.card_Icc_mod_coprime_le (N := N) (r₁ := 1) (r₂ := r₂) hcop2
        omega
      have hleR : ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ) ≤ 2 * (((N / (2 * (p * p)) : ℕ) : ℝ) + 1) := by
        exact_mod_cast hleU
      have hdiv := nat_div_le_real N (2 * (p * p)) (Nat.mul_pos (by decide) (Nat.mul_pos hpr.pos hpr.pos))
      have heq : 2 * ((N : ℝ) / ((2 * (p * p) : ℕ) : ℝ)) = (1 / 2 : ℝ) * (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) := by
        push_cast; ring
      linarith
    have hsum_gt := E.sum_1m4_gt400 Q_mid (fun p hp => by
      have ⟨hpLe, hgt⟩ := Finset.mem_filter.mp hp
      have ⟨hm, h4, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hpLe).1
      exact ⟨(Nat.mem_primesLE.mp hm).2, h4, by omega⟩)
    calc ∑ p ∈ Q_mid, ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ)
        ≤ ∑ p ∈ Q_mid, ((1 / 2 : ℝ) * (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) + 2) := Finset.sum_le_sum hterm
      _ = (1 / 2 : ℝ) * (N : ℝ) * (∑ p ∈ Q_mid, (2 : ℝ) / (p : ℝ) ^ 2) + 2 * (Q_mid.card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [mul_comm]
      _ ≤ (1 / 2 : ℝ) * (1 / 792 : ℝ) * (N : ℝ) + 2 * (Q_mid.card : ℝ) := by
          have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) * (N : ℝ) := by positivity
          nlinarith
  have hQhi_sum : ∑ p ∈ Q_hi, (S.filter (fun a => p * p ∣ a * a + 1)).card ≤ Q_hi.card := by
    calc ∑ p ∈ Q_hi, (S.filter (fun a => p * p ∣ a * a + 1)).card
        ≤ ∑ _p ∈ Q_hi, 1 := by
          apply Finset.sum_le_sum
          intro p hp
          have ⟨hpQ, hgt⟩ := Finset.mem_filter.mp hp
          have ⟨hm, _, h13⟩ := Finset.mem_filter.mp hpQ
          have hpr := (Nat.mem_primesLE.mp hm).2
          have hsub1 : S.filter (fun a => p * p ∣ a * a + 1) ⊆ (Finset.Icc 1 N).filter (fun a => p * p ∣ a * a + 1) :=
            fun a ha => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1, (Finset.mem_filter.mp ha).2⟩
          exact (Finset.card_le_card hsub1).trans (E.diag_single_root hpr (by omega) (by omega))
      _ = Q_hi.card := by simp
  have hQ_le_pi4 : Q.card ≤ ((Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1)).card :=
    Finset.card_le_card fun p hp => by have ⟨hm, h4, _⟩ := Finset.mem_filter.mp hp; exact Finset.mem_filter.mpr ⟨hm, h4⟩
  have hpi4_cheb : (((Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1)).card : ℝ) ≤
      (2 / 15 : ℝ) * ((N : ℝ) / 120) - 1338 := by
    have h1 := E.pi_32k_mod4 (X := N / 120) (by omega)
    have h1R : (60 : ℝ) * (((Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1)).card : ℝ) + 60 * 1338 ≤
        8 * ((N / 120 : ℕ) : ℝ) := by exact_mod_cast h1
    linarith [nat_div_le_real N 120 (by decide)]
  have hpi4_wheel : (((Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1)).card : ℝ) ≤
      1746 + 8 * (((N : ℝ) / 120 - 32768) / 60 + 1) := by
    have hsubW : (Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1) ⊆
        ((Nat.primesLE 32768).filter (fun p => p % 4 = 1)) ∪
        ((Nat.primesLE (N / 120)).filter (fun p => 32768 < p ∧ p % 4 = 1)) := by
      intro p hp
      have ⟨hm, h4⟩ := Finset.mem_filter.mp hp
      by_cases hgt : 32768 < p
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, hgt, h4⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega, (Nat.mem_primesLE.mp hm).2⟩, h4⟩)
    have hc1 := (Finset.card_le_card hsubW).trans (Finset.card_union_le _ _)
    have hc2 := E.pi4_32768
    have hc3 := E.pi4_wheel60 (X := N / 120) (by omega)
    have hcR : (((Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1)).card : ℝ) ≤
        1746 + 8 * ((((N / 120 - 32768) / 60 : ℕ) : ℝ) + 1) := by
      have : ((Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1)).card ≤
          1746 + 8 * ((N / 120 - 32768) / 60 + 1) := by omega
      exact_mod_cast this
    have hdiv1 := nat_div_le_real (N / 120 - 32768) 60 (by decide)
    have hdiv2 := nat_div_le_real N 120 (by decide)
    have hsub_cast : (((N / 120 - 32768 : ℕ) : ℝ)) = ((N / 120 : ℕ) : ℝ) - 32768 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [hsub_cast] at hdiv1
    linarith
  have hQmid_le_Qle : Q_mid.card ≤ (Q.filter (fun p => p * p ≤ 2 * N)).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hQ4 := primes4_2sq_le_card E (N := N) Q (fun p hp => by
    have ⟨hm, h4, _⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h4⟩)
  have hScardR : (S.card : ℝ) ≤
      ((∑ p ∈ Q_400, (S.filter (fun a => p * p ∣ a * a + 1)).card : ℕ) : ℝ) +
      ((∑ p ∈ Q_mid, (S.filter (fun a => p * p ∣ a * a + 1)).card : ℕ) : ℝ) +
      ((∑ p ∈ Q_hi, (S.filter (fun a => p * p ∣ a * a + 1)).card : ℕ) : ℝ) +
      (S_large.card : ℝ) := by
    have : S.card ≤ (∑ p ∈ Q_400, (S.filter (fun a => p * p ∣ a * a + 1)).card) +
        (∑ p ∈ Q_mid, (S.filter (fun a => p * p ∣ a * a + 1)).card) +
        (∑ p ∈ Q_hi, (S.filter (fun a => p * p ∣ a * a + 1)).card) + S_large.card := by omega
    exact_mod_cast this
  have hQhiR : ((∑ p ∈ Q_hi, (S.filter (fun a => p * p ∣ a * a + 1)).card : ℕ) : ℝ) ≤ (Q_hi.card : ℝ) := by
    exact_mod_cast hQhi_sum
  have hSLR : (S_large.card : ℝ) ≤ 3744 := by exact_mod_cast hSL
  have hQcardR : (Q_mid.card : ℝ) + (Q_hi.card : ℝ) ≤ (((Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1)).card : ℝ) := by
    exact_mod_cast hQ_card.trans hQ_le_pi4
  refine ⟨fun h10 => ?_, fun h40 => ?_, ?_⟩
  · have hm : (Q_mid.card : ℝ) ≤ 509 := by exact_mod_cast hQmid_le_Qle.trans (hQ4.1 h10)
    linarith
  · have hm : (Q_mid.card : ℝ) ≤ 941 := by exact_mod_cast hQmid_le_Qle.trans (hQ4.2.1 h40)
    linarith
  · have hm : (Q_mid.card : ℝ) ≤ 1746 := by exact_mod_cast hQmid_le_Qle.trans (hQ4.2.2 hNhi)
    linarith

/-- Sharp `vCount (IsStar ∧ x % 2 = 0)` bound across `5M < N < 160M` (for Case II). -/
private lemma vCount_even_le (E : VerifiedEngine) {N : ℕ} (hNlo : 5000000 < N) (hNhi : N < 160000000) :
    let S := (Finset.Icc 1 N).filter (fun a => ((a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % 2 = 0) ∧ ¬ Squarefree (a * a + 1))
    (N ≤ 10000000 → (S.card : ℝ) ≤ (1 / 2 * (286 / 10000) : ℝ) * (N : ℝ) +
      1746 + 8 * (((N : ℝ) / 120 - 32768) / 60 + 1) + 3744 + 509) ∧
    (N ≤ 40000000 → (S.card : ℝ) ≤ (1 / 2 * (286 / 10000) : ℝ) * (N : ℝ) +
      (2 / 15 : ℝ) * ((N : ℝ) / 120) - 1338 + 3744 + 941) ∧
    ((S.card : ℝ) ≤ (1 / 2 * (286 / 10000) : ℝ) * (N : ℝ) +
      (2 / 15 : ℝ) * ((N : ℝ) / 120) - 1338 + 3744 + 1746) := by
  intro S
  let Q := (Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1 ∧ 13 ≤ p)
  let S_large := S.filter (fun a => ∀ q, q.Prime → 120 * q ≤ N → ¬ q * q ∣ a * a + 1)
  have hsub : S ⊆ (Q.biUnion (fun p => S.filter (fun a => p * p ∣ a * a + 1))) ∪ S_large := by
    intro a ha
    by_cases hsm : ∃ q, q.Prime ∧ 120 * q ≤ N ∧ q * q ∣ a * a + 1
    · obtain ⟨q, hq, h120q, hqd⟩ := hsm
      apply Finset.mem_union_left
      have ⟨hq4, hq13⟩ := E.diag_prime_mod4_ge13 (Finset.mem_filter.mp ha).2.1.1 hq hqd
      have hqle : q ≤ N / 120 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
      exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hqle, hq⟩, hq4, hq13⟩,
        Finset.mem_filter.mpr ⟨ha, hqd⟩⟩
    · push Not at hsm
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, hsm⟩)
  have hScard : S.card ≤ (∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * a + 1)).card) + S_large.card :=
    calc S.card ≤ ((Q.biUnion (fun p => S.filter (fun a => p * p ∣ a * a + 1))) ∪ S_large).card := Finset.card_le_card hsub
      _ ≤ (Q.biUnion (fun p => S.filter (fun a => p * p ∣ a * a + 1))).card + S_large.card := Finset.card_union_le _ _
      _ ≤ (∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * a + 1)).card) + S_large.card := Nat.add_le_add_right Finset.card_biUnion_le _
  have hSL : S_large.card ≤ 3744 := by
    apply E.diag_large_120 S_large hNlo
    intro a ha
    have ⟨haS, hno⟩ := Finset.mem_filter.mp ha
    have ⟨haI, ⟨hstar, _⟩, hnsq⟩ := Finset.mem_filter.mp haS
    obtain ⟨p, hp, hpd⟩ := E.exists_prime_sq_dvd hnsq
    have hbig : N < 120 * p := by by_contra hle; push Not at hle; exact hno p hp hle hpd
    exact ⟨haI, hstar, ⟨p, hp, hbig, hpd⟩, hno⟩
  let Q_le := Q.filter (fun p => p * p ≤ 2 * N)
  let Q_hi := Q.filter (fun p => ¬ p * p ≤ 2 * N)
  have hQ_sum : ∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * a + 1)).card =
      (∑ p ∈ Q_le, (S.filter (fun a => p * p ∣ a * a + 1)).card) +
      (∑ p ∈ Q_hi, (S.filter (fun a => p * p ∣ a * a + 1)).card) :=
    (Finset.sum_filter_add_sum_filter_not Q (fun p => p * p ≤ 2 * N) _).symm
  have hQ_card : Q_le.card + Q_hi.card = Q.card := Finset.card_filter_add_card_filter_not _
  have hQle_sum : ((∑ p ∈ Q_le, (S.filter (fun a => p * p ∣ a * a + 1)).card : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) * (286 / 10000 : ℝ) * (N : ℝ) + 2 * (Q_le.card : ℝ) := by
    rw [Nat.cast_sum]
    have hterm : ∀ p ∈ Q_le, ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ) ≤
        (1 / 2 : ℝ) * (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) + 2 := by
      intro p hp
      have ⟨hm, _, h13⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
      have hpr := (Nat.mem_primesLE.mp hm).2
      obtain ⟨r₁, r₂, hroots⟩ := E.diag_two_roots hpr (by omega)
      have hcop2 : Nat.Coprime 2 (p * p) := by
        rw [← pow_two]
        exact (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by
          rcases hpr.eq_one_or_self_of_dvd 2 h with h1 | h2 <;> omega)).pow_right 2
      have hsub1 : S.filter (fun a => p * p ∣ a * a + 1) ⊆
          ((Finset.Icc 1 N).filter (fun a => a % 2 = 0 ∧ a % (p * p) = r₁)) ∪
          ((Finset.Icc 1 N).filter (fun a => a % 2 = 0 ∧ a % (p * p) = r₂)) := by
        intro a ha
        have ⟨haS, hpd⟩ := Finset.mem_filter.mp ha
        have ⟨haI, ⟨_, ha2⟩, _⟩ := Finset.mem_filter.mp haS
        rcases hroots a hpd with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haI, ha2, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haI, ha2, h2⟩)
      have hleU : (S.filter (fun a => p * p ∣ a * a + 1)).card ≤ 2 * (N / (2 * (p * p)) + 1) := by
        have h1 := (Finset.card_le_card hsub1).trans (Finset.card_union_le _ _)
        have h2 := E.card_Icc_mod_coprime_le (N := N) (r₁ := 0) (r₂ := r₁) hcop2
        have h3 := E.card_Icc_mod_coprime_le (N := N) (r₁ := 0) (r₂ := r₂) hcop2
        omega
      have hleR : ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ) ≤ 2 * (((N / (2 * (p * p)) : ℕ) : ℝ) + 1) := by
        exact_mod_cast hleU
      have hdiv := nat_div_le_real N (2 * (p * p)) (Nat.mul_pos (by decide) (Nat.mul_pos hpr.pos hpr.pos))
      have heq : 2 * ((N : ℝ) / ((2 * (p * p) : ℕ) : ℝ)) = (1 / 2 : ℝ) * (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) := by
        push_cast; ring
      linarith
    have hsum13 := E.sum_1m4_ge13 Q_le (fun p hp => by
      have ⟨hm, h4, h13⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
      exact ⟨(Nat.mem_primesLE.mp hm).2, h4, h13⟩)
    calc ∑ p ∈ Q_le, ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ)
        ≤ ∑ p ∈ Q_le, ((1 / 2 : ℝ) * (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) + 2) := Finset.sum_le_sum hterm
      _ = (1 / 2 : ℝ) * (N : ℝ) * (∑ p ∈ Q_le, (2 : ℝ) / (p : ℝ) ^ 2) + 2 * (Q_le.card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [mul_comm]
      _ ≤ (1 / 2 : ℝ) * (286 / 10000 : ℝ) * (N : ℝ) + 2 * (Q_le.card : ℝ) := by
          have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) * (N : ℝ) := by positivity
          nlinarith
  have hQhi_sum : ∑ p ∈ Q_hi, (S.filter (fun a => p * p ∣ a * a + 1)).card ≤ Q_hi.card := by
    calc ∑ p ∈ Q_hi, (S.filter (fun a => p * p ∣ a * a + 1)).card
        ≤ ∑ _p ∈ Q_hi, 1 := by
          apply Finset.sum_le_sum
          intro p hp
          have ⟨hpQ, hgt⟩ := Finset.mem_filter.mp hp
          have ⟨hm, _, h13⟩ := Finset.mem_filter.mp hpQ
          have hpr := (Nat.mem_primesLE.mp hm).2
          have hsub1 : S.filter (fun a => p * p ∣ a * a + 1) ⊆ (Finset.Icc 1 N).filter (fun a => p * p ∣ a * a + 1) :=
            fun a ha => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1, (Finset.mem_filter.mp ha).2⟩
          exact (Finset.card_le_card hsub1).trans (E.diag_single_root hpr (by omega) (by omega))
      _ = Q_hi.card := by simp
  have hQ_le_pi4 : Q.card ≤ ((Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1)).card :=
    Finset.card_le_card fun p hp => by have ⟨hm, h4, _⟩ := Finset.mem_filter.mp hp; exact Finset.mem_filter.mpr ⟨hm, h4⟩
  have hpi4_cheb : (((Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1)).card : ℝ) ≤
      (2 / 15 : ℝ) * ((N : ℝ) / 120) - 1338 := by
    have h1 := E.pi_32k_mod4 (X := N / 120) (by omega)
    have h1R : (60 : ℝ) * (((Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1)).card : ℝ) + 60 * 1338 ≤
        8 * ((N / 120 : ℕ) : ℝ) := by exact_mod_cast h1
    linarith [nat_div_le_real N 120 (by decide)]
  have hpi4_wheel : (((Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1)).card : ℝ) ≤
      1746 + 8 * (((N : ℝ) / 120 - 32768) / 60 + 1) := by
    have hsubW : (Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1) ⊆
        ((Nat.primesLE 32768).filter (fun p => p % 4 = 1)) ∪
        ((Nat.primesLE (N / 120)).filter (fun p => 32768 < p ∧ p % 4 = 1)) := by
      intro p hp
      have ⟨hm, h4⟩ := Finset.mem_filter.mp hp
      by_cases hgt : 32768 < p
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, hgt, h4⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega, (Nat.mem_primesLE.mp hm).2⟩, h4⟩)
    have hc1 := (Finset.card_le_card hsubW).trans (Finset.card_union_le _ _)
    have hc2 := E.pi4_32768
    have hc3 := E.pi4_wheel60 (X := N / 120) (by omega)
    have hcR : (((Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1)).card : ℝ) ≤
        1746 + 8 * ((((N / 120 - 32768) / 60 : ℕ) : ℝ) + 1) := by
      have : ((Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1)).card ≤
          1746 + 8 * ((N / 120 - 32768) / 60 + 1) := by omega
      exact_mod_cast this
    have hdiv1 := nat_div_le_real (N / 120 - 32768) 60 (by decide)
    have hdiv2 := nat_div_le_real N 120 (by decide)
    have hsub_cast : (((N / 120 - 32768 : ℕ) : ℝ)) = ((N / 120 : ℕ) : ℝ) - 32768 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [hsub_cast] at hdiv1
    linarith
  have hQ4 := primes4_2sq_le_card E (N := N) Q (fun p hp => by
    have ⟨hm, h4, _⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h4⟩)
  have hScardR : (S.card : ℝ) ≤
      ((∑ p ∈ Q_le, (S.filter (fun a => p * p ∣ a * a + 1)).card : ℕ) : ℝ) +
      ((∑ p ∈ Q_hi, (S.filter (fun a => p * p ∣ a * a + 1)).card : ℕ) : ℝ) +
      (S_large.card : ℝ) := by
    have : S.card ≤ (∑ p ∈ Q_le, (S.filter (fun a => p * p ∣ a * a + 1)).card) +
        (∑ p ∈ Q_hi, (S.filter (fun a => p * p ∣ a * a + 1)).card) + S_large.card := by omega
    exact_mod_cast this
  have hQhiR : ((∑ p ∈ Q_hi, (S.filter (fun a => p * p ∣ a * a + 1)).card : ℕ) : ℝ) ≤ (Q_hi.card : ℝ) := by
    exact_mod_cast hQhi_sum
  have hSLR : (S_large.card : ℝ) ≤ 3744 := by exact_mod_cast hSL
  have hQcardR : (Q_le.card : ℝ) + (Q_hi.card : ℝ) ≤ (((Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1)).card : ℝ) := by
    exact_mod_cast (hQ_card.le.trans hQ_le_pi4)
  refine ⟨fun h10 => ?_, fun h40 => ?_, ?_⟩
  · have hm : (Q_le.card : ℝ) ≤ 509 := by exact_mod_cast hQ4.1 h10
    linarith
  · have hm : (Q_le.card : ℝ) ≤ 941 := by exact_mod_cast hQ4.2.1 h40
    linarith
  · have hm : (Q_le.card : ℝ) ≤ 1746 := by exact_mod_cast hQ4.2.2 hNhi
    linarith

/-- Helper: `a % 25 = r₂₅ ∧ a % 4 = r₄ → a % 100 = crt(r₂₅, r₄) % 100`. -/
private lemma mod100_of_mod25_mod4 {a r25 r4 : ℕ} (h25 : r25 < 25) (h4 : r4 < 4)
    (ha25 : a % 25 = r25) (ha4 : a % 4 = r4) :
    a % 100 = (Nat.chineseRemainder (by decide : Nat.Coprime 25 4) r25 r4).val % 100 := by
  let hx := Nat.chineseRemainder (by decide : Nat.Coprime 25 4) r25 r4
  have hm25 : a ≡ hx.val [MOD 25] :=
    (show a ≡ r25 [MOD 25] by change a % 25 = r25 % 25; rw [ha25, Nat.mod_eq_of_lt h25]).trans hx.property.1.symm
  have hm4 : a ≡ hx.val [MOD 4] :=
    (show a ≡ r4 [MOD 4] by change a % 4 = r4 % 4; rw [ha4, Nat.mod_eq_of_lt h4]).trans hx.property.2.symm
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 25 4)).mp ⟨hm25, hm4⟩

/-- Helper: `(N : ℝ) / 25 - 2 ≤ (((N - 7) / 25 : ℕ) : ℝ)` for `5000000 < N`. -/
private lemma c7_lower_real (E : VerifiedEngine) {N : ℕ} (hNlo : 5000000 < N) {x : ℕ}
    (hx : (x : ℝ) ≤ (N : ℝ) / 25 - 2) : x ≤ ((Icc 1 N).filter (fun a => a % 25 = 7)).card := by
  have hN7 : (N : ℝ) / 25 - 2 ≤ (((N - 7) / 25 : ℕ) : ℝ) := by
    have h1 : N - 7 < ((N - 7) / 25) * 25 + 25 := Nat.lt_div_mul_add (by decide)
    have h2 : (N : ℝ) - 7 ≤ (((N - 7) / 25 * 25 + 25 : ℕ) : ℝ) := by
      have hcast : ((N - 7 : ℕ) : ℝ) ≤ (((N - 7) / 25 * 25 + 25 : ℕ) : ℝ) := by exact_mod_cast h1.le
      rw [Nat.cast_sub (by omega)] at hcast; simpa using hcast
    push_cast at h2; linarith
  have hle : (x : ℝ) ≤ (((N - 7) / 25 : ℕ) : ℝ) := hx.trans hN7
  exact le_trans (by exact_mod_cast hle) (E.c7_lower N)

/-- Case III.2a bound (`r = 1` or `r = 3`). -/
private lemma caseIII2a_bound (E : VerifiedEngine) {N b r : ℕ}
    (hNlo : 5000000 < N) (hNhi : N < 160000000)
    (hb : b ∈ Icc 1 N) (hstar : b % 25 ≠ 7 ∧ b % 25 ≠ 18) (hbr : b % 4 = r) (hr : r = 1 ∨ r = 3) :
    ((Icc 1 N).filter (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = 4 - r)).card +
    ((Icc 1 N).filter (fun a => ((a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = r) ∧ ¬ Squarefree (a * b + 1))).card +
    ((Icc 1 N).filter (fun x => ((x % 25 ≠ 7 ∧ x % 25 ≠ 18) ∧ x % 4 = r) ∧ ¬ Squarefree (x * x + 1))).card ≤
    ((Icc 1 N).filter (fun a => a % 25 = 7)).card := by
  let S1 := (Icc 1 N).filter (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = 4 - r)
  let S2 := (Icc 1 N).filter (fun a => ((a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = r) ∧ ¬ Squarefree (a * b + 1))
  let S3 := (Icc 1 N).filter (fun x => ((x % 25 ≠ 7 ∧ x % 25 ≠ 18) ∧ x % 4 = r) ∧ ¬ Squarefree (x * x + 1))
  have hT1 : S1.card ≤ 2 * (N / 100 + 1) := by
    have hsub : S1 ⊆ ((Icc 1 N).filter (fun a => a % 25 = 7 ∧ a % 4 = 4 - r)) ∪
        ((Icc 1 N).filter (fun a => a % 25 = 18 ∧ a % 4 = 4 - r)) := by
      intro a ha
      have ⟨haI, hor, ha4⟩ := Finset.mem_filter.mp ha
      rcases hor with h7 | h18
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haI, h7, ha4⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haI, h18, ha4⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := E.card_Icc_mod_coprime_le (N := N) (r₁ := 7) (r₂ := 4 - r) (by decide : Nat.Coprime 25 4)
    have h3 := E.card_Icc_mod_coprime_le (N := N) (r₁ := 18) (r₂ := 4 - r) (by decide : Nat.Coprime 25 4)
    omega
  have hT1R : (S1.card : ℝ) ≤ (N : ℝ) / 50 + 2 := by
    have h1 : (S1.card : ℝ) ≤ 2 * (((N / 100 : ℕ) : ℝ) + 1) := by exact_mod_cast hT1
    linarith [nat_div_le_real N 100 (by decide)]
  have hb_odd : ¬ 2 ∣ b := by omega
  have hS2_ok : ∀ a ∈ S2, ∀ p, p.Prime → p * p ∣ a * b + 1 → p ≠ 2 ∧ p ≠ 5 := by
    intro a ha p _ hd
    have ⟨_, ⟨ha718, har⟩, _⟩ := Finset.mem_filter.mp ha
    refine ⟨fun h2 => ?_, fun h5 => ?_⟩
    · subst h2
      apply not_four_dvd_of_even_or_same_odd (a := a) (b := b) _ hd
      rcases hr with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl ⟨har, hbr⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨har, hbr⟩))
    · subst h5; exact not_25_dvd_of_isStar_7_18 ha718 hstar hd
  let rs2 : List ℕ :=
    [(Nat.chineseRemainder (by decide : Nat.Coprime 25 4) 7 r).val % 100,
     (Nat.chineseRemainder (by decide : Nat.Coprime 25 4) 18 r).val % 100]
  have hS2_mod : ∀ a ∈ S2, a ∈ Icc 1 N ∧ ∃ r0 ∈ rs2, a % 100 = r0 := by
    intro a ha
    have ⟨haI, ⟨ha718, har⟩, _⟩ := Finset.mem_filter.mp ha
    refine ⟨haI, ?_⟩
    rcases ha718 with h7 | h18
    · exact ⟨_, by simp [rs2], mod100_of_mod25_mod4 (by decide) (by omega) h7 har⟩
    · exact ⟨_, by simp [rs2], mod100_of_mod25_mod4 (by decide) (by omega) h18 har⟩
  apply c7_lower_real E hNlo
  suffices hsumR : (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) ≤ (N : ℝ) / 25 - 2 by
    push_cast; exact hsumR
  have hK_bound : ∀ K : ℕ, (K = 40 ∧ N ≤ 40000000 ∨ K = 48 ∧ 40000000 < N) →
      (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) ≤ (N : ℝ) / 25 - 2 := by
    intro K hKspec
    have hKpos : 0 < K := by rcases hKspec with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    have h32 : 32768 ≤ N / K := by rcases hKspec with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    have hpi := pi_NK_real E hKpos h32
    have hsp2 := split_by_small_primes E (K := K) hKpos S2
      (fun a ha => ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.2⟩)
      (fun p => p ≠ 2 ∧ p ≠ 5) hS2_ok
    let Q2 := (Nat.primesLE (N / K)).filter (fun p => ¬ p ∣ b ∧ p ≠ 2 ∧ p ≠ 5)
    let S2_lg := S2.filter (fun a => ∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)
    have hQ2_card : (Q2.card : ℝ) ≤ ((Nat.primesLE (N / K)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hQ2_sq := primes_sq_le_card E (N := N) Q2 (fun p hp => (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2)
    have hSL2 := E.large_any_odd (K := K) S2_lg hNlo hNhi hb hb_odd hsp2.2
    have hS2R : (S2.card : ℝ) ≤ ((∑ p ∈ Q2, (S2.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) + (S2_lg.card : ℝ) := by
      exact_mod_cast hsp2.1
    have hV4 := vCount_mod4_le E hNlo hNhi hr
    rcases hKspec with ⟨rfl, hN40⟩ | ⟨rfl, hN40⟩
    · by_cases hN10 : N ≤ 10000000
      · have hQ2_s := sum_Q_classes_le E (M := 100) (by decide) (dvd_refl 100) rs2 (by simp [rs2]) S2 hS2_mod
          Q2 (fun p hp => by have ⟨hm, hnb, h2, h5⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h2, h5, hnb⟩)
          446 (hQ2_sq.1 hN10)
        simp only [rs2, List.length_cons, List.length_nil] at hQ2_s
        have hR2 : (S2_lg.card : ℝ) ≤ 8240 := by exact_mod_cast hSL2.1 hN10 rfl
        have hS3R := hV4.1 hN10
        have hNloR : (5000000 : ℝ) < N := by exact_mod_cast hNlo
        norm_num [-Nat.cast_sum] at hQ2_s ⊢; linarith
      · have hQ2_s := sum_Q_classes_le E (M := 100) (by decide) (dvd_refl 100) rs2 (by simp [rs2]) S2 hS2_mod
          Q2 (fun p hp => by have ⟨hm, hnb, h2, h5⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h2, h5, hnb⟩)
          1028 (hQ2_sq.2.1 hN40)
        simp only [rs2, List.length_cons, List.length_nil] at hQ2_s
        have hR2 : (S2_lg.card : ℝ) ≤ 16480 := by exact_mod_cast hSL2.2.1 hN40 rfl
        have hS3R := hV4.2.1 hN40
        have hN10R : (10000000 : ℝ) < N := by exact_mod_cast (show 10000000 < N by omega)
        norm_num [-Nat.cast_sum] at hQ2_s ⊢; linarith
    · have hQ2_s := sum_Q_classes_le E (M := 100) (by decide) (dvd_refl 100) rs2 (by simp [rs2]) S2 hS2_mod
        Q2 (fun p hp => by have ⟨hm, hnb, h2, h5⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h2, h5, hnb⟩)
        1900 (hQ2_sq.2.2 hNhi)
      simp only [rs2, List.length_cons, List.length_nil] at hQ2_s
      have hR2 : (S2_lg.card : ℝ) ≤ 46944 := by exact_mod_cast hSL2.2.2 rfl
      have hS3R := hV4.2.2
      have hN40R : (40000000 : ℝ) < N := by exact_mod_cast hN40
      norm_num [-Nat.cast_sum] at hQ2_s ⊢; linarith
  by_cases hN40 : N ≤ 40000000
  · exact hK_bound 40 (Or.inl ⟨rfl, hN40⟩)
  · exact hK_bound 48 (Or.inr ⟨rfl, by omega⟩)

/-- Case III.1 bound. -/
private lemma caseIII1_bound (E : VerifiedEngine) {N b₁ b₃ : ℕ}
    (hNlo : 5000000 < N) (hNhi : N < 160000000)
    (hb₁ : b₁ ∈ Icc 1 N) (hstar₁ : b₁ % 25 ≠ 7 ∧ b₁ % 25 ≠ 18) (hmod₁ : b₁ % 4 = 1)
    (hb₃ : b₃ ∈ Icc 1 N) (hstar₃ : b₃ % 25 ≠ 7 ∧ b₃ % 25 ≠ 18) (hmod₃ : b₃ % 4 = 3) :
    ((Icc 1 N).filter (fun a => ((a % 25 = 7 ∨ a % 25 = 18) ∧ (a % 4 = 1 ∨ a % 2 = 0)) ∧ ¬ Squarefree (a * b₁ + 1))).card +
    ((Icc 1 N).filter (fun a => ((a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = 3) ∧ ¬ Squarefree (a * b₃ + 1))).card +
    ((Icc 1 N).filter (fun x => ((x % 25 ≠ 7 ∧ x % 25 ≠ 18) ∧ x % 2 = 1) ∧ ¬ Squarefree (x * x + 1))).card ≤
    ((Icc 1 N).filter (fun a => a % 25 = 7)).card := by
  let S1 := (Icc 1 N).filter (fun a => ((a % 25 = 7 ∨ a % 25 = 18) ∧ (a % 4 = 1 ∨ a % 2 = 0)) ∧ ¬ Squarefree (a * b₁ + 1))
  let S2 := (Icc 1 N).filter (fun a => ((a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = 3) ∧ ¬ Squarefree (a * b₃ + 1))
  let S3 := (Icc 1 N).filter (fun x => ((x % 25 ≠ 7 ∧ x % 25 ≠ 18) ∧ x % 2 = 1) ∧ ¬ Squarefree (x * x + 1))
  have hb₁_odd : ¬ 2 ∣ b₁ := by omega
  have hb₃_odd : ¬ 2 ∣ b₃ := by omega
  have hS1_ok : ∀ a ∈ S1, ∀ p, p.Prime → p * p ∣ a * b₁ + 1 → p ≠ 2 ∧ p ≠ 5 := by
    intro a ha p _ hd
    have ⟨_, ⟨ha718, ha4⟩, _⟩ := Finset.mem_filter.mp ha
    refine ⟨fun h2 => ?_, fun h5 => ?_⟩
    · subst h2
      apply not_four_dvd_of_even_or_same_odd (a := a) (b := b₁) _ hd
      rcases ha4 with h1 | he
      · exact Or.inr (Or.inr (Or.inl ⟨h1, hmod₁⟩))
      · exact Or.inr (Or.inl he)
    · subst h5; exact not_25_dvd_of_isStar_7_18 ha718 hstar₁ hd
  have hS2_ok : ∀ a ∈ S2, ∀ p, p.Prime → p * p ∣ a * b₃ + 1 → p ≠ 2 ∧ p ≠ 5 := by
    intro a ha p _ hd
    have ⟨_, ⟨ha718, ha3⟩, _⟩ := Finset.mem_filter.mp ha
    refine ⟨fun h2 => ?_, fun h5 => ?_⟩
    · subst h2
      exact not_four_dvd_of_even_or_same_odd (a := a) (b := b₃) (Or.inr (Or.inr (Or.inr ⟨ha3, hmod₃⟩))) hd
    · subst h5; exact not_25_dvd_of_isStar_7_18 ha718 hstar₃ hd
  let crt := fun r25 r4 => (Nat.chineseRemainder (by decide : Nat.Coprime 25 4) r25 r4).val % 100
  let rs1 : List ℕ := [crt 7 1, crt 7 0, crt 7 2, crt 18 1, crt 18 0, crt 18 2]
  let rs2 : List ℕ := [crt 7 3, crt 18 3]
  have hS1_mod : ∀ a ∈ S1, a ∈ Icc 1 N ∧ ∃ r0 ∈ rs1, a % 100 = r0 := by
    intro a ha
    have ⟨haI, ⟨ha718, ha4⟩, _⟩ := Finset.mem_filter.mp ha
    refine ⟨haI, ?_⟩
    have ha4' : a % 4 = 1 ∨ a % 4 = 0 ∨ a % 4 = 2 := by omega
    rcases ha718 with h7 | h18
    · rcases ha4' with h1 | h0 | h2
      · exact ⟨_, by simp [rs1, crt], mod100_of_mod25_mod4 (by decide) (by decide) h7 h1⟩
      · exact ⟨_, by simp [rs1, crt], mod100_of_mod25_mod4 (by decide) (by decide) h7 h0⟩
      · exact ⟨_, by simp [rs1, crt], mod100_of_mod25_mod4 (by decide) (by decide) h7 h2⟩
    · rcases ha4' with h1 | h0 | h2
      · exact ⟨_, by simp [rs1, crt], mod100_of_mod25_mod4 (by decide) (by decide) h18 h1⟩
      · exact ⟨_, by simp [rs1, crt], mod100_of_mod25_mod4 (by decide) (by decide) h18 h0⟩
      · exact ⟨_, by simp [rs1, crt], mod100_of_mod25_mod4 (by decide) (by decide) h18 h2⟩
  have hS2_mod : ∀ a ∈ S2, a ∈ Icc 1 N ∧ ∃ r0 ∈ rs2, a % 100 = r0 := by
    intro a ha
    have ⟨haI, ⟨ha718, ha3⟩, _⟩ := Finset.mem_filter.mp ha
    refine ⟨haI, ?_⟩
    rcases ha718 with h7 | h18
    · exact ⟨_, by simp [rs2, crt], mod100_of_mod25_mod4 (by decide) (by decide) h7 ha3⟩
    · exact ⟨_, by simp [rs2, crt], mod100_of_mod25_mod4 (by decide) (by decide) h18 ha3⟩
  apply c7_lower_real E hNlo
  suffices hsumR : (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) ≤ (N : ℝ) / 25 - 2 by
    push_cast; exact hsumR
  have hK_bound : ∀ K : ℕ, (K = 40 ∧ N ≤ 40000000 ∨ K = 48 ∧ 40000000 < N) →
      (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) ≤ (N : ℝ) / 25 - 2 := by
    intro K hKspec
    have hKpos : 0 < K := by rcases hKspec with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    have h32 : 32768 ≤ N / K := by rcases hKspec with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    have hpi := pi_NK_real E hKpos h32
    have hsp1 := split_by_small_primes E (K := K) hKpos S1
      (fun a ha => ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.2⟩)
      (fun p => p ≠ 2 ∧ p ≠ 5) hS1_ok
    have hsp2 := split_by_small_primes E (K := K) hKpos S2
      (fun a ha => ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.2⟩)
      (fun p => p ≠ 2 ∧ p ≠ 5) hS2_ok
    let Q1 := (Nat.primesLE (N / K)).filter (fun p => ¬ p ∣ b₁ ∧ p ≠ 2 ∧ p ≠ 5)
    let S1_lg := S1.filter (fun a => ∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b₁ + 1)
    let Q2 := (Nat.primesLE (N / K)).filter (fun p => ¬ p ∣ b₃ ∧ p ≠ 2 ∧ p ≠ 5)
    let S2_lg := S2.filter (fun a => ∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b₃ + 1)
    have hQ1_card : (Q1.card : ℝ) ≤ ((Nat.primesLE (N / K)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hQ2_card : (Q2.card : ℝ) ≤ ((Nat.primesLE (N / K)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hQ1_sq := primes_sq_le_card E (N := N) Q1 (fun p hp => (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2)
    have hQ2_sq := primes_sq_le_card E (N := N) Q2 (fun p hp => (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2)
    have hSL1 := E.large_any_odd (K := K) S1_lg hNlo hNhi hb₁ hb₁_odd hsp1.2
    have hSL2 := E.large_any_odd (K := K) S2_lg hNlo hNhi hb₃ hb₃_odd hsp2.2
    have hS1R : (S1.card : ℝ) ≤ ((∑ p ∈ Q1, (S1.filter (fun a => p * p ∣ a * b₁ + 1)).card : ℕ) : ℝ) + (S1_lg.card : ℝ) := by
      exact_mod_cast hsp1.1
    have hS2R : (S2.card : ℝ) ≤ ((∑ p ∈ Q2, (S2.filter (fun a => p * p ∣ a * b₃ + 1)).card : ℕ) : ℝ) + (S2_lg.card : ℝ) := by
      exact_mod_cast hsp2.1
    have hVodd := vCount_odd_le E hNlo hNhi
    rcases hKspec with ⟨rfl, hN40⟩ | ⟨rfl, hN40⟩
    · by_cases hN10 : N ≤ 10000000
      · have hQ1_s := sum_Q_classes_le E (M := 100) (by decide) (dvd_refl 100) rs1 (by simp [rs1]) S1 hS1_mod
          Q1 (fun p hp => by have ⟨hm, hnb, h2, h5⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h2, h5, hnb⟩)
          446 (hQ1_sq.1 hN10)
        have hQ2_s := sum_Q_classes_le E (M := 100) (by decide) (dvd_refl 100) rs2 (by simp [rs2]) S2 hS2_mod
          Q2 (fun p hp => by have ⟨hm, hnb, h2, h5⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h2, h5, hnb⟩)
          446 (hQ2_sq.1 hN10)
        simp only [rs1, rs2, List.length_cons, List.length_nil] at hQ1_s hQ2_s
        have hR1 : (S1_lg.card : ℝ) ≤ 8240 := by exact_mod_cast hSL1.1 hN10 rfl
        have hR2 : (S2_lg.card : ℝ) ≤ 8240 := by exact_mod_cast hSL2.1 hN10 rfl
        have hS3R := hVodd.1 hN10
        have hNloR : (5000000 : ℝ) < N := by exact_mod_cast hNlo
        norm_num [-Nat.cast_sum] at hQ1_s hQ2_s ⊢; linarith
      · have hQ1_s := sum_Q_classes_le E (M := 100) (by decide) (dvd_refl 100) rs1 (by simp [rs1]) S1 hS1_mod
          Q1 (fun p hp => by have ⟨hm, hnb, h2, h5⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h2, h5, hnb⟩)
          1028 (hQ1_sq.2.1 hN40)
        have hQ2_s := sum_Q_classes_le E (M := 100) (by decide) (dvd_refl 100) rs2 (by simp [rs2]) S2 hS2_mod
          Q2 (fun p hp => by have ⟨hm, hnb, h2, h5⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h2, h5, hnb⟩)
          1028 (hQ2_sq.2.1 hN40)
        simp only [rs1, rs2, List.length_cons, List.length_nil] at hQ1_s hQ2_s
        have hR1 : (S1_lg.card : ℝ) ≤ 16480 := by exact_mod_cast hSL1.2.1 hN40 rfl
        have hR2 : (S2_lg.card : ℝ) ≤ 16480 := by exact_mod_cast hSL2.2.1 hN40 rfl
        have hS3R := hVodd.2.1 hN40
        have hN10R : (10000000 : ℝ) < N := by exact_mod_cast (show 10000000 < N by omega)
        norm_num [-Nat.cast_sum] at hQ1_s hQ2_s ⊢; linarith
    · have hQ1_s := sum_Q_classes_le E (M := 100) (by decide) (dvd_refl 100) rs1 (by simp [rs1]) S1 hS1_mod
        Q1 (fun p hp => by have ⟨hm, hnb, h2, h5⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h2, h5, hnb⟩)
        1900 (hQ1_sq.2.2 hNhi)
      have hQ2_s := sum_Q_classes_le E (M := 100) (by decide) (dvd_refl 100) rs2 (by simp [rs2]) S2 hS2_mod
        Q2 (fun p hp => by have ⟨hm, hnb, h2, h5⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h2, h5, hnb⟩)
        1900 (hQ2_sq.2.2 hNhi)
      simp only [rs1, rs2, List.length_cons, List.length_nil] at hQ1_s hQ2_s
      have hR1 : (S1_lg.card : ℝ) ≤ 46944 := by exact_mod_cast hSL1.2.2 rfl
      have hR2 : (S2_lg.card : ℝ) ≤ 46944 := by exact_mod_cast hSL2.2.2 rfl
      have hS3R := hVodd.2.2
      have hN40R : (40000000 : ℝ) < N := by exact_mod_cast hN40
      norm_num [-Nat.cast_sum] at hQ1_s hQ2_s ⊢; linarith
  by_cases hN40 : N ≤ 40000000
  · exact hK_bound 40 (Or.inl ⟨rfl, hN40⟩)
  · exact hK_bound 48 (Or.inr ⟨rfl, by omega⟩)

/-- Case II bound. -/
private lemma caseII_bound (E : VerifiedEngine) {N b : ℕ}
    (hNlo : 5000000 < N) (hNhi : N < 160000000)
    (hb : b ∈ Icc 1 N) (hstar : b % 25 ≠ 7 ∧ b % 25 ≠ 18) (hbe : b % 2 = 0) :
    ((Icc 1 N).filter (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ ¬ Squarefree (a * b + 1))).card +
    ((Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % 2 = 0 ∧ ¬ Squarefree (a * b + 1) ∧ ¬ Squarefree (a * a + 1))).card ≤
    ((Icc 1 N).filter (fun a => a % 25 = 7)).card := by
  let S1 := (Icc 1 N).filter (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ ¬ Squarefree (a * b + 1))
  let S2 := (Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % 2 = 0 ∧ ¬ Squarefree (a * b + 1) ∧ ¬ Squarefree (a * a + 1))
  let S2' := (Icc 1 N).filter (fun a => ((a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % 2 = 0) ∧ ¬ Squarefree (a * a + 1))
  have hS2_le : (S2.card : ℝ) ≤ (S2'.card : ℝ) := by
    exact_mod_cast Finset.card_le_card fun a ha => by
      have ⟨haI, hst, hae, _, hns⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨haI, ⟨hst, hae⟩, hns⟩
  have hb_even : 2 ∣ b := Nat.dvd_of_mod_eq_zero hbe
  have hS1_ok : ∀ a ∈ S1, ∀ p, p.Prime → p * p ∣ a * b + 1 → p ≠ 2 ∧ p ≠ 5 := by
    intro a ha p hp hd
    have ⟨_, ha718, _⟩ := Finset.mem_filter.mp ha
    exact ⟨fun h2 => E.not_sq_dvd_of_dvd (h2 ▸ hp) hb_even (h2 ▸ hd),
           fun h5 => not_25_dvd_of_isStar_7_18 ha718 hstar (by subst h5; exact hd)⟩
  have hS1_mod : ∀ a ∈ S1, a ∈ Icc 1 N ∧ ∃ r0 ∈ ([7, 18] : List ℕ), a % 25 = r0 := by
    intro a ha
    have ⟨haI, ha718, _⟩ := Finset.mem_filter.mp ha
    refine ⟨haI, ?_⟩
    rcases ha718 with h7 | h18
    · exact ⟨7, by simp, h7⟩
    · exact ⟨18, by simp, h18⟩
  apply c7_lower_real E hNlo
  suffices hsumR : (S1.card : ℝ) + (S2'.card : ℝ) ≤ (N : ℝ) / 25 - 2 by
    push_cast; linarith
  have hK_bound : ∀ K : ℕ, (K = 40 ∧ N ≤ 40000000 ∨ K = 48 ∧ 40000000 < N) →
      (S1.card : ℝ) + (S2'.card : ℝ) ≤ (N : ℝ) / 25 - 2 := by
    intro K hKspec
    have hKpos : 0 < K := by rcases hKspec with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    have h32 : 32768 ≤ N / K := by rcases hKspec with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    have hpi := pi_NK_real E hKpos h32
    have hsp1 := split_by_small_primes E (K := K) hKpos S1
      (fun a ha => ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.2⟩)
      (fun p => p ≠ 2 ∧ p ≠ 5) hS1_ok
    let Q1 := (Nat.primesLE (N / K)).filter (fun p => ¬ p ∣ b ∧ p ≠ 2 ∧ p ≠ 5)
    let S1_lg := S1.filter (fun a => ∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)
    have hQ1_card : (Q1.card : ℝ) ≤ ((Nat.primesLE (N / K)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hQ1_sq := primes_sq_le_card E (N := N) Q1 (fun p hp => (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2)
    have hSL1 := E.large_any_even (K := K) S1_lg hNlo hNhi hb hb_even hsp1.2
    have hS1R : (S1.card : ℝ) ≤ ((∑ p ∈ Q1, (S1.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) + (S1_lg.card : ℝ) := by
      exact_mod_cast hsp1.1
    have hVev := vCount_even_le E hNlo hNhi
    rcases hKspec with ⟨rfl, hN40⟩ | ⟨rfl, hN40⟩
    · by_cases hN10 : N ≤ 10000000
      · have hQ1_s := sum_Q_classes_le E (M := 25) (by decide) (by decide) [7, 18] (by simp) S1 hS1_mod
          Q1 (fun p hp => by have ⟨hm, hnb, h2, h5⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h2, h5, hnb⟩)
          446 (hQ1_sq.1 hN10)
        simp only [List.length_cons, List.length_nil] at hQ1_s
        have hR1 : (S1_lg.card : ℝ) ≤ 12416 := by exact_mod_cast hSL1.1 hN10 rfl
        have hS2R := hVev.1 hN10
        have hNloR : (5000000 : ℝ) < N := by exact_mod_cast hNlo
        norm_num [-Nat.cast_sum] at hQ1_s ⊢; linarith
      · have hQ1_s := sum_Q_classes_le E (M := 25) (by decide) (by decide) [7, 18] (by simp) S1 hS1_mod
          Q1 (fun p hp => by have ⟨hm, hnb, h2, h5⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h2, h5, hnb⟩)
          1028 (hQ1_sq.2.1 hN40)
        simp only [List.length_cons, List.length_nil] at hQ1_s
        have hR1 : (S1_lg.card : ℝ) ≤ 24320 := by exact_mod_cast hSL1.2.1 hN40 rfl
        have hS2R := hVev.2.1 hN40
        have hN10R : (10000000 : ℝ) < N := by exact_mod_cast (show 10000000 < N by omega)
        norm_num [-Nat.cast_sum] at hQ1_s ⊢; linarith
    · have hQ1_s := sum_Q_classes_le E (M := 25) (by decide) (by decide) [7, 18] (by simp) S1 hS1_mod
        Q1 (fun p hp => by have ⟨hm, hnb, h2, h5⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h2, h5, hnb⟩)
        1900 (hQ1_sq.2.2 hNhi)
      simp only [List.length_cons, List.length_nil] at hQ1_s
      have hR1 : (S1_lg.card : ℝ) ≤ 66496 := by exact_mod_cast hSL1.2.2 rfl
      have hS2R := hVev.2.2
      have hN40R : (40000000 : ℝ) < N := by exact_mod_cast hN40
      norm_num [-Nat.cast_sum] at hQ1_s ⊢; linarith
  by_cases hN40 : N ≤ 40000000
  · exact hK_bound 40 (Or.inl ⟨rfl, hN40⟩)
  · exact hK_bound 48 (Or.inr ⟨rfl, by omega⟩)

/-- Sharp `vCount (IsStar ∧ ¬ 169 ∣ a^2+1 ∧ ¬ 289 ∣ a^2+1 ∧ ¬ 841 ∣ a^2+1)` bound across `5M < N < 160M`. -/
private lemma vCount_ge37_le (E : VerifiedEngine) {N : ℕ} (hNlo : 5000000 < N) (hNhi : N < 160000000) :
    let S := (Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧
      ¬ 169 ∣ a * a + 1 ∧ ¬ 289 ∣ a * a + 1 ∧ ¬ 841 ∣ a * a + 1 ∧ ¬ Squarefree (a * a + 1))
    (N ≤ 10000000 → (S.card : ℝ) ≤ (23 / 25 * (62 / 10000) + 1 / 792 : ℝ) * (N : ℝ) +
      1746 + 8 * (((N : ℝ) / 120 - 32768) / 60 + 1) + 3744 + 330 + 509) ∧
    (N ≤ 40000000 → (S.card : ℝ) ≤ (23 / 25 * (62 / 10000) + 1 / 792 : ℝ) * (N : ℝ) +
      (2 / 15 : ℝ) * ((N : ℝ) / 120) - 1338 + 3744 + 330 + 941) ∧
    ((S.card : ℝ) ≤ (23 / 25 * (62 / 10000) + 1 / 792 : ℝ) * (N : ℝ) +
      (2 / 15 : ℝ) * ((N : ℝ) / 120) - 1338 + 3744 + 330 + 1746) := by
  intro S
  let Q := (Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1 ∧ 37 ≤ p)
  let S_large := S.filter (fun a => ∀ q, q.Prime → 120 * q ≤ N → ¬ q * q ∣ a * a + 1)
  have hsub : S ⊆ (Q.biUnion (fun p => S.filter (fun a => p * p ∣ a * a + 1))) ∪ S_large := by
    intro a ha
    by_cases hsm : ∃ q, q.Prime ∧ 120 * q ≤ N ∧ q * q ∣ a * a + 1
    · obtain ⟨q, hq, h120q, hqd⟩ := hsm
      apply Finset.mem_union_left
      have ⟨_, hstar, h13n, h17n, h29n, _⟩ := Finset.mem_filter.mp ha
      have ⟨hq4, hq13⟩ := E.diag_prime_mod4_ge13 hstar hq hqd
      have hq37 : 37 ≤ q := by
        by_contra hlt; push Not at hlt
        have : q ≤ 36 := by omega
        interval_cases q <;> first
          | omega
          | exact absurd hq (by decide)
      have hqle : q ≤ N / 120 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
      exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hqle, hq⟩, hq4, hq37⟩,
        Finset.mem_filter.mpr ⟨ha, hqd⟩⟩
    · push Not at hsm
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, hsm⟩)
  have hScard : S.card ≤ (∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * a + 1)).card) + S_large.card :=
    calc S.card ≤ ((Q.biUnion (fun p => S.filter (fun a => p * p ∣ a * a + 1))) ∪ S_large).card := Finset.card_le_card hsub
      _ ≤ (Q.biUnion (fun p => S.filter (fun a => p * p ∣ a * a + 1))).card + S_large.card := Finset.card_union_le _ _
      _ ≤ (∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * a + 1)).card) + S_large.card := Nat.add_le_add_right Finset.card_biUnion_le _
  have hSL : S_large.card ≤ 3744 := by
    apply E.diag_large_120 S_large hNlo
    intro a ha
    have ⟨haS, hno⟩ := Finset.mem_filter.mp ha
    have ⟨haI, hstar, _, _, _, hnsq⟩ := Finset.mem_filter.mp haS
    obtain ⟨p, hp, hpd⟩ := E.exists_prime_sq_dvd hnsq
    have hbig : N < 120 * p := by by_contra hle; push Not at hle; exact hno p hp hle hpd
    exact ⟨haI, hstar, ⟨p, hp, hbig, hpd⟩, hno⟩
  let Q_le := Q.filter (fun p => p * p ≤ 2 * N)
  let Q_hi := Q.filter (fun p => ¬ p * p ≤ 2 * N)
  let Q_400 := Q_le.filter (fun p => p ≤ 400)
  let Q_mid := Q_le.filter (fun p => ¬ p ≤ 400)
  have hQ_sum : ∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * a + 1)).card =
      (∑ p ∈ Q_400, (S.filter (fun a => p * p ∣ a * a + 1)).card) +
      (∑ p ∈ Q_mid, (S.filter (fun a => p * p ∣ a * a + 1)).card) +
      (∑ p ∈ Q_hi, (S.filter (fun a => p * p ∣ a * a + 1)).card) := by
    rw [← Finset.sum_filter_add_sum_filter_not Q (fun p => p * p ≤ 2 * N),
        ← Finset.sum_filter_add_sum_filter_not Q_le (fun p => p ≤ 400)]
  have hQ_card : Q_mid.card + Q_hi.card ≤ Q.card := by
    have h1 : Q_le.card + Q_hi.card = Q.card := Finset.card_filter_add_card_filter_not _
    have h2 : Q_mid.card ≤ Q_le.card := Finset.card_le_card (Finset.filter_subset _ _)
    omega
  have hQ400_card : Q_400.card ≤ 33 := by
    have hsub400 : Q_400 ⊆ (Nat.primesLE 400).filter (fun p => p % 4 = 1 ∧ 37 ≤ p) := fun p hp => by
      have ⟨hpLe, h400⟩ := Finset.mem_filter.mp hp
      have ⟨hm, h4, h37⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hpLe).1
      exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨h400, (Nat.mem_primesLE.mp hm).2⟩, h4, h37⟩
    exact (Finset.card_le_card hsub400).trans E.pi4_37_400
  have hQ400_sum : ((∑ p ∈ Q_400, (S.filter (fun a => p * p ∣ a * a + 1)).card : ℕ) : ℝ) ≤
      (23 / 25 : ℝ) * (62 / 10000 : ℝ) * (N : ℝ) + 330 := by
    rw [Nat.cast_sum]
    have hterm : ∀ p ∈ Q_400, ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ) ≤
        (23 / 25 : ℝ) * (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) + 10 := by
      intro p hp
      have ⟨hpLe, _⟩ := Finset.mem_filter.mp hp
      have ⟨hm, _, h37⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hpLe).1
      have hpr := (Nat.mem_primesLE.mp hm).2
      obtain ⟨r₁, r₂, hroots⟩ := E.diag_two_roots hpr (by omega)
      have hpp : 0 < p * p := Nat.mul_pos hpr.pos hpr.pos
      have hsub1 : S.filter (fun a => p * p ∣ a * a + 1) ⊆
          ((Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % (p * p) = r₁ % (p * p))) ∪
          ((Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % (p * p) = r₂ % (p * p))) := by
        intro a ha
        have ⟨haS, hpd⟩ := Finset.mem_filter.mp ha
        have ⟨haI, hstar, _⟩ := Finset.mem_filter.mp haS
        rcases hroots a hpd with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haI, hstar, by rw [h1, Nat.mod_eq_of_lt (h1 ▸ Nat.mod_lt a hpp)]⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haI, hstar, by rw [h2, Nat.mod_eq_of_lt (h2 ▸ Nat.mod_lt a hpp)]⟩)
      have hleU := (Finset.card_le_card hsub1).trans (Finset.card_union_le _ _)
      have hleR : ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ) ≤
          (((Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % (p * p) = r₁ % (p * p))).card : ℝ) +
          (((Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % (p * p) = r₂ % (p * p))).card : ℝ) := by
        exact_mod_cast hleU
      have hr1 := E.card_IsStar_psq_le (N := N) hpr (by omega) (Nat.mod_lt r₁ hpp)
      have hr2 := E.card_IsStar_psq_le (N := N) hpr (by omega) (Nat.mod_lt r₂ hpp)
      linarith [show 2 * ((23 / 25 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2) = (23 / 25 : ℝ) * (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) by ring]
    have hsum400 := E.sum_1m4_37_400 Q_400 (fun p hp => by
      have ⟨hpLe, h400⟩ := Finset.mem_filter.mp hp
      have ⟨hm, h4, h37⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hpLe).1
      exact ⟨(Nat.mem_primesLE.mp hm).2, h4, h37, h400⟩)
    have hQ400R : (Q_400.card : ℝ) ≤ 33 := by exact_mod_cast hQ400_card
    calc ∑ p ∈ Q_400, ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ)
        ≤ ∑ p ∈ Q_400, ((23 / 25 : ℝ) * (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) + 10) := Finset.sum_le_sum hterm
      _ = (23 / 25 : ℝ) * (N : ℝ) * (∑ p ∈ Q_400, (2 : ℝ) / (p : ℝ) ^ 2) + 10 * (Q_400.card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [mul_comm]
      _ ≤ (23 / 25 : ℝ) * (62 / 10000 : ℝ) * (N : ℝ) + 330 := by
          have hnn : (0 : ℝ) ≤ (23 / 25 : ℝ) * (N : ℝ) := by positivity
          nlinarith
  have hQmid_sum : ((∑ p ∈ Q_mid, (S.filter (fun a => p * p ∣ a * a + 1)).card : ℕ) : ℝ) ≤
      (1 / 792 : ℝ) * (N : ℝ) + 2 * (Q_mid.card : ℝ) := by
    rw [Nat.cast_sum]
    have hterm : ∀ p ∈ Q_mid, ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ) ≤
        (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) + 2 := by
      intro p hp
      have ⟨hpLe, _⟩ := Finset.mem_filter.mp hp
      have ⟨hm, _, h37⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hpLe).1
      have hpr := (Nat.mem_primesLE.mp hm).2
      obtain ⟨r₁, r₂, hroots⟩ := E.diag_two_roots hpr (by omega)
      have hsub1 : S.filter (fun a => p * p ∣ a * a + 1) ⊆
          ((Finset.Icc 1 N).filter (fun a => a % (p * p) = r₁)) ∪
          ((Finset.Icc 1 N).filter (fun a => a % (p * p) = r₂)) := by
        intro a ha
        have ⟨haS, hpd⟩ := Finset.mem_filter.mp ha
        have haI := (Finset.mem_filter.mp haS).1
        rcases hroots a hpd with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haI, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haI, h2⟩)
      have hleU : (S.filter (fun a => p * p ∣ a * a + 1)).card ≤ 2 * (N / (p * p) + 1) := by
        have h1 := (Finset.card_le_card hsub1).trans (Finset.card_union_le _ _)
        have h2 := E.card_Icc_mod_le N (p * p) r₁
        have h3 := E.card_Icc_mod_le N (p * p) r₂
        omega
      have hleR : ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ) ≤ 2 * (((N / (p * p) : ℕ) : ℝ) + 1) := by
        exact_mod_cast hleU
      have hdiv := nat_div_le_real N (p * p) (Nat.mul_pos hpr.pos hpr.pos)
      have heq : 2 * ((N : ℝ) / ((p * p : ℕ) : ℝ)) = (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) := by
        push_cast; ring
      linarith
    have hsum_gt := E.sum_1m4_gt400 Q_mid (fun p hp => by
      have ⟨hpLe, hgt⟩ := Finset.mem_filter.mp hp
      have ⟨hm, h4, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hpLe).1
      exact ⟨(Nat.mem_primesLE.mp hm).2, h4, by omega⟩)
    calc ∑ p ∈ Q_mid, ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ)
        ≤ ∑ p ∈ Q_mid, ((N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) + 2) := Finset.sum_le_sum hterm
      _ = (N : ℝ) * (∑ p ∈ Q_mid, (2 : ℝ) / (p : ℝ) ^ 2) + 2 * (Q_mid.card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [mul_comm]
      _ ≤ (1 / 792 : ℝ) * (N : ℝ) + 2 * (Q_mid.card : ℝ) := by
          have hnn : (0 : ℝ) ≤ (N : ℝ) := by positivity
          nlinarith
  have hQhi_sum : ∑ p ∈ Q_hi, (S.filter (fun a => p * p ∣ a * a + 1)).card ≤ Q_hi.card := by
    calc ∑ p ∈ Q_hi, (S.filter (fun a => p * p ∣ a * a + 1)).card
        ≤ ∑ _p ∈ Q_hi, 1 := by
          apply Finset.sum_le_sum
          intro p hp
          have ⟨hpQ, hgt⟩ := Finset.mem_filter.mp hp
          have ⟨hm, _, h37⟩ := Finset.mem_filter.mp hpQ
          have hpr := (Nat.mem_primesLE.mp hm).2
          have hsub1 : S.filter (fun a => p * p ∣ a * a + 1) ⊆ (Finset.Icc 1 N).filter (fun a => p * p ∣ a * a + 1) :=
            fun a ha => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1, (Finset.mem_filter.mp ha).2⟩
          exact (Finset.card_le_card hsub1).trans (E.diag_single_root hpr (by omega) (by omega))
      _ = Q_hi.card := by simp
  have hQ_le_pi4 : Q.card ≤ ((Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1)).card :=
    Finset.card_le_card fun p hp => by have ⟨hm, h4, _⟩ := Finset.mem_filter.mp hp; exact Finset.mem_filter.mpr ⟨hm, h4⟩
  have hpi4_cheb : (((Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1)).card : ℝ) ≤
      (2 / 15 : ℝ) * ((N : ℝ) / 120) - 1338 := by
    have h1 := E.pi_32k_mod4 (X := N / 120) (by omega)
    have h1R : (60 : ℝ) * (((Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1)).card : ℝ) + 60 * 1338 ≤
        8 * ((N / 120 : ℕ) : ℝ) := by exact_mod_cast h1
    linarith [nat_div_le_real N 120 (by decide)]
  have hpi4_wheel : (((Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1)).card : ℝ) ≤
      1746 + 8 * (((N : ℝ) / 120 - 32768) / 60 + 1) := by
    have hsubW : (Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1) ⊆
        ((Nat.primesLE 32768).filter (fun p => p % 4 = 1)) ∪
        ((Nat.primesLE (N / 120)).filter (fun p => 32768 < p ∧ p % 4 = 1)) := by
      intro p hp
      have ⟨hm, h4⟩ := Finset.mem_filter.mp hp
      by_cases hgt : 32768 < p
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, hgt, h4⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega, (Nat.mem_primesLE.mp hm).2⟩, h4⟩)
    have hc1 := (Finset.card_le_card hsubW).trans (Finset.card_union_le _ _)
    have hc2 := E.pi4_32768
    have hc3 := E.pi4_wheel60 (X := N / 120) (by omega)
    have hcR : (((Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1)).card : ℝ) ≤
        1746 + 8 * ((((N / 120 - 32768) / 60 : ℕ) : ℝ) + 1) := by
      have : ((Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1)).card ≤
          1746 + 8 * ((N / 120 - 32768) / 60 + 1) := by omega
      exact_mod_cast this
    have hdiv1 := nat_div_le_real (N / 120 - 32768) 60 (by decide)
    have hdiv2 := nat_div_le_real N 120 (by decide)
    have hsub_cast : (((N / 120 - 32768 : ℕ) : ℝ)) = ((N / 120 : ℕ) : ℝ) - 32768 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [hsub_cast] at hdiv1
    linarith
  have hQmid_le_Qle : Q_mid.card ≤ (Q.filter (fun p => p * p ≤ 2 * N)).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hQ4 := primes4_2sq_le_card E (N := N) Q (fun p hp => by
    have ⟨hm, h4, _⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h4⟩)
  have hScardR : (S.card : ℝ) ≤
      ((∑ p ∈ Q_400, (S.filter (fun a => p * p ∣ a * a + 1)).card : ℕ) : ℝ) +
      ((∑ p ∈ Q_mid, (S.filter (fun a => p * p ∣ a * a + 1)).card : ℕ) : ℝ) +
      ((∑ p ∈ Q_hi, (S.filter (fun a => p * p ∣ a * a + 1)).card : ℕ) : ℝ) +
      (S_large.card : ℝ) := by
    have : S.card ≤ (∑ p ∈ Q_400, (S.filter (fun a => p * p ∣ a * a + 1)).card) +
        (∑ p ∈ Q_mid, (S.filter (fun a => p * p ∣ a * a + 1)).card) +
        (∑ p ∈ Q_hi, (S.filter (fun a => p * p ∣ a * a + 1)).card) + S_large.card := by omega
    exact_mod_cast this
  have hQhiR : ((∑ p ∈ Q_hi, (S.filter (fun a => p * p ∣ a * a + 1)).card : ℕ) : ℝ) ≤ (Q_hi.card : ℝ) := by
    exact_mod_cast hQhi_sum
  have hSLR : (S_large.card : ℝ) ≤ 3744 := by exact_mod_cast hSL
  have hQcardR : (Q_mid.card : ℝ) + (Q_hi.card : ℝ) ≤ (((Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1)).card : ℝ) := by
    exact_mod_cast hQ_card.trans hQ_le_pi4
  refine ⟨fun h10 => ?_, fun h40 => ?_, ?_⟩
  · have hm : (Q_mid.card : ℝ) ≤ 509 := by exact_mod_cast hQmid_le_Qle.trans (hQ4.1 h10)
    linarith
  · have hm : (Q_mid.card : ℝ) ≤ 941 := by exact_mod_cast hQmid_le_Qle.trans (hQ4.2.1 h40)
    linarith
  · have hm : (Q_mid.card : ℝ) ≤ 1746 := by exact_mod_cast hQmid_le_Qle.trans (hQ4.2.2 hNhi)
    linarith

/-- Helper for Case II: bound `Sp_hit + Sp_miss_5 + ∑ q ∈ Q_sm (q ≠ p), Sp_miss(q)` for `p ∈ {13, 17, 29}`. -/
private lemma caseII_prime_split_le (E : VerifiedEngine) {N b p pi_sq : ℕ}
    (hNlo : 5000000 < N) (hp : p.Prime) (hp13 : 13 ≤ p) (hp29 : p ≤ 29) (hpi_sq : pi_sq ≤ 1900)
    (Sp : Finset ℕ) (hSp : ∀ a ∈ Sp, a ∈ Icc 1 N ∧ (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ p * p ∣ a * a + 1)
    (Q_sm : Finset ℕ) (hQsm : ∀ q ∈ Q_sm, q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ ¬ q ∣ b) (hQsm_card : Q_sm.card ≤ pi_sq) :
    let Sp_hit := Sp.filter (fun a => p * p ∣ a * b + 1)
    let Sp_miss := Sp.filter (fun a => ¬ p * p ∣ a * b + 1)
    (Sp_hit.card : ℝ) + ((Sp_miss.filter (fun a => 25 ∣ a * b + 1)).card : ℝ) +
    ((∑ q ∈ Q_sm, (Sp_miss.filter (fun a => q * q ∣ a * b + 1)).card : ℕ) : ℝ) ≤
      (23 / 25 + 1 / 25 + 1632 / 10000 : ℝ) * ((N : ℝ) / (p : ℝ) ^ 2) + (pi_sq : ℝ) + 6 := by
  intro Sp_hit Sp_miss
  obtain ⟨r₁, r₂, hroots⟩ := E.diag_two_roots hp (by omega)
  have hpp : 0 < p * p := Nat.mul_pos hp.pos hp.pos
  -- Bound a single residue `a % (p*p) = r` for `25 ∣ a*b+1` + `∑ q ∈ Q_sm, q^2 ∣ a*b+1` (when `¬ p^2 ∣ a*b+1`)
  have h_one_root : ∀ (r : ℕ),
      let Sr := Sp_miss.filter (fun a => a % (p * p) = r)
      ((Sr.filter (fun a => 25 ∣ a * b + 1)).card : ℝ) +
      ((∑ q ∈ Q_sm, (Sr.filter (fun a => q * q ∣ a * b + 1)).card : ℕ) : ℝ) ≤
        (1 / 25 + 1632 / 10000 : ℝ) * ((N : ℝ) / (p : ℝ) ^ 2) + (Q_sm.card : ℝ) + 1 := by
    intro r Sr
    have h5_le : ((Sr.filter (fun a => 25 ∣ a * b + 1)).card : ℝ) ≤ (1 / 25 : ℝ) * ((N : ℝ) / (p : ℝ) ^ 2) + 1 := by
      by_cases h5b : 5 ∣ b
      · have hemp : Sr.filter (fun a => 25 ∣ a * b + 1) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro a _ h25; exact E.not_sq_dvd_of_dvd Nat.prime_five h5b h25
        rw [hemp]; simp; positivity
      · obtain ⟨c5, _, hc5⟩ := E.prime_sq_dvd_mul_add_one_iff Nat.prime_five h5b
        have hcop5 : Nat.Coprime (p * p) 25 := by
          rw [← pow_two, show (25 : ℕ) = 5 ^ 2 by decide]
          exact ((hp.coprime_iff_not_dvd.mpr (fun h => by
            rcases Nat.prime_five.eq_one_or_self_of_dvd p h with h1 | h5 <;> omega)).pow_left 2).pow_right 2
        have hsub5 : Sr.filter (fun a => 25 ∣ a * b + 1) ⊆
            (Icc 1 N).filter (fun a => a % (p * p) = r ∧ a % 25 = c5) := fun a ha => by
          have ⟨haSr, h25⟩ := Finset.mem_filter.mp ha
          have ⟨haM, har⟩ := Finset.mem_filter.mp haSr
          exact Finset.mem_filter.mpr ⟨(hSp a (Finset.mem_filter.mp haM).1).1, har, (hc5 a).mp h25⟩
        have hc := (Finset.card_le_card hsub5).trans (E.card_Icc_mod_coprime_le hcop5)
        have hcR : ((Sr.filter (fun a => 25 ∣ a * b + 1)).card : ℝ) ≤ ((N / (p * p * 25) : ℕ) : ℝ) + 1 := by
          exact_mod_cast hc
        have hdiv := nat_div_le_real N (p * p * 25) (Nat.mul_pos hpp (by decide))
        have heq : (N : ℝ) / ((p * p * 25 : ℕ) : ℝ) = (1 / 25 : ℝ) * ((N : ℝ) / (p : ℝ) ^ 2) := by push_cast; ring
        linarith
    have hQ_le : ((∑ q ∈ Q_sm, (Sr.filter (fun a => q * q ∣ a * b + 1)).card : ℕ) : ℝ) ≤
        (1632 / 10000 : ℝ) * ((N : ℝ) / (p : ℝ) ^ 2) + (Q_sm.card : ℝ) := by
      rw [Nat.cast_sum]
      have hterm : ∀ q ∈ Q_sm, ((Sr.filter (fun a => q * q ∣ a * b + 1)).card : ℝ) ≤
          ((N : ℝ) / (p : ℝ) ^ 2) * ((1 : ℝ) / (q : ℝ) ^ 2) + 1 := by
        intro q hq
        have ⟨hqpr, _, _, hqnb⟩ := hQsm q hq
        by_cases hqp : q = p
        · have hemp : Sr.filter (fun a => q * q ∣ a * b + 1) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro a ha hqd
            have haM := (Finset.mem_filter.mp ha).1
            exact (Finset.mem_filter.mp haM).2 (hqp ▸ hqd)
          rw [hemp]; simp; positivity
        · obtain ⟨cq, _, hcq⟩ := E.prime_sq_dvd_mul_add_one_iff hqpr hqnb
          have hcopq : Nat.Coprime (p * p) (q * q) := by
            rw [← pow_two, ← pow_two]
            exact ((hp.coprime_iff_not_dvd.mpr (fun h => by
              rcases hqpr.eq_one_or_self_of_dvd p h with h1 | heq <;> omega)).pow_left 2).pow_right 2
          have hsubq : Sr.filter (fun a => q * q ∣ a * b + 1) ⊆
              (Icc 1 N).filter (fun a => a % (p * p) = r ∧ a % (q * q) = cq) := fun a ha => by
            have ⟨haSr, hqd⟩ := Finset.mem_filter.mp ha
            have ⟨haM, har⟩ := Finset.mem_filter.mp haSr
            exact Finset.mem_filter.mpr ⟨(hSp a (Finset.mem_filter.mp haM).1).1, har, (hcq a).mp hqd⟩
          have hc := (Finset.card_le_card hsubq).trans (E.card_Icc_mod_coprime_le hcopq)
          have hcR : ((Sr.filter (fun a => q * q ∣ a * b + 1)).card : ℝ) ≤ ((N / (p * p * (q * q)) : ℕ) : ℝ) + 1 := by
            exact_mod_cast hc
          have hdiv := nat_div_le_real N (p * p * (q * q)) (Nat.mul_pos hpp (Nat.mul_pos hqpr.pos hqpr.pos))
          have heq : (N : ℝ) / ((p * p * (q * q) : ℕ) : ℝ) = ((N : ℝ) / (p : ℝ) ^ 2) * ((1 : ℝ) / (q : ℝ) ^ 2) := by
            push_cast; ring
          linarith
      have hsum_no25 := E.sum_no25 Q_sm (fun q hq => by
        have ⟨hpr, h2, h5, _⟩ := hQsm q hq; exact ⟨hpr, h2, h5⟩)
      calc ∑ q ∈ Q_sm, ((Sr.filter (fun a => q * q ∣ a * b + 1)).card : ℝ)
          ≤ ∑ q ∈ Q_sm, (((N : ℝ) / (p : ℝ) ^ 2) * ((1 : ℝ) / (q : ℝ) ^ 2) + 1) := Finset.sum_le_sum hterm
        _ = ((N : ℝ) / (p : ℝ) ^ 2) * (∑ q ∈ Q_sm, (1 : ℝ) / (q : ℝ) ^ 2) + (Q_sm.card : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
        _ ≤ (1632 / 10000 : ℝ) * ((N : ℝ) / (p : ℝ) ^ 2) + (Q_sm.card : ℝ) := by
            have hnn : (0 : ℝ) ≤ (N : ℝ) / (p : ℝ) ^ 2 := by positivity
            nlinarith
    linarith
  have hQsmR : (Q_sm.card : ℝ) ≤ (pi_sq : ℝ) := by exact_mod_cast hQsm_card
  by_cases hhit_ne : Sp_hit.Nonempty
  · obtain ⟨a0, ha0⟩ := hhit_ne
    have ⟨ha0Sp, ha0b⟩ := Finset.mem_filter.mp ha0
    have hpb : ¬ p ∣ b := fun h => E.not_sq_dvd_of_dvd hp h ha0b
    obtain ⟨cp, hcp, hcp_iff⟩ := E.prime_sq_dvd_mul_add_one_iff hp hpb
    have hhit_le : (Sp_hit.card : ℝ) ≤ (23 / 25 : ℝ) * ((N : ℝ) / (p : ℝ) ^ 2) + 5 := by
      have hsub : Sp_hit ⊆ (Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % (p * p) = cp) := fun a ha => by
        have ⟨haSp, hab⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨(hSp a haSp).1, (hSp a haSp).2.1, (hcp_iff a).mp hab⟩
      have h1 : (Sp_hit.card : ℝ) ≤ (((Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % (p * p) = cp)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have h2 := E.card_IsStar_psq_le (N := N) hp hp13 hcp
      linarith [show (23 / 25 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2 = (23 / 25 : ℝ) * ((N : ℝ) / (p : ℝ) ^ 2) by ring]
    have hcp_eq : cp = r₁ ∨ cp = r₂ := by
      have h0 := (hcp_iff a0).mp ha0b
      rcases hroots a0 (hSp a0 ha0Sp).2.2 with h1 | h2
      · left; omega
      · right; omega
    have hmiss_single : ∃ r_oth : ℕ, ∀ a ∈ Sp_miss, a % (p * p) = r_oth := by
      rcases hcp_eq with rfl | rfl
      · refine ⟨r₂, fun a ha => ?_⟩
        have ⟨haSp, hnb⟩ := Finset.mem_filter.mp ha
        rcases hroots a (hSp a haSp).2.2 with h1 | h2
        · exact absurd ((hcp_iff a).mpr h1) hnb
        · exact h2
      · refine ⟨r₁, fun a ha => ?_⟩
        have ⟨haSp, hnb⟩ := Finset.mem_filter.mp ha
        rcases hroots a (hSp a haSp).2.2 with h1 | h2
        · exact h1
        · exact absurd ((hcp_iff a).mpr h2) hnb
    obtain ⟨r_oth, hroth⟩ := hmiss_single
    have hSr_eq : Sp_miss.filter (fun a => a % (p * p) = r_oth) = Sp_miss :=
      Finset.filter_true_of_mem hroth
    have h1 := h_one_root r_oth
    rw [hSr_eq] at h1
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hhit_ne
    have hhit0 : (Sp_hit.card : ℝ) = 0 := by simp [hhit_ne]
    let S_r1 := Sp_miss.filter (fun a => a % (p * p) = r₁)
    let S_r2 := Sp_miss.filter (fun a => a % (p * p) = r₂)
    have hsubM : Sp_miss ⊆ S_r1 ∪ S_r2 := fun a ha => by
      have haSp := (Finset.mem_filter.mp ha).1
      rcases hroots a (hSp a haSp).2.2 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, h2⟩)
    have h5_split : (Sp_miss.filter (fun a => 25 ∣ a * b + 1)).card ≤
        (S_r1.filter (fun a => 25 ∣ a * b + 1)).card + (S_r2.filter (fun a => 25 ∣ a * b + 1)).card := by
      have hs : Sp_miss.filter (fun a => 25 ∣ a * b + 1) ⊆
          (S_r1.filter (fun a => 25 ∣ a * b + 1)) ∪ (S_r2.filter (fun a => 25 ∣ a * b + 1)) := fun a ha => by
        have ⟨haM, h25⟩ := Finset.mem_filter.mp ha
        rcases Finset.mem_union.mp (hsubM haM) with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, h25⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h2, h25⟩)
      exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
    have hQ_split : ∑ q ∈ Q_sm, (Sp_miss.filter (fun a => q * q ∣ a * b + 1)).card ≤
        (∑ q ∈ Q_sm, (S_r1.filter (fun a => q * q ∣ a * b + 1)).card) +
        (∑ q ∈ Q_sm, (S_r2.filter (fun a => q * q ∣ a * b + 1)).card) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro q _
      have hs : Sp_miss.filter (fun a => q * q ∣ a * b + 1) ⊆
          (S_r1.filter (fun a => q * q ∣ a * b + 1)) ∪ (S_r2.filter (fun a => q * q ∣ a * b + 1)) := fun a ha => by
        have ⟨haM, hqd⟩ := Finset.mem_filter.mp ha
        rcases Finset.mem_union.mp (hsubM haM) with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, hqd⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h2, hqd⟩)
      exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
    have h5R : ((Sp_miss.filter (fun a => 25 ∣ a * b + 1)).card : ℝ) ≤
        ((S_r1.filter (fun a => 25 ∣ a * b + 1)).card : ℝ) + ((S_r2.filter (fun a => 25 ∣ a * b + 1)).card : ℝ) := by
      exact_mod_cast h5_split
    have hQR : ((∑ q ∈ Q_sm, (Sp_miss.filter (fun a => q * q ∣ a * b + 1)).card : ℕ) : ℝ) ≤
        ((∑ q ∈ Q_sm, (S_r1.filter (fun a => q * q ∣ a * b + 1)).card : ℕ) : ℝ) +
        ((∑ q ∈ Q_sm, (S_r2.filter (fun a => q * q ∣ a * b + 1)).card : ℕ) : ℝ) := by
      exact_mod_cast hQ_split
    have h1 := h_one_root r₁
    have h2 := h_one_root r₂
    have hNp : (5000000 : ℝ) / (29 : ℝ) ^ 2 ≤ (N : ℝ) / (p : ℝ) ^ 2 := by
      have hp_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
      have hp29R : (p : ℝ) ^ 2 ≤ (29 : ℝ) ^ 2 := by
        have : (p : ℝ) ≤ 29 := by exact_mod_cast hp29
        nlinarith
      have hNloR : (5000000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNlo.le
      rw [div_le_div_iff₀ (by norm_num) hp_pos]
      nlinarith
    have hpiR : (pi_sq : ℝ) ≤ 1900 := by exact_mod_cast hpi_sq
    linarith

/-- General Case II bound (covers ALL `IsStar a`, even OR odd, whenever `W` has an even `IsStar b`). -/
private lemma caseII_all_bound (E : VerifiedEngine) {N b : ℕ}
    (hNlo : 5000000 < N) (hNhi : N < 160000000)
    (hb : b ∈ Icc 1 N) (hstar : b % 25 ≠ 7 ∧ b % 25 ≠ 18) (hbe : b % 2 = 0) :
    ((Icc 1 N).filter (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ ¬ Squarefree (a * b + 1))).card +
    ((Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ ¬ Squarefree (a * b + 1) ∧ ¬ Squarefree (a * a + 1))).card ≤
    ((Icc 1 N).filter (fun a => a % 25 = 7)).card := by
  let S1 := (Icc 1 N).filter (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ ¬ Squarefree (a * b + 1))
  let S2 := (Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ ¬ Squarefree (a * b + 1) ∧ ¬ Squarefree (a * a + 1))
  let S13 := S2.filter (fun a => 169 ∣ a * a + 1)
  let S17 := (S2.filter (fun a => ¬ 169 ∣ a * a + 1)).filter (fun a => 289 ∣ a * a + 1)
  let S29 := ((S2.filter (fun a => ¬ 169 ∣ a * a + 1)).filter (fun a => ¬ 289 ∣ a * a + 1)).filter (fun a => 841 ∣ a * a + 1)
  let S_rest := (Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧
    ¬ 169 ∣ a * a + 1 ∧ ¬ 289 ∣ a * a + 1 ∧ ¬ 841 ∣ a * a + 1 ∧ ¬ Squarefree (a * a + 1))
  have hS2_sub : S2 ⊆ ((S13 ∪ S17) ∪ S29) ∪ S_rest := fun a ha => by
    have ⟨haI, hst, _, hns⟩ := Finset.mem_filter.mp ha
    by_cases h13 : 169 ∣ a * a + 1
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, h13⟩)))
    · by_cases h17 : 289 ∣ a * a + 1
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ha, h13⟩, h17⟩)))
      · by_cases h29 : 841 ∣ a * a + 1
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ha, h13⟩, h17⟩, h29⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haI, hst, h13, h17, h29, hns⟩)
  let S13_hit := S13.filter (fun a => 169 ∣ a * b + 1)
  let S13_miss := S13.filter (fun a => ¬ 169 ∣ a * b + 1)
  let S17_hit := S17.filter (fun a => 289 ∣ a * b + 1)
  let S17_miss := S17.filter (fun a => ¬ 289 ∣ a * b + 1)
  let S29_hit := S29.filter (fun a => 841 ∣ a * b + 1)
  let S29_miss := S29.filter (fun a => ¬ 841 ∣ a * b + 1)
  let S_tot := ((S1 ∪ S13_miss) ∪ S17_miss) ∪ S29_miss
  have hS12_le : S1.card + S2.card ≤ S_tot.card + S13_hit.card + S17_hit.card + S29_hit.card + S_rest.card := by
    have h13 : S13.card = S13_hit.card + S13_miss.card := (Finset.card_filter_add_card_filter_not _).symm
    have h17 : S17.card = S17_hit.card + S17_miss.card := (Finset.card_filter_add_card_filter_not _).symm
    have h29 : S29.card = S29_hit.card + S29_miss.card := (Finset.card_filter_add_card_filter_not _).symm
    have hd1 : Disjoint S1 S13_miss := Finset.disjoint_left.mpr fun a ha1 ha2 => by
      have h718 := (Finset.mem_filter.mp ha1).2.1
      have hst := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha2).1).1).2.1
      rcases h718 with h7 | h18
      · exact hst.1 h7
      · exact hst.2 h18
    have hd2 : Disjoint (S1 ∪ S13_miss) S17_miss := Finset.disjoint_left.mpr fun a ha1 ha2 => by
      have ha17 := (Finset.mem_filter.mp ha2).1
      have hno13 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha17).1).2
      have hst := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha17).1).1).2.1
      rcases Finset.mem_union.mp ha1 with h1 | h13
      · rcases (Finset.mem_filter.mp h1).2.1 with h7 | h18
        · exact hst.1 h7
        · exact hst.2 h18
      · exact hno13 (Finset.mem_filter.mp (Finset.mem_filter.mp h13).1).2
    have hd3 : Disjoint ((S1 ∪ S13_miss) ∪ S17_miss) S29_miss := Finset.disjoint_left.mpr fun a ha1 ha2 => by
      have ha29 := (Finset.mem_filter.mp ha2).1
      have hno17 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha29).1).2
      have hno13 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha29).1).1).2
      have hst := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha29).1).1).1).2.1
      rcases Finset.mem_union.mp ha1 with h12 | h17
      · rcases Finset.mem_union.mp h12 with h1 | h13
        · rcases (Finset.mem_filter.mp h1).2.1 with h7 | h18
          · exact hst.1 h7
          · exact hst.2 h18
        · exact hno13 (Finset.mem_filter.mp (Finset.mem_filter.mp h13).1).2
      · exact hno17 (Finset.mem_filter.mp (Finset.mem_filter.mp h17).1).2
    have htot_eq : S_tot.card = S1.card + S13_miss.card + S17_miss.card + S29_miss.card := by
      simp only [S_tot, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
        Finset.card_union_of_disjoint hd1]
    have hS2c : S2.card ≤ S13.card + S17.card + S29.card + S_rest.card := by
      have h1 := (Finset.card_le_card hS2_sub).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le (S13 ∪ S17) S29
      have h3 := Finset.card_union_le S13 S17
      omega
    omega
  have hb_even : 2 ∣ b := Nat.dvd_of_mod_eq_zero hbe
  have hS1_mod : ∀ a ∈ S1, a ∈ Icc 1 N ∧ ∃ r0 ∈ ([7, 18] : List ℕ), a % 25 = r0 := fun a ha => by
    have ⟨haI, ha718, _⟩ := Finset.mem_filter.mp ha
    refine ⟨haI, ?_⟩
    rcases ha718 with h7 | h18
    · exact ⟨7, by simp, h7⟩
    · exact ⟨18, by simp, h18⟩
  have hS1_no5 : ∀ a ∈ S1, ¬ 25 ∣ a * b + 1 := fun a ha h25 =>
    not_25_dvd_of_isStar_7_18 (Finset.mem_filter.mp ha).2.1 hstar h25
  apply c7_lower_real E hNlo
  suffices hsumR : (S_tot.card : ℝ) + (S13_hit.card : ℝ) + (S17_hit.card : ℝ) + (S29_hit.card : ℝ) + (S_rest.card : ℝ) ≤
      (N : ℝ) / 25 - 2 by
    have hle : ((S1.card + S2.card : ℕ) : ℝ) ≤
        (S_tot.card : ℝ) + (S13_hit.card : ℝ) + (S17_hit.card : ℝ) + (S29_hit.card : ℝ) + (S_rest.card : ℝ) := by
      exact_mod_cast hS12_le
    exact hle.trans hsumR
  have hK_bound : ∀ K : ℕ, (K = 40 ∧ N ≤ 40000000 ∨ K = 48 ∧ 40000000 < N) →
      (S_tot.card : ℝ) + (S13_hit.card : ℝ) + (S17_hit.card : ℝ) + (S29_hit.card : ℝ) + (S_rest.card : ℝ) ≤
      (N : ℝ) / 25 - 2 := by
    intro K hKspec
    have hKpos : 0 < K := by rcases hKspec with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    have h32 : 32768 ≤ N / K := by rcases hKspec with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    have hpi := pi_NK_real E hKpos h32
    have hStot_mem : ∀ a ∈ S_tot, a ∈ Icc 1 N ∧ ¬ Squarefree (a * b + 1) := fun a ha => by
      rcases Finset.mem_union.mp ha with h12 | h29
      · rcases Finset.mem_union.mp h12 with h1 | h17
        · rcases Finset.mem_union.mp h1 with ha1 | h13
          · exact ⟨(Finset.mem_filter.mp ha1).1, (Finset.mem_filter.mp ha1).2.2⟩
          · have ha2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h13).1).1
            exact ⟨(Finset.mem_filter.mp ha2).1, (Finset.mem_filter.mp ha2).2.2.1⟩
        · have ha2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h17).1).1).1
          exact ⟨(Finset.mem_filter.mp ha2).1, (Finset.mem_filter.mp ha2).2.2.1⟩
      · have ha2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h29).1).1).1).1
        exact ⟨(Finset.mem_filter.mp ha2).1, (Finset.mem_filter.mp ha2).2.2.1⟩
    let Q := (Nat.primesLE (N / K)).filter (fun p => ¬ p ∣ b ∧ p ≠ 2 ∧ p ≠ 5)
    let Q_sm := Q.filter (fun p => p * p ≤ N)
    let Q_lg := Q.filter (fun p => ¬ p * p ≤ N)
    let S_lg := S_tot.filter (fun a => ∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)
    have hsub_tot : S_tot ⊆ (S_tot.filter (fun a => 25 ∣ a * b + 1)) ∪
        (Q_sm.biUnion (fun q => S_tot.filter (fun a => q * q ∣ a * b + 1))) ∪
        (Q_lg.biUnion (fun q => S_tot.filter (fun a => q * q ∣ a * b + 1))) ∪ S_lg := by
      intro a ha
      by_cases hsm : ∃ q, q.Prime ∧ K * q ≤ N ∧ q * q ∣ a * b + 1
      · obtain ⟨q, hq, hKq, hqd⟩ := hsm
        have hq2 : q ≠ 2 := fun h => E.not_sq_dvd_of_dvd (h ▸ hq) hb_even (h ▸ hqd)
        have hqnb : ¬ q ∣ b := fun h => E.not_sq_dvd_of_dvd hq h hqd
        by_cases hq5 : q = 5
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨ha, by subst hq5; exact hqd⟩)))
        · have hqQ : q ∈ Q := Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr
            ⟨(Nat.le_div_iff_mul_le hKpos).mpr (by rw [mul_comm]; exact hKq), hq⟩, hqnb, hq2, hq5⟩
          by_cases hsq : q * q ≤ N
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨hqQ, hsq⟩, Finset.mem_filter.mpr ⟨ha, hqd⟩⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨hqQ, hsq⟩, Finset.mem_filter.mpr ⟨ha, hqd⟩⟩))
      · push Not at hsm
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, hsm⟩)
    -- Bound S_tot.filter (25 ∣) ≤ S13_miss_5 + S17_miss_5 + S29_miss_5 (since S1 has ¬ 25 ∣)
    have h5_tot : (S_tot.filter (fun a => 25 ∣ a * b + 1)).card ≤
        (S13_miss.filter (fun a => 25 ∣ a * b + 1)).card +
        (S17_miss.filter (fun a => 25 ∣ a * b + 1)).card +
        (S29_miss.filter (fun a => 25 ∣ a * b + 1)).card := by
      have hs : S_tot.filter (fun a => 25 ∣ a * b + 1) ⊆
          ((S13_miss.filter (fun a => 25 ∣ a * b + 1)) ∪ (S17_miss.filter (fun a => 25 ∣ a * b + 1))) ∪
          (S29_miss.filter (fun a => 25 ∣ a * b + 1)) := fun a ha => by
        have ⟨haT, h25⟩ := Finset.mem_filter.mp ha
        rcases Finset.mem_union.mp haT with h12 | h29
        · rcases Finset.mem_union.mp h12 with h1 | h17
          · rcases Finset.mem_union.mp h1 with ha1 | h13
            · exact absurd h25 (hS1_no5 a ha1)
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h13, h25⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h17, h25⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h29, h25⟩)
      have h1 := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le (S13_miss.filter (fun a => 25 ∣ a * b + 1)) (S17_miss.filter (fun a => 25 ∣ a * b + 1))
      omega
    -- Bound ∑ q ∈ Q_sm, S_tot(q) ≤ sum of S1(q) + S13_miss(q) + S17_miss(q) + S29_miss(q)
    have hQsm_tot : ∑ q ∈ Q_sm, (S_tot.filter (fun a => q * q ∣ a * b + 1)).card ≤
        (∑ q ∈ Q_sm, (S1.filter (fun a => q * q ∣ a * b + 1)).card) +
        (∑ q ∈ Q_sm, (S13_miss.filter (fun a => q * q ∣ a * b + 1)).card) +
        (∑ q ∈ Q_sm, (S17_miss.filter (fun a => q * q ∣ a * b + 1)).card) +
        (∑ q ∈ Q_sm, (S29_miss.filter (fun a => q * q ∣ a * b + 1)).card) := by
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro q _
      have hs : S_tot.filter (fun a => q * q ∣ a * b + 1) ⊆
          (((S1.filter (fun a => q * q ∣ a * b + 1)) ∪ (S13_miss.filter (fun a => q * q ∣ a * b + 1))) ∪
            (S17_miss.filter (fun a => q * q ∣ a * b + 1))) ∪ (S29_miss.filter (fun a => q * q ∣ a * b + 1)) := fun a ha => by
        have ⟨haT, hqd⟩ := Finset.mem_filter.mp ha
        rcases Finset.mem_union.mp haT with h12 | h29
        · rcases Finset.mem_union.mp h12 with h1 | h17
          · rcases Finset.mem_union.mp h1 with ha1 | h13
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha1, hqd⟩)))
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h13, hqd⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h17, hqd⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h29, hqd⟩)
      have h1 := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le ((S1.filter (fun a => q * q ∣ a * b + 1)) ∪ (S13_miss.filter (fun a => q * q ∣ a * b + 1)))
        (S17_miss.filter (fun a => q * q ∣ a * b + 1))
      have h3 := Finset.card_union_le (S1.filter (fun a => q * q ∣ a * b + 1)) (S13_miss.filter (fun a => q * q ∣ a * b + 1))
      omega
    -- Bound ∑ q ∈ Q_lg, S_tot(q) ≤ Q_lg.card (SHARED!)
    have hQlg_tot : ∑ q ∈ Q_lg, (S_tot.filter (fun a => q * q ∣ a * b + 1)).card ≤ Q_lg.card := by
      calc ∑ q ∈ Q_lg, (S_tot.filter (fun a => q * q ∣ a * b + 1)).card
          ≤ ∑ _q ∈ Q_lg, 1 := by
            apply Finset.sum_le_sum
            intro q hq
            have ⟨hqQ, hgt⟩ := Finset.mem_filter.mp hq
            have ⟨hm, hnb, _, _⟩ := Finset.mem_filter.mp hqQ
            obtain ⟨c, _, hc⟩ := E.prime_sq_dvd_mul_add_one_iff (Nat.mem_primesLE.mp hm).2 hnb
            have hs : S_tot.filter (fun a => q * q ∣ a * b + 1) ⊆ (Icc 1 N).filter (fun a => a % (q * q) = c) := fun a ha => by
              have ⟨haT, hqd⟩ := Finset.mem_filter.mp ha
              exact Finset.mem_filter.mpr ⟨(hStot_mem a haT).1, (hc a).mp hqd⟩
            exact (Finset.card_le_card hs).trans (E.card_Icc_mod_le_one (by omega))
        _ = Q_lg.card := by simp
    -- Combine S_tot.card
    have hStot_card : S_tot.card ≤
        (S13_miss.filter (fun a => 25 ∣ a * b + 1)).card +
        (S17_miss.filter (fun a => 25 ∣ a * b + 1)).card +
        (S29_miss.filter (fun a => 25 ∣ a * b + 1)).card +
        (∑ q ∈ Q_sm, (S1.filter (fun a => q * q ∣ a * b + 1)).card) +
        (∑ q ∈ Q_sm, (S13_miss.filter (fun a => q * q ∣ a * b + 1)).card) +
        (∑ q ∈ Q_sm, (S17_miss.filter (fun a => q * q ∣ a * b + 1)).card) +
        (∑ q ∈ Q_sm, (S29_miss.filter (fun a => q * q ∣ a * b + 1)).card) +
        Q_lg.card + S_lg.card := by
      have h1 := (Finset.card_le_card hsub_tot).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le
        ((S_tot.filter (fun a => 25 ∣ a * b + 1)) ∪ (Q_sm.biUnion (fun q => S_tot.filter (fun a => q * q ∣ a * b + 1))))
        (Q_lg.biUnion (fun q => S_tot.filter (fun a => q * q ∣ a * b + 1)))
      have h3 := Finset.card_union_le (S_tot.filter (fun a => 25 ∣ a * b + 1))
        (Q_sm.biUnion (fun q => S_tot.filter (fun a => q * q ∣ a * b + 1)))
      have h4 := Finset.card_biUnion_le (s := Q_sm) (t := fun q => S_tot.filter (fun a => q * q ∣ a * b + 1))
      have h5 := Finset.card_biUnion_le (s := Q_lg) (t := fun q => S_tot.filter (fun a => q * q ∣ a * b + 1))
      omega
    -- Bound ∑ q ∈ Q_sm, S1(q) using sum_Q_classes_le on Q_sm
    have hS1_Qsm : ((∑ q ∈ Q_sm, (S1.filter (fun a => q * q ∣ a * b + 1)).card : ℕ) : ℝ) ≤
        (2 / 25 : ℝ) * (N : ℝ) * (1632 / 10000 : ℝ) + 2 * (Q_sm.card : ℝ) := by
      have h := sum_Q_classes_le E (M := 25) (by decide) (by decide) [7, 18] (by simp) S1 hS1_mod
        Q_sm (fun p hp => by
          have ⟨hm, hnb, h2, h5⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
          exact ⟨(Nat.mem_primesLE.mp hm).2, h2, h5, hnb⟩)
        Q_sm.card (Finset.card_le_card (Finset.filter_subset _ _))
      simp only [List.length_cons, List.length_nil] at h
      norm_num at h ⊢; linarith
    have hQpart : (Q_sm.card : ℝ) + (Q_lg.card : ℝ) ≤ ((Nat.primesLE (N / K)).card : ℝ) := by
      have h1 : Q_sm.card + Q_lg.card = Q.card := Finset.card_filter_add_card_filter_not _
      have h2 : Q.card ≤ (Nat.primesLE (N / K)).card := Finset.card_le_card (Finset.filter_subset _ _)
      exact_mod_cast (h1.le.trans h2)
    have hQsm_ok : ∀ q ∈ Q_sm, q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ ¬ q ∣ b := fun q hq => by
      have ⟨hm, hnb, h2, h5⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hq).1
      exact ⟨(Nat.mem_primesLE.mp hm).2, h2, h5, hnb⟩
    have hQ_sq := primes_sq_le_card E (N := N) Q (fun p hp => (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2)
    have hSL := E.large_any_even (K := K) S_lg hNlo hNhi hb hb_even (fun a ha => by
      have ⟨haT, hno⟩ := Finset.mem_filter.mp ha
      have ⟨haI, hnsq⟩ := hStot_mem a haT
      obtain ⟨p, hp, hpd⟩ := E.exists_prime_sq_dvd hnsq
      have hbig : N < K * p := by by_contra hle; push Not at hle; exact hno p hp hle hpd
      exact ⟨haI, ⟨p, hp, hbig, hpd⟩, hno⟩)
    have hV37 := vCount_ge37_le E hNlo hNhi
    have hStotR : (S_tot.card : ℝ) ≤
        ((S13_miss.filter (fun a => 25 ∣ a * b + 1)).card : ℝ) +
        ((S17_miss.filter (fun a => 25 ∣ a * b + 1)).card : ℝ) +
        ((S29_miss.filter (fun a => 25 ∣ a * b + 1)).card : ℝ) +
        ((∑ q ∈ Q_sm, (S1.filter (fun a => q * q ∣ a * b + 1)).card : ℕ) : ℝ) +
        ((∑ q ∈ Q_sm, (S13_miss.filter (fun a => q * q ∣ a * b + 1)).card : ℕ) : ℝ) +
        ((∑ q ∈ Q_sm, (S17_miss.filter (fun a => q * q ∣ a * b + 1)).card : ℕ) : ℝ) +
        ((∑ q ∈ Q_sm, (S29_miss.filter (fun a => q * q ∣ a * b + 1)).card : ℕ) : ℝ) +
        (Q_lg.card : ℝ) + (S_lg.card : ℝ) := by exact_mod_cast hStot_card
    have hS13_mem : ∀ a ∈ S13, a ∈ Icc 1 N ∧ (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ 13 * 13 ∣ a * a + 1 := fun a ha => by
      have ⟨ha2, h13⟩ := Finset.mem_filter.mp ha
      exact ⟨(Finset.mem_filter.mp ha2).1, (Finset.mem_filter.mp ha2).2.1, h13⟩
    have hS17_mem : ∀ a ∈ S17, a ∈ Icc 1 N ∧ (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ 17 * 17 ∣ a * a + 1 := fun a ha => by
      have ⟨ha1, h17⟩ := Finset.mem_filter.mp ha
      have ha2 := (Finset.mem_filter.mp ha1).1
      exact ⟨(Finset.mem_filter.mp ha2).1, (Finset.mem_filter.mp ha2).2.1, h17⟩
    have hS29_mem : ∀ a ∈ S29, a ∈ Icc 1 N ∧ (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ 29 * 29 ∣ a * a + 1 := fun a ha => by
      have ⟨ha1, h29⟩ := Finset.mem_filter.mp ha
      have ha2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha1).1).1
      exact ⟨(Finset.mem_filter.mp ha2).1, (Finset.mem_filter.mp ha2).2.1, h29⟩
    rcases hKspec with ⟨rfl, hN40⟩ | ⟨rfl, hN40⟩
    · by_cases hN10 : N ≤ 10000000
      · have hqsm := hQ_sq.1 hN10
        have h13 := caseII_prime_split_le E hNlo (by decide) (by decide) (by decide) (by decide) S13 hS13_mem Q_sm hQsm_ok hqsm
        have h17 := caseII_prime_split_le E hNlo (by decide) (by decide) (by decide) (by decide) S17 hS17_mem Q_sm hQsm_ok hqsm
        have h29 := caseII_prime_split_le E hNlo (by decide) (by decide) (by decide) (by decide) S29 hS29_mem Q_sm hQsm_ok hqsm
        have hQsmR : (Q_sm.card : ℝ) ≤ 446 := by exact_mod_cast hqsm
        have hRlg : (S_lg.card : ℝ) ≤ 12416 := by exact_mod_cast hSL.1 hN10 rfl
        have hSrR := hV37.1 hN10
        have hNloR : (5000000 : ℝ) < N := by exact_mod_cast hNlo
        norm_num [-Nat.cast_sum] at h13 h17 h29 ⊢; linarith
      · have hqsm := hQ_sq.2.1 hN40
        have h13 := caseII_prime_split_le E hNlo (by decide) (by decide) (by decide) (by decide) S13 hS13_mem Q_sm hQsm_ok hqsm
        have h17 := caseII_prime_split_le E hNlo (by decide) (by decide) (by decide) (by decide) S17 hS17_mem Q_sm hQsm_ok hqsm
        have h29 := caseII_prime_split_le E hNlo (by decide) (by decide) (by decide) (by decide) S29 hS29_mem Q_sm hQsm_ok hqsm
        have hQsmR : (Q_sm.card : ℝ) ≤ 1028 := by exact_mod_cast hqsm
        have hRlg : (S_lg.card : ℝ) ≤ 24320 := by exact_mod_cast hSL.2.1 hN40 rfl
        have hSrR := hV37.2.1 hN40
        have hN10R : (10000000 : ℝ) < N := by exact_mod_cast (show 10000000 < N by omega)
        norm_num [-Nat.cast_sum] at h13 h17 h29 ⊢; linarith
    · have hqsm := hQ_sq.2.2 hNhi
      have h13 := caseII_prime_split_le E hNlo (by decide) (by decide) (by decide) (by decide) S13 hS13_mem Q_sm hQsm_ok hqsm
      have h17 := caseII_prime_split_le E hNlo (by decide) (by decide) (by decide) (by decide) S17 hS17_mem Q_sm hQsm_ok hqsm
      have h29 := caseII_prime_split_le E hNlo (by decide) (by decide) (by decide) (by decide) S29 hS29_mem Q_sm hQsm_ok hqsm
      have hQsmR : (Q_sm.card : ℝ) ≤ 1900 := by exact_mod_cast hqsm
      have hRlg : (S_lg.card : ℝ) ≤ 66496 := by exact_mod_cast hSL.2.2 rfl
      have hSrR := hV37.2.2
      have hN40R : (40000000 : ℝ) < N := by exact_mod_cast hN40
      norm_num [-Nat.cast_sum] at h13 h17 h29 ⊢; linarith
  by_cases hN40 : N ≤ 40000000
  · exact hK_bound 40 (Or.inl ⟨rfl, hN40⟩)
  · exact hK_bound 48 (Or.inr ⟨rfl, by omega⟩)

/-- The statement of `Erdos848.erdos_848.R1.H2.R1.H1`, restated locally. -/
private def WBound : Prop := open scoped Classical in
  ∀ N : ℕ, 5000000 < N → N < 160000000 → ∀ W : Finset ℕ,
    let key := fun x : ℕ => (if x % 25 = 7 then 4 else if x % 25 = 18 then 8 else 0) + x % 4
    W ⊆ Icc 1 N → W.card ≤ 12 → Set.InjOn key (W : Set ℕ) →
    (∀ u ∈ W, ∀ v ∈ W, ¬ Squarefree (u*v+1)) →
    (∃ u ∈ W, u % 25 ≠ 7) → (∃ v ∈ W, v % 25 ≠ 18) →
    ((Icc 1 N).filter fun x =>
      ¬ Squarefree (x*x+1) ∧ (∀ w ∈ W, ¬ Squarefree (x*w+1)) ∧
      ∃ w ∈ W, key w = key x ∧ w ≤ x).card ≤ ((Icc 1 N).filter fun x => x % 25 = 7).card

/-- Master W-reduction assembly: derives the local `WBound` from `VerifiedEngine`. -/
theorem assemble_H1_from_engine (E : VerifiedEngine) : WBound := by
  intro N hNlo hNhi W key hWsub _hWcard _hWinj _hWpairs hmw7 hmw18
  let C := (Icc 1 N).filter fun x =>
    ¬ Squarefree (x * x + 1) ∧ (∀ w ∈ W, ¬ Squarefree (x * w + 1)) ∧ ∃ w ∈ W, key w = key x ∧ w ≤ x
  have hkey_eq : ∀ {x y : ℕ}, key x = key y →
      (x % 25 = 7 ↔ y % 25 = 7) ∧ (x % 25 = 18 ↔ y % 25 = 18) ∧ x % 4 = y % 4 := by
    intro x y h
    dsimp only [key] at h
    split_ifs at h <;> omega
  by_cases hstar_ex : ∃ b ∈ W, b % 25 ≠ 7 ∧ b % 25 ≠ 18
  · by_cases heven_ex : ∃ b ∈ W, (b % 25 ≠ 7 ∧ b % 25 ≠ 18) ∧ b % 2 = 0
    · -- Case II (general): W contains an even IsStar element `b`
      obtain ⟨b, hbW, hstar, hbe⟩ := heven_ex
      have hsub : C ⊆
          ((Icc 1 N).filter (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ ¬ Squarefree (a * b + 1))) ∪
          ((Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ ¬ Squarefree (a * b + 1) ∧ ¬ Squarefree (a * a + 1))) := by
        intro x hx
        have ⟨hxI, hnsq, hall, _⟩ := Finset.mem_filter.mp hx
        have hxb := hall b hbW
        by_cases h718 : x % 25 = 7 ∨ x % 25 = 18
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxI, h718, hxb⟩)
        · push Not at h718
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxI, h718, hxb, hnsq⟩)
      exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
        (caseII_all_bound E hNlo hNhi (hWsub hbW) hstar hbe)
    · -- Case III: Every IsStar element in W is odd!
      push Not at heven_ex
      have hstar_odd : ∀ w ∈ W, (w % 25 ≠ 7 ∧ w % 25 ≠ 18) → w % 2 = 1 := fun w hw hst => by
        have := heven_ex w hw hst; omega
      by_cases hboth : (∃ b₁ ∈ W, (b₁ % 25 ≠ 7 ∧ b₁ % 25 ≠ 18) ∧ b₁ % 4 = 1) ∧
          (∃ b₃ ∈ W, (b₃ % 25 ≠ 7 ∧ b₃ % 25 ≠ 18) ∧ b₃ % 4 = 3)
      · -- Case III.1: W has both mod-4 = 1 and mod-4 = 3 IsStar elements
        obtain ⟨⟨b₁, hb₁W, hst₁, hm₁⟩, ⟨b₃, hb₃W, hst₃, hm₃⟩⟩ := hboth
        have hsub : C ⊆
            (((Icc 1 N).filter (fun a => ((a % 25 = 7 ∨ a % 25 = 18) ∧ (a % 4 = 1 ∨ a % 2 = 0)) ∧ ¬ Squarefree (a * b₁ + 1))) ∪
             ((Icc 1 N).filter (fun a => ((a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = 3) ∧ ¬ Squarefree (a * b₃ + 1)))) ∪
            ((Icc 1 N).filter (fun x => ((x % 25 ≠ 7 ∧ x % 25 ≠ 18) ∧ x % 2 = 1) ∧ ¬ Squarefree (x * x + 1))) := by
          intro x hx
          have ⟨hxI, hnsq, hall, w, hwW, hkw, _⟩ := Finset.mem_filter.mp hx
          have ⟨hk7, hk18, hk4⟩ := hkey_eq hkw
          by_cases h718 : x % 25 = 7 ∨ x % 25 = 18
          · apply Finset.mem_union_left
            by_cases hx3 : x % 4 = 3
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxI, ⟨h718, hx3⟩, hall b₃ hb₃W⟩)
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxI, ⟨h718, by omega⟩, hall b₁ hb₁W⟩)
          · push Not at h718
            have hwst : w % 25 ≠ 7 ∧ w % 25 ≠ 18 := ⟨fun h => h718.1 (hk7.mp h), fun h => h718.2 (hk18.mp h)⟩
            have hwodd := hstar_odd w hwW hwst
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxI, ⟨h718, by omega⟩, hnsq⟩)
        have hc := ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        exact hc.trans (caseIII1_bound E hNlo hNhi (hWsub hb₁W) hst₁ hm₁ (hWsub hb₃W) hst₃ hm₃)
      · -- Case III.2: All IsStar elements in W have the same residue r ∈ {1, 3} mod 4
        obtain ⟨b, hbW, hstb⟩ := hstar_ex
        have hbo := hstar_odd b hbW hstb
        let r := b % 4
        have hr : r = 1 ∨ r = 3 := by omega
        have hall_r : ∀ w ∈ W, (w % 25 ≠ 7 ∧ w % 25 ≠ 18) → w % 4 = r := by
          intro w hw hstw
          have hwo := hstar_odd w hw hstw
          by_contra hne
          apply hboth
          rcases hr with hr1 | hr3
          · exact ⟨⟨b, hbW, hstb, hr1⟩, ⟨w, hw, hstw, by omega⟩⟩
          · exact ⟨⟨w, hw, hstw, by omega⟩, ⟨b, hbW, hstb, hr3⟩⟩
        by_cases h718_even : ∃ b' ∈ W, (b' % 25 = 7 ∨ b' % 25 = 18) ∧ b' % 2 = 0
        · -- Case III.2b: W has an even element in {7, 18} mod 25
          obtain ⟨b', hb'W, hb'718, hb'e⟩ := h718_even
          have hrun : ∀ r₁ r₂ : ℕ, (r₁ = 7 ∧ r₂ = 18 ∧ b' % 25 = 7 ∨ r₁ = 18 ∧ r₂ = 7 ∧ b' % 25 = 18) →
              C.card ≤ ((Icc 1 N).filter (fun a => a % 25 = 7)).card := by
            intro r₁ r₂ hr12
            have hsub : C ⊆
                ((((Icc 1 N).filter (fun a => a % 25 = r₁ ∧ a % 4 = 4 - r)) ∪
                  ((Icc 1 N).filter (fun a => (a % 25 = r₁ ∧ (a % 4 = r ∨ a % 2 = 0)) ∧ ¬ Squarefree (a * b + 1)))) ∪
                  ((Icc 1 N).filter (fun a => a % 25 = r₂ ∧ ¬ Squarefree (a * b' + 1)))) ∪
                ((Icc 1 N).filter (fun x => ((x % 25 ≠ 7 ∧ x % 25 ≠ 18) ∧ x % 4 = r) ∧ ¬ Squarefree (x * x + 1))) := by
              intro x hx
              have ⟨hxI, hnsq, hall, w, hwW, hkw, _⟩ := Finset.mem_filter.mp hx
              have ⟨hk7, hk18, hk4⟩ := hkey_eq hkw
              by_cases hxr1 : x % 25 = r₁
              · apply Finset.mem_union_left; apply Finset.mem_union_left
                by_cases hx4 : x % 4 = 4 - r
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxI, hxr1, hx4⟩)
                · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxI, ⟨hxr1, by omega⟩, hall b hbW⟩)
              · by_cases hxr2 : x % 25 = r₂
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxI, hxr2, hall b' hb'W⟩))
                · have hxst : x % 25 ≠ 7 ∧ x % 25 ≠ 18 := by rcases hr12 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> omega
                  have hwst : w % 25 ≠ 7 ∧ w % 25 ≠ 18 := ⟨fun h => hxst.1 (hk7.mp h), fun h => hxst.2 (hk18.mp h)⟩
                  have hwr := hall_r w hwW hwst
                  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxI, ⟨hxst, by omega⟩, hnsq⟩)
            have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            have h2 := Finset.card_union_le
              (((Icc 1 N).filter (fun a => a % 25 = r₁ ∧ a % 4 = 4 - r)) ∪
                ((Icc 1 N).filter (fun a => (a % 25 = r₁ ∧ (a % 4 = r ∨ a % 2 = 0)) ∧ ¬ Squarefree (a * b + 1))))
              ((Icc 1 N).filter (fun a => a % 25 = r₂ ∧ ¬ Squarefree (a * b' + 1)))
            have h3 := Finset.card_union_le
              ((Icc 1 N).filter (fun a => a % 25 = r₁ ∧ a % 4 = 4 - r))
              ((Icc 1 N).filter (fun a => (a % 25 = r₁ ∧ (a % 4 = r ∨ a % 2 = 0)) ∧ ¬ Squarefree (a * b + 1)))
            have hle : C.card ≤
                ((Icc 1 N).filter (fun a => a % 25 = r₁ ∧ a % 4 = 4 - r)).card +
                ((Icc 1 N).filter (fun a => (a % 25 = r₁ ∧ (a % 4 = r ∨ a % 2 = 0)) ∧ ¬ Squarefree (a * b + 1))).card +
                ((Icc 1 N).filter (fun a => a % 25 = r₂ ∧ ¬ Squarefree (a * b' + 1))).card +
                ((Icc 1 N).filter (fun x => ((x % 25 ≠ 7 ∧ x % 25 ≠ 18) ∧ x % 4 = r) ∧ ¬ Squarefree (x * x + 1))).card := by
              omega
            exact hle.trans (caseIII2b_bound E hNlo hNhi (hWsub hbW) hstb rfl hr (hWsub hb'W) hb'e hr12)
          rcases hb'718 with h7 | h18
          · exact hrun 7 18 (Or.inl ⟨rfl, rfl, h7⟩)
          · exact hrun 18 7 (Or.inr ⟨rfl, rfl, h18⟩)
        · -- Case III.2a: Every element in W with mod 25 ∈ {7, 18} is odd!
          push Not at h718_even
          have hsub : C ⊆
              (((Icc 1 N).filter (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = 4 - r)) ∪
               ((Icc 1 N).filter (fun a => ((a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = r) ∧ ¬ Squarefree (a * b + 1)))) ∪
              ((Icc 1 N).filter (fun x => ((x % 25 ≠ 7 ∧ x % 25 ≠ 18) ∧ x % 4 = r) ∧ ¬ Squarefree (x * x + 1))) := by
            intro x hx
            have ⟨hxI, hnsq, hall, w, hwW, hkw, _⟩ := Finset.mem_filter.mp hx
            have ⟨hk7, hk18, hk4⟩ := hkey_eq hkw
            by_cases h718 : x % 25 = 7 ∨ x % 25 = 18
            · apply Finset.mem_union_left
              have hw718 : w % 25 = 7 ∨ w % 25 = 18 := by
                rcases h718 with h7 | h18
                · exact Or.inl (hk7.mpr h7)
                · exact Or.inr (hk18.mpr h18)
              have hwne0 := h718_even w hwW hw718
              have hxodd : x % 4 = r ∨ x % 4 = 4 - r := by omega
              rcases hxodd with hxr | hx4r
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxI, ⟨h718, hxr⟩, hall b hbW⟩)
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxI, h718, hx4r⟩)
            · push Not at h718
              have hwst : w % 25 ≠ 7 ∧ w % 25 ≠ 18 := ⟨fun h => h718.1 (hk7.mp h), fun h => h718.2 (hk18.mp h)⟩
              have hwr := hall_r w hwW hwst
              exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxI, ⟨h718, by omega⟩, hnsq⟩)
          have hc := ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
            (Nat.add_le_add_right (Finset.card_union_le _ _) _)
          exact hc.trans (caseIII2a_bound E hNlo hNhi (hWsub hbW) hstb rfl hr)
  · -- Case I: W has NO IsStar element (every w ∈ W has w % 25 = 7 ∨ w % 25 = 18)
    push Not at hstar_ex
    obtain ⟨w₁₈, hw₁₈W, hw₁₈ne7⟩ := hmw7
    obtain ⟨w₇, hw₇W, hw₇ne18⟩ := hmw18
    have hw₁₈ : w₁₈ % 25 = 18 := by
      have := hstar_ex w₁₈ hw₁₈W; by_contra h; exact hw₁₈ne7 (by by_contra h7; exact h (this h7))
    have hw₇ : w₇ % 25 = 7 := by
      have := hstar_ex w₇ hw₇W; by_contra h7; exact hw₇ne18 (this h7)
    have hsub : C ⊆
        ((Icc 1 N).filter (fun a => a % 25 = 7 ∧ ¬ Squarefree (a * w₁₈ + 1))) ∪
        ((Icc 1 N).filter (fun a => a % 25 = 18 ∧ ¬ Squarefree (a * w₇ + 1))) := by
      intro x hx
      have ⟨hxI, _, hall, w, hwW, hkw, _⟩ := Finset.mem_filter.mp hx
      have ⟨hk7, hk18, _⟩ := hkey_eq hkw
      by_cases hx7 : x % 25 = 7
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxI, hx7, hall w₁₈ hw₁₈W⟩)
      · have hwne7 : w % 25 ≠ 7 := fun h => hx7 (hk7.mp h)
        have hw18 : w % 25 = 18 := hstar_ex w hwW hwne7
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxI, hk18.mp hw18, hall w₇ hw₇W⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h1 := one_class_caseIb E (r := 7) hNlo hNhi (hWsub hw₁₈W) (by omega) (by decide) (by omega)
    have h2 := one_class_caseIb E (r := 18) hNlo hNhi (hWsub hw₇W) (by omega) (by decide) (by omega)
    exact le_trans (show C.card ≤ (N - 7) / 25 by omega) (E.c7_lower N)


private theorem verifiedEngine : VerifiedEngine where
  pi_32k := prime_count_32k
  pi_32k_mod4 := prime_count_32k_mod4
  pi_3162 := primesLE_3162_le
  pi_4096 := primesLE_4096_le
  pi_8192 := primesLE_8192_le
  pi_16384 := primesLE_16384_le
  pi4_4096 := primesLE_4096_mod4_le
  pi4_8192 := primesLE_8192_mod4_le
  pi4_16384 := primesLE_16384_mod4_le
  pi4_32768 := primesLE_32768_mod4_le
  pi4_wheel60 := fun hX => primesLE_mod4_gt_32768_wheel60 _ hX
  exists_prime_sq_dvd := exists_prime_sq_dvd
  not_sq_dvd_of_dvd := not_sq_dvd_of_dvd
  prime_sq_dvd_mul_add_one_iff := prime_sq_dvd_mul_add_one_iff
  card_Icc_mod_le := fun N m r => by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · by_cases hr : r = 0
      · subst hr
        have hemp : (Finset.Icc 1 N).filter (fun a => a % 0 = 0) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro a ha; simp at ha ⊢; omega
        rw [hemp]; simp
      · have hsub : (Finset.Icc 1 N).filter (fun a => a % 0 = r) ⊆ {r} := fun a ha => by
          simp only [Finset.mem_filter, Nat.mod_zero] at ha; exact Finset.mem_singleton.mpr ha.2
        exact (Finset.card_le_card hsub).trans (by simp)
    · exact card_Icc_mod_le N m r hm
  card_Icc_mod_le_one := card_Icc_mod_le_one
  card_Icc_mod_coprime_le := fun {N m₁ m₂ r₁ r₂} hcop => by
    rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁
    · simp only [Nat.coprime_zero_left] at hcop; subst hcop
      have hsub : (Finset.Icc 1 N).filter (fun a => a % 0 = r₁ ∧ a % 1 = r₂) ⊆ {r₁} := fun a ha => by
        simp only [Finset.mem_filter, Nat.mod_zero] at ha; exact Finset.mem_singleton.mpr ha.2.1
      exact (Finset.card_le_card hsub).trans (by simp)
    · rcases Nat.eq_zero_or_pos m₂ with rfl | hm₂
      · simp only [Nat.coprime_zero_right] at hcop; subst hcop
        have hsub : (Finset.Icc 1 N).filter (fun a => a % 1 = r₁ ∧ a % 0 = r₂) ⊆ {r₂} := fun a ha => by
          simp only [Finset.mem_filter, Nat.mod_zero] at ha; exact Finset.mem_singleton.mpr ha.2.2
        exact (Finset.card_le_card hsub).trans (by simp)
      · exact card_Icc_mod_coprime_le hm₁ hm₂ hcop
  c7_lower := c7_lower
  crt_237_union_le := crt_237_union_le
  crt_23_union_le := crt_23_union_le
  sum_ge11 := sum_inv_sq_ge11_le
  sum_no25 := sum_inv_sq_no25_le
  sum_no35 := sum_inv_sq_no35_le
  sum_1m4_ge13 := sum_inv_sq_1mod4_ge13_le
  sum_1m4_ge29 := sum_inv_sq_1mod4_ge29_le
  sum_1m4_le400 := sum_inv_sq_1mod4_le400_le
  sum_1m4_37_400 := sum_inv_sq_1mod4_37_400_le
  sum_1m4_gt400 := fun P hP => sum_inv_sq_1mod4_tail_ge401 P (fun p hp => ⟨(hP p hp).2.1, (hP p hp).2.2⟩)
  pi4_400 := pi4_400_le
  pi4_37_400 := pi4_37_400_le
  large_mod25_cop := large_mod25_cop_impl
  large_mod25_even := large_mod25_even_impl
  large_mod25_div3 := large_mod25_div3_impl
  large_any_odd := large_any_odd_impl
  large_any_even := large_any_even_impl
  diag_prime_mod4_ge13 := diag_prime_mod4_ge13
  diag_two_roots := diag_two_roots_mod_psq
  diag_single_root := diag_single_root_of_gt_sqrt
  card_IsStar_mod4_psq_le := card_IsStar_mod4_psq_le_impl
  card_IsStar_psq_le := card_IsStar_psq_le_impl
  diag_large_120 := diag_large_120_impl

end OMA.P_Erdos848_R1_H2_R1_H1

private lemma card_filter_mod25_le (N r : ℕ) (hr : 7 ≤ r) (hr25 : r < 25) :
    ((Finset.Icc 1 N).filter fun x => x % 25 = r).card ≤ (N + 18) / 25 := by
  calc ((Finset.Icc 1 N).filter fun x => x % 25 = r).card
      ≤ (Finset.range ((N + 18) / 25)).card := by
        refine Finset.card_le_card_of_injOn (fun x => x / 25) ?_ ?_
        · intro x hx
          have hxI := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
          have hxm := (Finset.mem_filter.mp hx).2
          exact Finset.mem_range.mpr (by dsimp only; omega)
        · intro x hx y hy hxy
          have hxm := (Finset.mem_filter.mp hx).2
          have hym := (Finset.mem_filter.mp hy).2
          dsimp only at hxy
          omega
    _ = (N + 18) / 25 := Finset.card_range _

theorem OMA.solution : OMA.R_Erdos848_erdos_848_R3_H2_R1.H3 := by
  classical
  intro N hlo hhi A sub adm
  by_cases h7 : ∀ x ∈ A, x % 25 = 7
  · exact (Finset.card_le_card (fun x hx => Finset.mem_filter.mpr ⟨sub hx, h7 x hx⟩)).trans
      (card_filter_mod25_le N 7 (by omega) (by omega))
  by_cases h18 : ∀ x ∈ A, x % 25 = 18
  · exact (Finset.card_le_card (fun x hx => Finset.mem_filter.mpr ⟨sub hx, h18 x hx⟩)).trans
      (card_filter_mod25_le N 18 (by omega) (by omega))
  push_neg at h7 h18
  let key := fun x : ℕ => (if x % 25 = 7 then 4 else if x % 25 = 18 then 8 else 0) + x % 4
  let W := A.filter fun x => ∀ y ∈ A, key y = key x → x ≤ y
  have subW : W ⊆ A := Finset.filter_subset _ _
  have injW : Set.InjOn key (W : Set ℕ) := by
    intro x hx y hy eq
    exact le_antisymm ((Finset.mem_filter.mp hx).2 y (subW hy) eq.symm)
      ((Finset.mem_filter.mp hy).2 x (subW hx) eq)
  have rep (x : ℕ) (hx : x ∈ A) : ∃ w ∈ W, key w = key x ∧ w ≤ x := by
    let S := A.filter fun y => key y = key x
    have hxs : x ∈ S := Finset.mem_filter.mpr ⟨hx, rfl⟩
    let w := S.min' ⟨x, hxs⟩
    have hw : w ∈ S := Finset.min'_mem _ _
    obtain ⟨hwa, hkey⟩ := Finset.mem_filter.mp hw
    refine ⟨w, Finset.mem_filter.mpr ⟨hwa, ?_⟩, hkey, Finset.min'_le _ x hxs⟩
    intro y hy heq
    exact Finset.min'_le S y (Finset.mem_filter.mpr ⟨hy, heq.trans hkey⟩)
  have cardW : W.card ≤ 12 := by
    calc W.card ≤ (Finset.range 12).card := by
          apply Finset.card_le_card_of_injOn key _ injW
          intro x _
          apply Finset.mem_range.mpr
          dsimp [key]
          split_ifs <;> omega
      _ = 12 := Finset.card_range _
  have same {x y : ℕ} (eq : key x = key y) :
      (x % 25 = 7 ↔ y % 25 = 7) ∧ (x % 25 = 18 ↔ y % 25 = 18) := by
    dsimp [key] at eq
    split_ifs at eq <;> omega
  have mw7 : ∃ x ∈ W, x % 25 ≠ 7 := by
    obtain ⟨x, hx, hr⟩ := h7
    obtain ⟨w, hw, hk, _⟩ := rep x hx
    exact ⟨w, hw, fun h => hr ((same hk).1.mp h)⟩
  have mw18 : ∃ x ∈ W, x % 25 ≠ 18 := by
    obtain ⟨x, hx, hr⟩ := h18
    obtain ⟨w, hw, hk, _⟩ := rep x hx
    exact ⟨w, hw, fun h => hr ((same hk).2.mp h)⟩
  have pairs : ∀ u ∈ W, ∀ v ∈ W, ¬ Squarefree (u * v + 1) :=
    fun u hu v hv => adm u (subW hu) v (subW hv)
  let C := (Finset.Icc 1 N).filter fun x =>
    ¬ Squarefree (x * x + 1) ∧ (∀ w ∈ W, ¬ Squarefree (x * w + 1)) ∧
    ∃ w ∈ W, key w = key x ∧ w ≤ x
  have bound : A.card ≤ C.card := by
    apply Finset.card_le_card
    intro x hx
    exact Finset.mem_filter.mpr ⟨sub hx, adm x hx x hx, fun w hw => adm x hx w (subW hw), rep x hx⟩
  have hW := OMA.P_Erdos848_R1_H2_R1_H1.assemble_H1_from_engine
    OMA.P_Erdos848_R1_H2_R1_H1.verifiedEngine N (by omega) (by omega) W (subW.trans sub) cardW injW
    pairs mw7 mw18
  exact (bound.trans hW).trans (card_filter_mod25_le N 7 (by omega) (by omega))
