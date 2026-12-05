import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3
import Mathlib.NumberTheory.Fermat

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R3.H1.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R3.H1
-- Credit: @nnkostov

/-!
# Thin-kernel and Fermat-layer structural reduction for S.card bound in the 19-core

Reduces `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R3.H1` into two hypotheses (`H1`, `H2`) by proving:
1. `adm_linear_bound`: admissibility yields the linear bound `2101 * S.card + 6299 ≤ 4 * z` for every `z ∈ S`.
2. `thick_kernel_card_le`: if `5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))`, then `S.card ≤ 47`.
3. `low_fermat_card_le`: if `¬ 1048576 ∣ padicValNat 2 n`, the least Fermat layer `2^k ‖ a` (`4 ≤ k ≤ 19`) forces a `2 (mod 3)` prime `z ∈ S` dividing `F_k`, capping `S.card ≤ 4 * Nat.fermatNumber 19`.
4. For `1048576 ∣ a` and thin kernel, forces `∃ z ∈ S, z % 3 = 2 ∧ 4194304 ∣ z - 1` and `Even (n.factorization z)` for all `2 (mod 3)` members of `S`, splitting cleanly on whether `S` contains a `1 (mod 3)` prime (`H2`) or consists solely of `2 (mod 3)` primes (`H1`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H1_R2

open scoped Classical

def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 →
    1048576 ∣ padicValNat 2 n →
    16 ≤ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    (∀ z ∈ S, z % 3 = 2 ∧ Even (n.factorization z) ∧ 2101 * S.card + 6299 ≤ 4 * z) →
    (∃ z ∈ S, 4194304 ∣ z - 1) →
    S.card ≤ K

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 →
    1048576 ∣ padicValNat 2 n →
    16 ≤ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    (∀ z ∈ S, (z % 3 = 2 → Even (n.factorization z)) ∧ 2101 * S.card + 6299 ≤ 4 * z) →
    (∃ z ∈ S, z % 3 = 2 ∧ 4194304 ∣ z - 1) →
    (∃ w ∈ S, w % 3 = 1) →
    S.card ≤ K

section Helpers

private lemma adm_factor_ge_one {S : Finset ℕ} (hSz : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    {z : ℕ} (hz : z ∈ S) :
    (1 : ℚ) ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) := by
  have hden : (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ) := by
    have : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast (hSz z hz).2
    linarith
  rw [one_le_div hden]
  have : (0 : ℚ) ≤ (S.card : ℚ) := Nat.cast_nonneg _
  linarith

private lemma adm_linear_bound {S : Finset ℕ} (hSz : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    {z : ℕ} (hz : z ∈ S) :
    2101 * S.card + 6299 ≤ 4 * z := by
  have hge1 : ∀ w ∈ S, (1 : ℚ) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)) :=
    fun w hw => adm_factor_ge_one hSz hw
  have hsingle : ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) ≤
      ∏ w ∈ S, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) := by
    rw [← Finset.mul_prod_erase S _ hz]
    exact le_mul_of_one_le_right (by linarith [hge1 z hz])
      (Finset.one_le_prod fun w hw => hge1 w (Finset.mem_of_mem_erase hw))
  have hden : (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ) := by
    have : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast (hSz z hz).2
    linarith
  have hq : ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) ≤ 2101 / 2097 := hsingle.trans hprod
  rw [div_le_iff₀ hden] at hq
  have hlin : 2101 * (S.card : ℚ) + 6299 ≤ 4 * (z : ℚ) := by linarith
  exact_mod_cast hlin

private lemma pow_ten_le_linear {x : ℚ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 5300) :
    (1 + x) ^ 10 ≤ 1 + (51 / 5 : ℚ) * x := by
  have hx1 : x ≤ 1 := hx.trans (by norm_num)
  have hpow : ∀ k : ℕ, 2 ≤ k → x ^ k ≤ x ^ 2 := fun k hk => by
    have heq : x ^ k = x ^ 2 * x ^ (k - 2) := by
      rw [← pow_add, show 2 + (k - 2) = k by omega]
    rw [heq]
    exact mul_le_of_le_one_right (sq_nonneg x) (pow_le_one₀ hx0 hx1)
  have h3 := hpow 3 (by decide)
  have h4 := hpow 4 (by decide)
  have h5 := hpow 5 (by decide)
  have h6 := hpow 6 (by decide)
  have h7 := hpow 7 (by decide)
  have h8 := hpow 8 (by decide)
  have h9 := hpow 9 (by decide)
  have h10 := hpow 10 (by decide)
  have hx2 : 1013 * x ^ 2 ≤ (1 / 5 : ℚ) * x := by nlinarith
  have hexp : (1 + x) ^ 10 =
      1 + 10 * x + 45 * x ^ 2 + 120 * x ^ 3 + 210 * x ^ 4 + 252 * x ^ 5 +
        210 * x ^ 6 + 120 * x ^ 7 + 45 * x ^ 8 + 10 * x ^ 9 + x ^ 10 := by ring
  linarith

private lemma thick_kernel_card_le {S : Finset ℕ}
    (hSz : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hthick : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) :
    S.card ≤ 47 := by
  by_contra hbig
  have h48 : 48 ≤ S.card := by omega
  have hle_adm : ∀ z ∈ S, (1 + 5 / (z : ℚ)) ^ 10 ≤
      ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) := by
    intro z hz
    have hlin := adm_linear_bound hSz hprod hz
    have hz_ge : 26787 ≤ z := by omega
    have hzq : (26787 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hz_ge
    have hz0 : (0 : ℚ) < (z : ℚ) := by linarith
    have hx0 : (0 : ℚ) ≤ 5 / (z : ℚ) := by positivity
    have hx : 5 / (z : ℚ) ≤ 1 / 5300 := by
      rw [div_le_div_iff₀ hz0 (by norm_num)]
      linarith
    have hp10 := pow_ten_le_linear hx0 hx
    have hden : (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ) := by
      have : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast (hSz z hz).2
      linarith
    have hden_le : (z : ℚ) - 2 - (S.card : ℚ) ≤ (z : ℚ) := by
      have : (0 : ℚ) ≤ (S.card : ℚ) := Nat.cast_nonneg _
      linarith
    have hcardq : (51 : ℚ) ≤ (S.card : ℚ) + 3 := by
      have : (48 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast h48
      linarith
    have h51 : 1 + (51 / 5 : ℚ) * (5 / (z : ℚ)) ≤
        ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) := by
      have hmul : (51 / 5 : ℚ) * (5 / (z : ℚ)) = 51 / (z : ℚ) := by field_simp
      have hadm : ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) =
          1 + ((S.card : ℚ) + 3) / ((z : ℚ) - 2 - (S.card : ℚ)) := by
        field_simp
        ring
      rw [hmul, hadm]
      have hdiv : 51 / (z : ℚ) ≤ ((S.card : ℚ) + 3) / ((z : ℚ) - 2 - (S.card : ℚ)) := by
        rw [div_le_div_iff₀ hz0 hden]
        nlinarith
      linarith
    exact hp10.trans h51
  have hprod_pow : (∏ z ∈ S, (1 + 5 / (z : ℚ))) ^ 10 ≤
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
    rw [← Finset.prod_pow]
    exact Finset.prod_le_prod
      (fun z hz => pow_nonneg (by positivity) 10)
      (fun z hz => hle_adm z hz)
  have hpow_lt : (5001 / 5000 : ℚ) ^ 10 < (∏ z ∈ S, (1 + 5 / (z : ℚ))) ^ 10 :=
    pow_lt_pow_left₀ hthick (by norm_num) (by decide)
  have hbad : (5001 / 5000 : ℚ) ^ 10 < 2101 / 2097 :=
    hpow_lt.trans_le (hprod_pow.trans hprod)
  norm_num at hbad

private lemma seed_dvd_n {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 1 ≤ padicValNat 2 n) :
    2 ^ padicValNat 2 n + 1 ∣ n := by
  have hpos : 0 < n := hn.2
  have hbal := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3.prod_eq_two_mul_up hn
  have h2fac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hseed : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
    rw [← hbal, add_comm, ← h2fac]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have hodd : Odd (2 ^ padicValNat 2 n + 1) := by
    have hev : Even (2 ^ padicValNat 2 n) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    exact hev.add_one
  exact (Nat.coprime_two_right.mpr hodd).dvd_of_dvd_mul_left hseed

private lemma fermat_dvd_two_pow_add_one {k t : ℕ} (ht : Odd t) :
    Nat.fermatNumber k ∣ 2 ^ (2 ^ k * t) + 1 := by
  unfold Nat.fermatNumber
  rw [pow_mul]
  simpa using Odd.nat_add_dvd_pow_add_pow (2 ^ 2 ^ k) 1 ht

private lemma fermat_mod_three {k : ℕ} (hk : 1 ≤ k) :
    Nat.fermatNumber k % 3 = 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  unfold Nat.fermatNumber
  rw [pow_succ', pow_mul, show 2 ^ 2 = 4 by decide]
  have h4 : (4 ^ 2 ^ j) % 3 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  omega

private lemma exists_prime_mod_three_two :
    ∀ m : ℕ, m % 3 = 2 → ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p % 3 = 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    have hm1 : m ≠ 1 := by omega
    have hm0 : m ≠ 0 := by omega
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime hm1
    have hpd : p ∣ m := Nat.minFac_dvd m
    by_cases hp32 : p % 3 = 2
    · exact ⟨p, hp, hpd, hp32⟩
    · obtain ⟨q, hq⟩ := hpd
      have hqpos : 0 < q := by
        rcases Nat.eq_zero_or_pos q with rfl | hpos
        · simp at hq; exact absurd hq hm0
        · exact hpos
      have hp2 : 2 ≤ p := hp.two_le
      have hqlt : q < m := by
        calc q < 2 * q := by omega
          _ ≤ p * q := Nat.mul_le_mul_right q hp2
          _ = m := hq.symm
      have hmmod : (p * q) % 3 = 2 := by rw [← hq]; exact hm
      rw [Nat.mul_mod] at hmmod
      have hqmod : q % 3 = 2 := by
        have hpm := Nat.mod_lt p (by decide : 0 < 3)
        have hqm := Nat.mod_lt q (by decide : 0 < 3)
        interval_cases p % 3 <;> interval_cases q % 3 <;> simp_all
      obtain ⟨r, hrp, hrd, hrm⟩ := ih q hqlt hqmod
      exact ⟨r, hrp, hrd.trans ⟨p, by rw [hq, mul_comm]⟩, hrm⟩

private lemma fermat_factor_in_S {n k t : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hres : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1)
    (ha : padicValNat 2 n = 2 ^ k * t) (hk : 4 ≤ k) (ht : Odd t) :
    ∃ z ∈ S, z % 3 = 2 ∧ 2 ^ (k + 2) ∣ z - 1 ∧ z ∣ Nat.fermatNumber k := by
  have hk1 : 1 ≤ k := by omega
  have h1lt : 1 < k := by omega
  obtain ⟨z, hz, hzF, hz3⟩ := exists_prime_mod_three_two _ (fermat_mod_three hk1)
  obtain ⟨b, hb⟩ := Nat.fermat_primeFactors_one_lt k z h1lt hz hzF
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at hb
    exact hz.ne_one hb
  have hdvd_sub : 2 ^ (k + 2) ∣ z - 1 := by
    refine ⟨b, ?_⟩
    rw [hb, Nat.add_sub_cancel, mul_comm]
  have hpow64 : 64 ≤ 2 ^ (k + 2) :=
    (show 64 ≤ 2 ^ 6 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hz65 : 65 ≤ z := by
    have hmul : 2 ^ (k + 2) ≤ b * 2 ^ (k + 2) := by
      simpa [one_mul] using Nat.mul_le_mul_right (2 ^ (k + 2)) (by omega : 1 ≤ b)
    rw [hb]
    exact hpow64.trans hmul |> Nat.succ_le_succ
  have ha_pos : 1 ≤ padicValNat 2 n := by
    rw [ha]
    exact Nat.mul_pos (pow_pos (by decide) k) (Nat.pos_of_ne_zero (by rintro rfl; simp at ht))
  have hzdvd_n : z ∣ n :=
    hzF.trans ((fermat_dvd_two_pow_add_one ht).trans (ha ▸ seed_dvd_n hn ha_pos))
  have hzmem : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzdvd_n, hn.2.ne'⟩
  have hzS : z ∈ S := by
    by_contra hnot
    have hmod1 := hres z hzmem (by omega) (by omega) (by omega) hnot
    omega
  exact ⟨z, hzS, hz3, hdvd_sub, hzF⟩

private lemma low_fermat_card_le {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hSz : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h16a : 16 ≤ padicValNat 2 n) (h16d : 16 ∣ padicValNat 2 n)
    (hres : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1)
    (hnot20 : ¬ 1048576 ∣ padicValNat 2 n) :
    S.card ≤ 4 * Nat.fermatNumber 19 := by
  have ha0 : padicValNat 2 n ≠ 0 := by omega
  obtain ⟨k, t, ht, ha⟩ := Nat.exists_eq_two_pow_mul_odd ha0
  have hk4 : 4 ≤ k := by
    by_contra hklt
    have hk_le : k ≤ 3 := by omega
    have hcop : Nat.Coprime 16 t := (Nat.coprime_two_left.mpr ht).pow_left 4
    have hd16 : 16 ∣ 2 ^ k * t := ha ▸ h16d
    have hd16' : 16 ∣ 2 ^ k := hcop.dvd_of_dvd_mul_right hd16
    have hle := Nat.le_of_dvd (pow_pos (by decide) k) hd16'
    have h2k : 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hk_le
    omega
  have hk19 : k ≤ 19 := by
    by_contra hkgt
    have hk20 : 20 ≤ k := by omega
    have hpow20 : 1048576 ∣ 2 ^ k := by
      simpa only [show (1048576 : ℕ) = 2 ^ 20 by decide] using pow_dvd_pow 2 hk20
    exact hnot20 (ha ▸ hpow20.mul_right t)
  obtain ⟨z, hzS, -, -, hzF⟩ := fermat_factor_in_S hn hres ha hk4 ht
  have hz_le_Fk : z ≤ Nat.fermatNumber k := by
    have hFk_pos : 0 < Nat.fermatNumber k := by unfold Nat.fermatNumber; positivity
    exact Nat.le_of_dvd hFk_pos hzF
  have fermat_mono : ∀ {m : ℕ}, k ≤ m → Nat.fermatNumber k ≤ Nat.fermatNumber m := fun {m} hm =>
    Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hm)) 1
  have hFk_le : Nat.fermatNumber k ≤ Nat.fermatNumber 19 := fermat_mono hk19
  have hlin := adm_linear_bound hSz hprod hzS
  have h4z : 2101 * S.card + 6299 ≤ 4 * Nat.fermatNumber 19 :=
    hlin.trans (Nat.mul_le_mul_left 4 (hz_le_Fk.trans hFk_le))
  have hle : S.card ≤ 2101 * S.card + 6299 := by omega
  exact hle.trans h4z

private lemma even_exp_of_mod_three_two {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hSz : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n)
    {z : ℕ} (hzS : z ∈ S) (hz3 : z % 3 = 2) :
    Even (n.factorization z) := by
  by_contra hnot_even
  have hodd : Odd (n.factorization z) := Nat.not_even_iff_odd.mp hnot_even
  have hpos : 0 < n := hn.2
  have h3notS : 3 ∉ S := fun hm => by have := (hSz 3 hm).1; omega
  have h5notS : 5 ∉ S := fun hm => by have := (hSz 5 hm).1; omega
  have f3 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3.factorization_eq_one_of_notMem
    hpos hS Nat.prime_three (by decide) h3 h3notS
  have f5 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3.factorization_eq_one_of_notMem
    hpos hS Nat.prime_five (by decide) h5 h5notS
  have hz_prop := (hS z).mp hzS
  have hz5 : z ≠ 5 := by have := (hSz z hzS).1; omega
  have hzmem : z ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hz_prop.1, dvd_trans ⟨z, by ring⟩ hz_prop.2.2, hpos.ne'⟩
  have h5mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_five, h5, hpos.ne'⟩
  have hsub : ({5, z} : Finset ℕ) ⊆ n.primeFactors := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> assumption
  have hbal := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3.prod_eq_two_mul_up hn
  have hprod_dvd : (1 + 5 ^ n.factorization 5) * (1 + z ^ n.factorization z) ∣ 2 * n := by
    rw [← hbal]
    have hdp := Finset.prod_dvd_prod_of_subset ({5, z} : Finset ℕ) n.primeFactors
      (fun p => 1 + p ^ n.factorization p) hsub
    rwa [Finset.prod_pair hz5.symm] at hdp
  have hd5 : 3 ∣ 1 + 5 ^ n.factorization 5 := by
    rw [f5]
    norm_num
  have hdz : 3 ∣ 1 + z ^ n.factorization z := by
    have hdz1 : z + 1 ∣ z ^ n.factorization z + 1 := by simpa using Odd.nat_add_dvd_pow_add_pow z 1 hodd
    have h3z1 : 3 ∣ z + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    rw [add_comm]
    exact h3z1.trans hdz1
  have h9 : 9 ∣ 2 * n := (show 9 = 3 * 3 by decide) ▸ (mul_dvd_mul hd5 hdz).trans hprod_dvd
  have h9n : 3 ^ 2 ∣ n := by
    have hcop : Nat.Coprime (3 ^ 2) 2 := by decide
    exact hcop.dvd_of_dvd_mul_left h9
  have h3fac := (Nat.prime_three.pow_dvd_iff_le_factorization hpos.ne').mp h9n
  omega

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3.H1 := by
  intro h1 h2
  obtain ⟨K1, hK1⟩ := h1
  obtain ⟨K2, hK2⟩ := h2
  refine ⟨max (max K1 K2) (max 47 (4 * Nat.fermatNumber 19)), ?_⟩
  intro n hn hnsq S hS hSz hprod h16a h16d h3 h5 h7 h19 h13 hres
  by_cases hthick : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))
  · exact (thick_kernel_card_le hSz hprod hthick).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have hthin : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 := le_of_not_gt hthick
    by_cases h20 : 1048576 ∣ padicValNat 2 n
    · have ha0 : padicValNat 2 n ≠ 0 := by omega
      obtain ⟨k, t, ht, ha⟩ := Nat.exists_eq_two_pow_mul_odd ha0
      have hk20 : 20 ≤ k := by
        by_contra hklt
        have hk_le : k ≤ 19 := by omega
        have hcop : Nat.Coprime 1048576 t :=
          (Nat.coprime_two_left.mpr ht).pow_left 20
        have hd : 1048576 ∣ 2 ^ k := hcop.dvd_of_dvd_mul_right (ha ▸ h20)
        have hle := Nat.le_of_dvd (pow_pos (by decide) k) hd
        have h2k : 2 ^ k ≤ 2 ^ 19 := Nat.pow_le_pow_right (by decide) hk_le
        omega
      have hk4 : 4 ≤ k := by omega
      obtain ⟨z0, hz0S, hz03, hz0sub, -⟩ := fermat_factor_in_S hn hres ha hk4 ht
      have h4M : 4194304 ∣ z0 - 1 :=
        ((show (4194304 : ℕ) = 2 ^ 22 by decide) ▸ pow_dvd_pow 2 (by omega : 22 ≤ k + 2)).trans hz0sub
      have heven : ∀ z ∈ S, z % 3 = 2 → Even (n.factorization z) :=
        fun z hzS hz3 => even_exp_of_mod_three_two hn hS hSz h3 h5 hzS hz3
      have hlin : ∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z :=
        fun z hzS => adm_linear_bound hSz hprod hzS
      by_cases hw : ∃ w ∈ S, w % 3 = 1
      · have hbound := hK2 n hn hnsq S hS hSz hprod hthin h20 h16a h3 h5 h7 h19 h13 hres
          (fun z hzS => ⟨heven z hzS, hlin z hzS⟩) ⟨z0, hz0S, hz03, h4M⟩ hw
        exact hbound.trans ((le_max_right _ _).trans (le_max_left _ _))
      · have hall32 : ∀ z ∈ S, z % 3 = 2 ∧ Even (n.factorization z) ∧ 2101 * S.card + 6299 ≤ 4 * z := by
          intro z hzS
          have hzp := ((hS z).mp hzS).1
          have hz128 := (hSz z hzS).1
          have hzne3 : z ≠ 3 := by omega
          have hzdvd3 : ¬ 3 ∣ z := fun hd => hzne3 ((hzp.dvd_iff_eq (by decide)).mp hd)
          have hz0mod : z % 3 ≠ 0 := fun hm => hzdvd3 (Nat.dvd_of_mod_eq_zero hm)
          have hz1mod : z % 3 ≠ 1 := fun hm => hw ⟨z, hzS, hm⟩
          have hz2mod : z % 3 = 2 := by omega
          exact ⟨hz2mod, heven z hzS hz2mod, hlin z hzS⟩
        have hbound := hK1 n hn hnsq S hS hSz hprod hthin h20 h16a h3 h5 h7 h19 h13 hres
          hall32 ⟨z0, hz0S, h4M⟩
        exact hbound.trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (low_fermat_card_le hn hSz hprod h16a h16d hres h20).trans
        ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H1_R2
