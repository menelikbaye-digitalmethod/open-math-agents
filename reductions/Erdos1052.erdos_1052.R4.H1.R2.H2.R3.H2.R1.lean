import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3
import Mathlib

-- Reduction Erdos1052.erdos_1052.R4.H1.R2.H2.R3.H2.R1 of step Erdos1052.erdos_1052.R4.H1.R2.H2.R3.H2

/-!
# Small-Prime Dyadic Elimination and Exponent-Parity Decomposition for Repeated Primes

Reduces `Erdos1052.erdos_1052.R4.H1.R2.H2.R3.H2` (a uniform bound on the number of occupied dyadic
bands `Nat.log2 p` among primes `p ∣ n` with multiplicity `v_p(n) ≠ 1` in a unitary perfect number
`n`) by establishing unconditionally:

1. **Global binary & seed invariants**: `2 ∈ n.primeFactors`, `1 + 2 ^ v_2(n) ∣ n`, and
   `(n.primeFactors.erase 2).card ≤ v_2(n) + 1`.
2. **Dyadic elimination of `{2, 3}` and exponent-parity split**: since `Nat.log2 2 = Nat.log2 3 = 1`,
   the primes `2` and `3` together contribute at most `1` occupied dyadic band, and every remaining
   prime `p ∈ n.primeFactors` with `v_p(n) ≠ 1` satisfies `5 ≤ p` and `2 ≤ v_p(n)`, partitioning
   into even-exponent repeated primes (`2 ≤ v_p(n)`, `v_p(n) % 2 = 0`) and odd-exponent repeated
   primes (`3 ≤ v_p(n)`, `v_p(n) % 2 = 1`).
3. **Arithmetic invariants for each parity class**:
   - Even exponents (`H1`): `(1 + p ^ e) % 8 = 2`, `¬ 3 ∣ 1 + p ^ e`, and the odd half-component
     `H = (1 + p ^ e) / 2` satisfies `Odd H`, `13 ≤ H`, `H ∣ n`, and `Nat.Coprime H (6 * p)`.
   - Odd exponents (`H2`): `1 + p ∣ 1 + p ^ e`, `1 + p ∣ 2 * n`, and the odd cyclotomic cofactor
     `C = (1 + p ^ e) / (1 + p)` satisfies `Odd C`, `p ^ 2 - p + 1 ≤ C`, `Nat.Coprime C p`,
     and `ordCompl[2] (1 + p) * C ∣ n`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R1

open Finset
open scoped BigOperators

/-- Uniform bound on occupied dyadic bands for even-exponent repeated odd primes `p ≥ 5`
(`2 ≤ v_p(n)`, `v_p(n) % 2 = 0`), carrying the seed divisibility `1 + 2 ^ v_2(n) ∣ n`,
the odd-prime count bound, and the exact 2-adic, 3-adic, and odd-half-component invariants. -/
def H1 : Prop :=
  ∃ K₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    1 + 2 ^ n.factorization 2 ∣ n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 →
    (∀ p ∈ n.primeFactors, 5 ≤ p → 2 ≤ n.factorization p → n.factorization p % 2 = 0 →
      (1 + p ^ n.factorization p) % 8 = 2 ∧
      ¬ 3 ∣ 1 + p ^ n.factorization p ∧
      Odd ((1 + p ^ n.factorization p) / 2) ∧
      13 ≤ (1 + p ^ n.factorization p) / 2 ∧
      (1 + p ^ n.factorization p) / 2 ∣ n ∧
      Nat.Coprime ((1 + p ^ n.factorization p) / 2) (6 * p)) →
    ((n.primeFactors.filter (fun p => 5 ≤ p ∧ 2 ≤ n.factorization p ∧
      n.factorization p % 2 = 0)).image Nat.log2).card ≤ K₁

/-- Uniform bound on occupied dyadic bands for odd-exponent repeated odd primes `p ≥ 5`
(`3 ≤ v_p(n)`, `v_p(n) % 2 = 1`), carrying the seed divisibility `1 + 2 ^ v_2(n) ∣ n`,
the odd-prime count bound, and the odd cyclotomic cofactor invariants. -/
def H2 : Prop :=
  ∃ K₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    1 + 2 ^ n.factorization 2 ∣ n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 →
    (∀ p ∈ n.primeFactors, 5 ≤ p → 3 ≤ n.factorization p → n.factorization p % 2 = 1 →
      1 + p ∣ 1 + p ^ n.factorization p ∧
      1 + p ∣ 2 * n ∧
      Odd ((1 + p ^ n.factorization p) / (1 + p)) ∧
      p ^ 2 - p + 1 ≤ (1 + p ^ n.factorization p) / (1 + p) ∧
      ordCompl[2] (1 + p) * ((1 + p ^ n.factorization p) / (1 + p)) ∣ n ∧
      Nat.Coprime ((1 + p ^ n.factorization p) / (1 + p)) p) →
    ((n.primeFactors.filter (fun p => 5 ≤ p ∧ 3 ≤ n.factorization p ∧
      n.factorization p % 2 = 1)).image Nat.log2).card ≤ K₂

lemma card_odd_primeFactors_le {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  have hbal := OMA.R_Erdos1052_erdos_1052_R4.balance_eq h
  have hev : ∀ p ∈ n.primeFactors.erase 2, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    obtain ⟨hp2, hpm⟩ := Finset.mem_erase.mp hp
    have hpo : Odd p := (Nat.prime_of_mem_primeFactors hpm).odd_of_ne_two hp2
    rw [add_comm, ← even_iff_two_dvd]
    exact hpo.pow.add_one
  have hdvd : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← hbal, ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ hev).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _))
  have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by have := h.2; omega)).mp hdvd
  rw [Nat.factorization_mul (by norm_num) h.2.ne', Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two] at hle
  omega

lemma two_mem_primeFactors {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    2 ∈ n.primeFactors := by
  by_contra h2not
  have hnot2 : ¬ 2 ∣ n := fun hd =>
    h2not (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, h.2.ne'⟩)
  have hf2 : n.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hnot2
  have herase : n.primeFactors.erase 2 = n.primeFactors := by
    ext p
    simp only [Finset.mem_erase, and_iff_right_iff_imp]
    rintro hp rfl
    exact h2not hp
  have hcard : n.primeFactors.card ≤ 1 := by
    have hc := card_odd_primeFactors_le h
    rw [herase, hf2] at hc
    exact hc
  have hbal := OMA.R_Erdos1052_erdos_1052_R4.balance_eq h
  interval_cases hkc : n.primeFactors.card
  · have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp hkc
    rw [hemp, Finset.prod_empty] at hbal
    have := h.2
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hkc
    have hself := OMA.R_Erdos1052_erdos_1052_R4.prod_ppow_eq h.2.ne'
    rw [hp, Finset.prod_singleton] at hbal hself
    have hn1 : n = 1 := by omega
    subst hn1
    simp at hkc

lemma one_add_two_pow_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    1 + 2 ^ n.factorization 2 ∣ n := by
  have h2mem := two_mem_primeFactors h
  have hbal := OMA.R_Erdos1052_erdos_1052_R4.balance_eq h
  have hdvd : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← hbal]
    exact Finset.dvd_prod_of_mem _ h2mem
  have he1 : 1 ≤ n.factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors h2mem)
  have hodd : Odd (1 + 2 ^ n.factorization 2) := by
    rw [add_comm]
    exact Even.add_one ((Nat.even_pow' (by omega)).mpr even_two)
  exact (Nat.coprime_two_left.mpr hodd).symm.dvd_of_dvd_mul_left hdvd

lemma one_add_even_pow_mod_eight {p e : ℕ} (hp : Odd p) (he : Even e) :
    (1 + p ^ e) % 8 = 2 := by
  obtain ⟨m, rfl⟩ := he
  obtain ⟨t, rfl⟩ := hp
  have hsq : (2 * t + 1) ^ 2 % 8 = 1 := by
    have : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
    rw [this]
    obtain ⟨k, hk⟩ := Nat.even_mul_succ_self t
    omega
  have hpow : ∀ k : ℕ, (2 * t + 1) ^ (2 * k) % 8 = 1 := by
    intro k
    rw [pow_mul]
    induction k with
    | zero => simp
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih, hsq]
  have hm := hpow m
  rw [show m + m = 2 * m by omega]
  omega

lemma not_three_dvd_one_add_even_pow {p e : ℕ} (he : Even e) :
    ¬ 3 ∣ 1 + p ^ e := by
  obtain ⟨m, rfl⟩ := he
  have hsq : p ^ 2 % 3 = 0 ∨ p ^ 2 % 3 = 1 := by
    rw [sq, Nat.mul_mod]
    have : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases this with h | h | h <;> (rw [h]; norm_num)
  have hpow : ∀ k : ℕ, p ^ (2 * k) % 3 = 0 ∨ p ^ (2 * k) % 3 = 1 := by
    intro k
    rw [pow_mul]
    induction k with
    | zero => right; simp
    | succ j ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h1 | h1 <;> rcases hsq with h2 | h2 <;> (rw [h1, h2]; norm_num)
  have hm := hpow m
  rw [show m + m = 2 * m by omega]
  omega

lemma even_pow_half_invariants {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hpm : p ∈ n.primeFactors) (hp5 : 5 ≤ p) (he2 : 2 ≤ n.factorization p)
    (hev : n.factorization p % 2 = 0) :
    (1 + p ^ n.factorization p) % 8 = 2 ∧
    ¬ 3 ∣ 1 + p ^ n.factorization p ∧
    Odd ((1 + p ^ n.factorization p) / 2) ∧
    13 ≤ (1 + p ^ n.factorization p) / 2 ∧
    (1 + p ^ n.factorization p) / 2 ∣ n ∧
    Nat.Coprime ((1 + p ^ n.factorization p) / 2) (6 * p) := by
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpm
  have heven : Even (n.factorization p) := Nat.even_iff.mpr hev
  have hmod8 : (1 + p ^ n.factorization p) % 8 = 2 :=
    one_add_even_pow_mod_eight (hp.odd_of_ne_two (by omega)) heven
  have hn3 : ¬ 3 ∣ 1 + p ^ n.factorization p := not_three_dvd_one_add_even_pow heven
  have h2mul : 2 * ((1 + p ^ n.factorization p) / 2) = 1 + p ^ n.factorization p := by omega
  have hoddH : Odd ((1 + p ^ n.factorization p) / 2) := by
    rw [Nat.odd_iff]
    omega
  have hge13 : 13 ≤ (1 + p ^ n.factorization p) / 2 := by
    have hp2 : 25 ≤ p ^ 2 := by nlinarith
    have hpe : p ^ 2 ≤ p ^ n.factorization p := Nat.pow_le_pow_right (by omega) he2
    omega
  have hHdvd : (1 + p ^ n.factorization p) / 2 ∣ n := by
    have hfac_dvd : 1 + p ^ n.factorization p ∣ 2 * n := by
      rw [← OMA.R_Erdos1052_erdos_1052_R4.balance_eq h]
      exact Finset.dvd_prod_of_mem _ hpm
    rw [← h2mul] at hfac_dvd
    exact Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 2) hfac_dvd
  have hcop2 : Nat.Coprime ((1 + p ^ n.factorization p) / 2) 2 :=
    (Nat.coprime_two_left.mpr hoddH).symm
  have hcop3 : Nat.Coprime ((1 + p ^ n.factorization p) / 2) 3 :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr (fun hd => hn3 (h2mul ▸ hd.mul_left 2))).symm
  have hcopp : Nat.Coprime ((1 + p ^ n.factorization p) / 2) p := by
    refine (hp.coprime_iff_not_dvd.mpr fun hd => ?_).symm
    have hd1 : p ∣ 1 + p ^ n.factorization p := h2mul ▸ hd.mul_left 2
    have hdp : p ∣ p ^ n.factorization p := dvd_pow_self p (by omega)
    exact hp.not_dvd_one ((Nat.dvd_add_left hdp).mp hd1)
  have hcop6 : Nat.Coprime ((1 + p ^ n.factorization p) / 2) 6 := by
    simpa [show (6 : ℕ) = 2 * 3 by norm_num] using hcop2.mul_right hcop3
  exact ⟨hmod8, hn3, hoddH, hge13, hHdvd, hcop6.mul_right hcopp⟩

lemma one_add_dvd_one_add_odd_pow {p e : ℕ} (he : Odd e) :
    1 + p ∣ 1 + p ^ e := by
  obtain ⟨k, rfl⟩ := he
  cases p with
  | zero => simp
  | succ t =>
    induction k with
    | zero => simp
    | succ j ih =>
      have hstep : 1 + (t + 1) ^ (2 * (j + 1) + 1) =
          (1 + (t + 1) ^ (2 * j + 1)) + (1 + (t + 1)) * ((t + 1) ^ (2 * j + 1) * t) := by ring
      rw [hstep]
      exact dvd_add ih (dvd_mul_right _ _)

lemma odd_pow_cofactor_mul {p e : ℕ} (he : Odd e) :
    (1 + p) * ((1 + p ^ e) / (1 + p)) = 1 + p ^ e :=
  Nat.mul_div_cancel' (one_add_dvd_one_add_odd_pow he)

lemma odd_pow_cofactor_step (p k : ℕ) (hp : 1 ≤ p) :
    (1 + p ^ (2 * (k + 1) + 1)) / (1 + p) =
      (1 + p ^ (2 * k + 1)) / (1 + p) + p ^ (2 * k + 1) * (p - 1) := by
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < 1 + p)
  rw [odd_pow_cofactor_mul ⟨k + 1, rfl⟩, mul_add (1 + p), odd_pow_cofactor_mul ⟨k, rfl⟩]
  cases p with
  | zero => omega
  | succ t =>
    simp only [Nat.add_sub_cancel]
    ring

lemma odd_cofactor_of_odd_pow {p e : ℕ} (hp : Odd p) (he : Odd e) :
    Odd ((1 + p ^ e) / (1 + p)) := by
  obtain ⟨t, rfl⟩ := hp
  obtain ⟨k, rfl⟩ := he
  induction k with
  | zero =>
    have h1 : 1 + (2 * t + 1) ^ (2 * 0 + 1) = 1 + (2 * t + 1) := by ring
    rw [h1, Nat.div_self (by omega)]
    exact odd_one
  | succ j ih =>
    rw [odd_pow_cofactor_step (2 * t + 1) j (by omega)]
    obtain ⟨m, hm⟩ := ih
    refine ⟨m + (2 * t + 1) ^ (2 * j + 1) * t, ?_⟩
    rw [hm]
    simp only [Nat.add_sub_cancel]
    ring

lemma cofactor_mod_self_eq_one {p e : ℕ} (hp : 2 ≤ p) (he : Odd e) :
    ((1 + p ^ e) / (1 + p)) % p = 1 := by
  obtain ⟨k, rfl⟩ := he
  induction k with
  | zero =>
    have h1 : 1 + p ^ (2 * 0 + 1) = 1 + p := by ring
    rw [h1, Nat.div_self (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  | succ j ih =>
    rw [odd_pow_cofactor_step p j (by omega)]
    have hmul : p ^ (2 * j + 1) * (p - 1) = p * (p ^ (2 * j) * (p - 1)) := by
      rw [pow_succ', mul_assoc]
    rw [hmul, Nat.add_mul_mod_self_left, ih]

lemma cofactor_coprime_base {p e : ℕ} (hp : 2 ≤ p) (he : Odd e) :
    Nat.Coprime ((1 + p ^ e) / (1 + p)) p := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, cofactor_mod_self_eq_one hp he]
  simp

lemma cofactor_ge_sq_sub_add_one {p e : ℕ} (hp : 2 ≤ p) (he3 : 3 ≤ e) (he : Odd e) :
    p ^ 2 - p + 1 ≤ (1 + p ^ e) / (1 + p) := by
  obtain ⟨k, rfl⟩ := he
  have hk : 1 ≤ k := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hmono : ∀ j : ℕ,
      (1 + p ^ (2 * 1 + 1)) / (1 + p) ≤ (1 + p ^ (2 * (j + 1) + 1)) / (1 + p) := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ i ih =>
      rw [odd_pow_cofactor_step p (i + 1) (by omega)]
      exact ih.trans (Nat.le_add_right _ _)
  have hbase : (1 + p ^ (2 * 1 + 1)) / (1 + p) = p ^ 2 - p + 1 := by
    rw [show 2 * 1 + 1 = 2 * (0 + 1) + 1 by rfl, odd_pow_cofactor_step p 0 (by omega)]
    have h1 : 1 + p ^ (2 * 0 + 1) = 1 + p := by ring
    rw [h1, Nat.div_self (by omega), pow_one]
    cases p with
    | zero => omega
    | succ t =>
      simp only [Nat.add_sub_cancel]
      have hsq : (t + 1) ^ 2 = (t + 1) * t + (t + 1) := by ring
      rw [hsq, Nat.add_sub_cancel]
      ring
  exact hbase ▸ hmono m

lemma odd_pow_cofactor_invariants {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hpm : p ∈ n.primeFactors) (hp5 : 5 ≤ p) (he3 : 3 ≤ n.factorization p)
    (hodd_mod : n.factorization p % 2 = 1) :
    1 + p ∣ 1 + p ^ n.factorization p ∧
    1 + p ∣ 2 * n ∧
    Odd ((1 + p ^ n.factorization p) / (1 + p)) ∧
    p ^ 2 - p + 1 ≤ (1 + p ^ n.factorization p) / (1 + p) ∧
    ordCompl[2] (1 + p) * ((1 + p ^ n.factorization p) / (1 + p)) ∣ n ∧
    Nat.Coprime ((1 + p ^ n.factorization p) / (1 + p)) p := by
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpm
  have hodd : Odd (n.factorization p) := Nat.odd_iff.mpr hodd_mod
  have hfac_dvd : 1 + p ^ n.factorization p ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R4.balance_eq h]
    exact Finset.dvd_prod_of_mem _ hpm
  have hdvd_pow : 1 + p ∣ 1 + p ^ n.factorization p := one_add_dvd_one_add_odd_pow hodd
  have h1p : 1 + p ∣ 2 * n := hdvd_pow.trans hfac_dvd
  have hcof_odd : Odd ((1 + p ^ n.factorization p) / (1 + p)) :=
    odd_cofactor_of_odd_pow (hp.odd_of_ne_two (by omega)) hodd
  have hcof_ge : p ^ 2 - p + 1 ≤ (1 + p ^ n.factorization p) / (1 + p) :=
    cofactor_ge_sq_sub_add_one (by omega) he3 hodd
  have hcof_cop : Nat.Coprime ((1 + p ^ n.factorization p) / (1 + p)) p :=
    cofactor_coprime_base (by omega) hodd
  have hmul_dvd : ordCompl[2] (1 + p) * ((1 + p ^ n.factorization p) / (1 + p)) ∣ 2 * n := by
    calc ordCompl[2] (1 + p) * ((1 + p ^ n.factorization p) / (1 + p))
        ∣ (1 + p) * ((1 + p ^ n.factorization p) / (1 + p)) :=
          Nat.mul_dvd_mul_right (Nat.ordCompl_dvd (1 + p) 2) _
      _ = 1 + p ^ n.factorization p := odd_pow_cofactor_mul hodd
      _ ∣ 2 * n := hfac_dvd
  have hcop_ord : Nat.Coprime (ordCompl[2] (1 + p)) 2 :=
    (Nat.coprime_ordCompl Nat.prime_two (by omega)).symm
  have hcop_cof : Nat.Coprime ((1 + p ^ n.factorization p) / (1 + p)) 2 :=
    (Nat.coprime_two_left.mpr hcof_odd).symm
  have hord_mul : ordCompl[2] (1 + p) * ((1 + p ^ n.factorization p) / (1 + p)) ∣ n :=
    (hcop_ord.mul_left hcop_cof).dvd_of_dvd_mul_left hmul_dvd
  exact ⟨hdvd_pow, h1p, hcof_odd, hcof_ge, hord_mul, hcof_cop⟩

lemma dyadic_repeated_card_le {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ((n.primeFactors.filter (fun p => n.factorization p ≠ 1)).image Nat.log2).card ≤
      1 +
      ((n.primeFactors.filter (fun p => 5 ≤ p ∧ 2 ≤ n.factorization p ∧
        n.factorization p % 2 = 0)).image Nat.log2).card +
      ((n.primeFactors.filter (fun p => 5 ≤ p ∧ 3 ≤ n.factorization p ∧
        n.factorization p % 2 = 1)).image Nat.log2).card := by
  have hsub : (n.primeFactors.filter (fun p => n.factorization p ≠ 1)).image Nat.log2 ⊆
      insert 1 (((n.primeFactors.filter (fun p => 5 ≤ p ∧ 2 ≤ n.factorization p ∧
        n.factorization p % 2 = 0)).image Nat.log2) ∪
      ((n.primeFactors.filter (fun p => 5 ≤ p ∧ 3 ≤ n.factorization p ∧
        n.factorization p % 2 = 1)).image Nat.log2)) := by
    intro b hb
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hpm, hne1⟩ := Finset.mem_filter.mp hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpm
    have he1 : 1 ≤ n.factorization p :=
      hprime.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors hpm)
    have he2 : 2 ≤ n.factorization p := by omega
    by_cases hp5 : 5 ≤ p
    · apply Finset.mem_insert_of_mem
      by_cases hmod : n.factorization p % 2 = 0
      · exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpm, hp5, he2, hmod⟩, rfl⟩)
      · have hmod1 : n.factorization p % 2 = 1 := by omega
        have he3 : 3 ≤ n.factorization p := by omega
        exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpm, hp5, he3, hmod1⟩, rfl⟩)
    · have hp_cases : p = 2 ∨ p = 3 := by
        have hp2 : 2 ≤ p := hprime.two_le
        have hp4 : p ≠ 4 := by
          rintro rfl
          norm_num at hprime
        omega
      rcases hp_cases with rfl | rfl
      · rw [show Nat.log2 2 = 1 by decide]
        exact Finset.mem_insert_self _ _
      · rw [show Nat.log2 3 = 1 by decide]
        exact Finset.mem_insert_self _ _
  calc ((n.primeFactors.filter (fun p => n.factorization p ≠ 1)).image Nat.log2).card
      ≤ (insert 1 (((n.primeFactors.filter (fun p => 5 ≤ p ∧ 2 ≤ n.factorization p ∧
          n.factorization p % 2 = 0)).image Nat.log2) ∪
        ((n.primeFactors.filter (fun p => 5 ≤ p ∧ 3 ≤ n.factorization p ∧
          n.factorization p % 2 = 1)).image Nat.log2))).card := Finset.card_le_card hsub
    _ ≤ (((n.primeFactors.filter (fun p => 5 ≤ p ∧ 2 ≤ n.factorization p ∧
          n.factorization p % 2 = 0)).image Nat.log2) ∪
        ((n.primeFactors.filter (fun p => 5 ≤ p ∧ 3 ≤ n.factorization p ∧
          n.factorization p % 2 = 1)).image Nat.log2)).card + 1 := Finset.card_insert_le _ _
    _ ≤ ((n.primeFactors.filter (fun p => 5 ≤ p ∧ 2 ≤ n.factorization p ∧
          n.factorization p % 2 = 0)).image Nat.log2).card +
        ((n.primeFactors.filter (fun p => 5 ≤ p ∧ 3 ≤ n.factorization p ∧
          n.factorization p % 2 = 1)).image Nat.log2).card + 1 :=
        Nat.add_le_add_right (Finset.card_union_le _ _) 1
    _ = _ := by omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3.H2 := by
  rintro ⟨K1, hK1⟩ ⟨K2, hK2⟩
  refine ⟨1 + K1 + K2, fun n hn => ?_⟩
  have hseed := one_add_two_pow_dvd hn
  have hcard := card_odd_primeFactors_le hn
  have heven := hK1 n hn hseed hcard (fun p hpm hp5 he2 hev =>
    even_pow_half_invariants hn hpm hp5 he2 hev)
  have hodd := hK2 n hn hseed hcard (fun p hpm hp5 he3 hmod =>
    odd_pow_cofactor_invariants hn hpm hp5 he3 hmod)
  have hsplit := dyadic_repeated_card_le hn
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R1
