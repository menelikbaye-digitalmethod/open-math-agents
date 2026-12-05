import OMAReductions.R_Erdos396_erdos_396_R15
import Mathlib.Tactic

/-!
# Proof of Erdos396.erdos_396.R15.H1

Proves the Catalan–Binomial coprime equivalence (`n.descFactorial (k + 1) ∣ n.centralBinom ↔
n.choose (k + 1) ∣ catalan n`), coprimality `Nat.Coprime (n + 1) (n.choose (k + 1))`, small-prime
freeness of `n.choose (k + 1)`, and squarefreeness of `n.choose (k + 1)` under square-sieve
hypotheses along primorial-power progressions `∏_{q ≤ B} q ^ (k + 1) ∣ n + 1`.
-/

namespace ProofErdos396R15H1

open Finset

private lemma descFactorial_ne_zero_of_le {n m : ℕ} (h : m ≤ n) : n.descFactorial m ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ]
    exact mul_ne_zero (by omega) (ih (by omega))

private lemma descFactorial_factorization_eq_sum {n m : ℕ} (h : m ≤ n) (p : ℕ) :
    (n.descFactorial m).factorization p = ∑ i ∈ Finset.range m, (n - i).factorization p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, Finset.sum_range_succ, ← ih (by omega),
      Nat.factorization_mul (by omega) (descFactorial_ne_zero_of_le (by omega)),
      Finsupp.coe_add, Pi.add_apply, Nat.add_comm]

private lemma factorial_factorization_eq_sum (m p : ℕ) :
    (Nat.factorial m).factorization p = ∑ i ∈ Finset.range m, (i + 1).factorization p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Finset.sum_range_succ, ← ih,
      Nat.factorization_mul (by omega) (Nat.factorial_ne_zero m),
      Finsupp.coe_add, Pi.add_apply, Nat.add_comm]

private lemma valuation_sub_eq_of_pow_dvd {p k n i : ℕ} (hp : p.Prime)
    (hik : i ≤ k) (hkn : k < n) (hdvd : p ^ (k + 1) ∣ n + 1) :
    (n - i).factorization p = (i + 1).factorization p := by
  have hilt : i + 1 < p ^ (k + 1) := by
    have h1 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (k + 1) ≤ p ^ (k + 1) := Nat.pow_le_pow_left hp.two_le (k + 1)
    omega
  have hb_lt : (i + 1).factorization p < k + 1 := by
    by_contra hge
    have hd : p ^ (k + 1) ∣ i + 1 :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
    have hle : p ^ (k + 1) ≤ i + 1 := Nat.le_of_dvd (by omega) hd
    omega
  have hsum : (n - i) + (i + 1) = n + 1 := by omega
  have hdvd_b : p ^ ((i + 1).factorization p) ∣ (n - i) + (i + 1) :=
    hsum ▸ (pow_dvd_pow p (by omega)).trans hdvd
  have hdvd_b1 : p ^ ((i + 1).factorization p + 1) ∣ (n - i) + (i + 1) :=
    hsum ▸ (pow_dvd_pow p (by omega)).trans hdvd
  have hi_b : p ^ ((i + 1).factorization p) ∣ i + 1 :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
  have hni_b : p ^ ((i + 1).factorization p) ∣ n - i :=
    (Nat.dvd_add_iff_left hi_b).mpr hdvd_b
  have hle1 : (i + 1).factorization p ≤ (n - i).factorization p :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mp hni_b
  have hle2 : (n - i).factorization p ≤ (i + 1).factorization p := by
    by_contra hgt
    have hni_b1 : p ^ ((i + 1).factorization p + 1) ∣ n - i :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
    have hi_b1 : p ^ ((i + 1).factorization p + 1) ∣ i + 1 :=
      (Nat.dvd_add_iff_right hni_b1).mpr hdvd_b1
    have hbad : (i + 1).factorization p + 1 ≤ (i + 1).factorization p :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mp hi_b1
    omega
  exact le_antisymm hle2 hle1

private lemma prime_dvd_descFactorial_exists {n m p : ℕ} (hp : p.Prime) :
    p ∣ n.descFactorial m → ∃ i < m, p ∣ n - i := by
  induction m with
  | zero =>
    intro hd
    exact (hp.not_dvd_one (by simpa [Nat.descFactorial] using hd)).elim
  | succ m ih =>
    intro hd
    rw [Nat.descFactorial_succ] at hd
    rcases hp.dvd_mul.mp hd with hlast | hprev
    · exact ⟨m, Nat.lt_succ_self m, hlast⟩
    · obtain ⟨i, hi, hdvd⟩ := ih hprev
      exact ⟨i, by omega, hdvd⟩

private lemma buffer_not_dvd_descFactorial {k n p : ℕ} (hp : p.Prime) (hkn : k < n) (hpk : k + 1 < p)
    (hdvd : p ∣ n + 1) : ¬ p ∣ n.descFactorial (k + 1) := by
  intro hd
  obtain ⟨i, hi_lt, hp_ni⟩ := prime_dvd_descFactorial_exists hp hd
  have hsum : (n - i) + (i + 1) = n + 1 := by omega
  have hpi1 : p ∣ i + 1 := (Nat.dvd_add_iff_right hp_ni).mpr (hsum ▸ hdvd)
  have hle : p ≤ i + 1 := Nat.le_of_dvd (by omega) hpi1
  omega

private lemma descFactorial_fac_le_one_of_no_sq {k n p : ℕ} (hp : p.Prime) (hkn : k < n)
    (hpk : k + 1 < p) (hno_sq : ∀ i ≤ k, ¬ p ^ 2 ∣ n - i) :
    (n.descFactorial (k + 1)).factorization p ≤ 1 := by
  rw [descFactorial_factorization_eq_sum (by omega) p]
  by_cases hex : ∃ i ∈ Finset.range (k + 1), (n - i).factorization p ≠ 0
  · obtain ⟨i0, hi0_mem, _⟩ := hex
    have hi0_le : i0 ≤ k := by have := Finset.mem_range.mp hi0_mem; omega
    have hsingle : (∑ i ∈ Finset.range (k + 1), (n - i).factorization p) =
        (n - i0).factorization p := by
      refine Finset.sum_eq_single i0 ?_ (fun h => absurd hi0_mem h)
      intro j hj_mem hj_ne
      have hj_le : j ≤ k := by have := Finset.mem_range.mp hj_mem; omega
      by_contra hj_nz
      have hdi0 : p ^ 1 ∣ n - i0 :=
        (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
      have hdj : p ^ 1 ∣ n - j :=
        (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
      rw [pow_one] at hdi0 hdj
      by_cases hlt : i0 < j
      · have hdiff : (n - j) + (j - i0) = n - i0 := by omega
        have hd_sub : p ∣ j - i0 := (Nat.dvd_add_iff_right hdj).mpr (hdiff ▸ hdi0)
        have hple : p ≤ j - i0 := Nat.le_of_dvd (by omega) hd_sub
        omega
      · have hdiff : (n - i0) + (i0 - j) = n - j := by omega
        have hd_sub : p ∣ i0 - j := (Nat.dvd_add_iff_right hdi0).mpr (hdiff ▸ hdj)
        have hple : p ≤ i0 - j := Nat.le_of_dvd (by omega) hd_sub
        omega
    rw [hsingle]
    by_contra hge2
    exact hno_sq i0 hi0_le ((hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega))
  · push Not at hex
    rw [Finset.sum_eq_zero hex]
    exact Nat.zero_le 1

theorem prove_h1 : OMA.R_Erdos396_erdos_396_R15.H1 := by
  classical
  intro k B n hB hkn hM_dvd
  have hp_pow_dvd : ∀ p : ℕ, p.Prime → p ≤ B → p ^ (k + 1) ∣ n + 1 := by
    intro p hp hpB
    have hmem : p ∈ (Finset.Icc 1 B).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, hpB⟩, hp⟩
    exact (Finset.dvd_prod_of_mem (fun q => q ^ (k + 1)) hmem).trans hM_dvd
  have hchoose_pos : 0 < n.choose (k + 1) := Nat.choose_pos (by omega)
  have hchoose_nz : n.choose (k + 1) ≠ 0 := hchoose_pos.ne'
  have hfac_dvd : (k + 1).factorial ∣ n + 1 := by
    refine (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero (k + 1)) (by omega)).mp fun p => ?_
    by_cases hp : p.Prime
    · by_cases hpk : p ≤ k + 1
      · have hd := hp_pow_dvd p hp (by omega)
        have hge : k + 1 ≤ (n + 1).factorization p :=
          (hp.pow_dvd_iff_le_factorization (by omega)).mp hd
        exact ((Nat.factorization_factorial_le_div_pred hp (k + 1)).trans
          (Nat.div_le_self (k + 1) (p - 1))).trans hge
      · have hnot : ¬ p ∣ (k + 1).factorial := fun hd => by
          have := hp.dvd_factorial.mp hd; omega
        rw [Nat.factorization_eq_zero_of_not_dvd hnot]
        exact Nat.zero_le _
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hnot_dvd_small : ∀ p : ℕ, p.Prime → p ≤ B → ¬ p ∣ n.choose (k + 1) := by
    intro p hp hpB hdvd_ch
    by_cases hpk : p ≤ k + 1
    · have hd_pow := hp_pow_dvd p hp hpB
      have hdf_eq : (n.descFactorial (k + 1)).factorization p =
          ((k + 1).factorial).factorization p := by
        rw [descFactorial_factorization_eq_sum (by omega) p,
          factorial_factorization_eq_sum (k + 1) p]
        refine Finset.sum_congr rfl fun i hi => ?_
        exact valuation_sub_eq_of_pow_dvd hp (by have := Finset.mem_range.mp hi; omega) hkn hd_pow
      have hmul_fac : (n.descFactorial (k + 1)).factorization p =
          ((k + 1).factorial).factorization p + (n.choose (k + 1)).factorization p := by
        rw [Nat.descFactorial_eq_factorial_mul_choose n (k + 1),
          Nat.factorization_mul (Nat.factorial_ne_zero (k + 1)) hchoose_nz,
          Finsupp.coe_add, Pi.add_apply]
      have hpos_ch : 1 ≤ (n.choose (k + 1)).factorization p :=
        hp.factorization_pos_of_dvd hchoose_nz hdvd_ch
      omega
    · have hp_n1 : p ∣ n + 1 :=
        (dvd_pow_self p (by omega : k + 1 ≠ 0)).trans (hp_pow_dvd p hp hpB)
      have hp_df : p ∣ n.descFactorial (k + 1) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose n (k + 1)]
        exact dvd_mul_of_dvd_right hdvd_ch _
      exact buffer_not_dvd_descFactorial hp hkn (by omega) hp_n1 hp_df
  have hcop : Nat.Coprime (n + 1) (n.choose (k + 1)) := by
    rw [Nat.Coprime]
    by_contra hg_ne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg_ne
    have hp_n1 : p ∣ n + 1 := hpg.trans (Nat.gcd_dvd_left _ _)
    have hp_ch : p ∣ n.choose (k + 1) := hpg.trans (Nat.gcd_dvd_right _ _)
    by_cases hpB : p ≤ B
    · exact hnot_dvd_small p hp hpB hp_ch
    · have hp_df : p ∣ n.descFactorial (k + 1) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose n (k + 1)]
        exact dvd_mul_of_dvd_right hp_ch _
      exact buffer_not_dvd_descFactorial hp hkn (by omega) hp_n1 hp_df
  have hiff : n.descFactorial (k + 1) ∣ n.centralBinom ↔ n.choose (k + 1) ∣ catalan n := by
    obtain ⟨Q, hQ⟩ := hfac_dvd
    have hQ_dvd : Q ∣ n + 1 := ⟨(k + 1).factorial, by linarith⟩
    have hcop_Q : Nat.Coprime (n.choose (k + 1)) Q := hcop.symm.coprime_dvd_right hQ_dvd
    rw [Nat.descFactorial_eq_factorial_mul_choose n (k + 1),
      ← succ_mul_catalan_eq_centralBinom n, hQ, mul_assoc,
      mul_dvd_mul_iff_left (Nat.factorial_ne_zero (k + 1))]
    exact ⟨fun hd => hcop_Q.dvd_of_dvd_mul_left hd, fun hd => dvd_mul_of_dvd_right hd Q⟩
  have hsf_imp : (∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, ¬ p ^ 2 ∣ n - i) →
      Squarefree (n.choose (k + 1)) := by
    intro hno_sq
    refine (Nat.squarefree_iff_factorization_le_one hchoose_nz).mpr fun p => ?_
    by_cases hp : p.Prime
    · by_cases hpB : p ≤ B
      · rw [Nat.factorization_eq_zero_of_not_dvd (hnot_dvd_small p hp hpB)]
        exact Nat.zero_le _
      · have hnot_fac : ¬ p ∣ (k + 1).factorial := fun hd => by
          have := hp.dvd_factorial.mp hd; omega
        have hfac0 : ((k + 1).factorial).factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd hnot_fac
        have hmul_fac : (n.descFactorial (k + 1)).factorization p =
            ((k + 1).factorial).factorization p + (n.choose (k + 1)).factorization p := by
          rw [Nat.descFactorial_eq_factorial_mul_choose n (k + 1),
            Nat.factorization_mul (Nat.factorial_ne_zero (k + 1)) hchoose_nz,
            Finsupp.coe_add, Pi.add_apply]
        have hdf_le1 := descFactorial_fac_le_one_of_no_sq hp hkn (by omega) (hno_sq p hp (by omega))
        omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact ⟨hfac_dvd, hcop, hnot_dvd_small, hiff, hsf_imp⟩

end ProofErdos396R15H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R15.H1 :=
  ProofErdos396R15H1.prove_h1
