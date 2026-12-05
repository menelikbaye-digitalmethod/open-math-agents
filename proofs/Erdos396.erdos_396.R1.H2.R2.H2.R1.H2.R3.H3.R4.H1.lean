import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R4
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R3.H3.R4.H1`

1. Arbitrary-`B` primorial lifting (`M = (k + 1)! ^ 2 * ∏_{q ≤ B, prime} q`) discharges all
   `p ≤ k + 1` via factorial-square stability and excludes all `k + 1 < p ≤ B` from dividing `n - i`.
2. By Kummer's theorem (`Nat.factorization_choose'`), `p ∣ q.centralBinom` implies at least
   one carry position `j ∈ Icc 1 (Nat.log p (2 * q))` with `p ^ j ≤ 2 * (q % p ^ j)`.
-/

open Finset

private lemma sum_padicValNat_succ_eq_fac {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ∑ i ∈ range m, padicValNat p (i + 1) = padicValNat p m.factorial := by
  have : Fact p.Prime := ⟨hp⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m), add_comm]

private lemma padicValNat_sub_le {p n i L : ℕ} (hp : p.Prime) (hi : i < n)
    (hdvd : p ^ L ∣ n + 1) (hlt : padicValNat p (i + 1) < L) :
    padicValNat p (n - i) ≤ padicValNat p (i + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p (i + 1)
  by_contra hgt
  have hdvd_sub : p ^ (v + 1) ∣ n - i :=
    (padicValNat_dvd_iff_le (by omega : n - i ≠ 0)).mpr (by omega)
  have hdvd_n1 : p ^ (v + 1) ∣ n + 1 := (Nat.pow_dvd_pow p (by omega)).trans hdvd
  have hsum : (n - i) + (i + 1) = n + 1 := by omega
  have hdvd_i1 : p ^ (v + 1) ∣ i + 1 :=
    (Nat.dvd_add_right hdvd_sub).mp (hsum.symm ▸ hdvd_n1)
  have hle : v + 1 ≤ padicValNat p (i + 1) :=
    (padicValNat_dvd_iff_le (Nat.succ_ne_zero i)).mp hdvd_i1
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R4.H1 := by
  constructor
  · intro k B hk hkB
    let P := (range (B + 1)).filter Nat.Prime
    let M := (Nat.factorial (k + 1)) ^ 2 * ∏ q ∈ P, q
    have hP_pos : 0 < ∏ q ∈ P, q := Finset.prod_pos fun q hq => (mem_filter.mp hq).2.pos
    have hfac_ge : k + 1 ≤ Nat.factorial (k + 1) := Nat.self_le_factorial (k + 1)
    have hM_gt : k + 1 < M := by
      have hsq : k + 1 < (Nat.factorial (k + 1)) ^ 2 := by nlinarith
      have hmul : (Nat.factorial (k + 1)) ^ 2 ≤ M := Nat.le_mul_of_pos_right _ hP_pos
      omega
    refine ⟨hM_gt, ?_, ?_⟩
    · intro p hp hpdvd
      rcases hp.dvd_mul.mp hpdvd with hfac_sq | hprim
      · have hle := hp.dvd_factorial.mp (hp.dvd_of_dvd_pow hfac_sq)
        omega
      · obtain ⟨q, hqP, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hprim
        have hq := mem_filter.mp hqP
        have hpeq := (Nat.prime_dvd_prime_iff_eq hp hq.2).mp hpq
        subst hpeq
        exact Nat.lt_succ_iff.mp (mem_range.mp hq.1)
    · intro t
      let n := M * (t + 1) - 1
      have hM_le : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
      have hkn : k + 1 ≤ n := by dsimp [n]; omega
      have hn1 : n + 1 = M * (t + 1) := by dsimp [n]; omega
      have hfac_dvd_n1 : (Nat.factorial (k + 1)) ^ 2 ∣ n + 1 := by
        rw [hn1]
        exact (dvd_mul_right _ _).trans (dvd_mul_right M (t + 1))
      refine ⟨hkn, ?_, ?_⟩
      · intro p hp hpk
        have : Fact p.Prime := ⟨hp⟩
        have hfac_ne0 : Nat.factorial (k + 1) ≠ 0 := Nat.factorial_ne_zero (k + 1)
        have hch_ne0 : Nat.choose n (k + 1) ≠ 0 := (Nat.choose_pos hkn).ne'
        set L := padicValNat p (Nat.factorial (k + 1)) + 1
        have hv1 : 1 ≤ padicValNat p (Nat.factorial (k + 1)) :=
          one_le_padicValNat_of_dvd hfac_ne0 (Nat.dvd_factorial hp.pos hpk)
        have hpow_fac : p ^ L ∣ (Nat.factorial (k + 1)) ^ 2 := by
          rw [padicValNat_dvd_iff_le (pow_ne_zero 2 hfac_ne0), sq,
            padicValNat.mul hfac_ne0 hfac_ne0]
          dsimp [L]; omega
        have hpow_n1 : p ^ L ∣ n + 1 := hpow_fac.trans hfac_dvd_n1
        have hlhs : (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p ≤ L := by
          have hmul_eq : Nat.factorial (k + 1) * Nat.choose n (k + 1) = n.descFactorial (k + 1) :=
            (Nat.descFactorial_eq_factorial_mul_choose n (k + 1)).symm
          have hfac_add : (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p =
              (n.descFactorial (k + 1)).factorization p := by
            rw [← hmul_eq, Nat.factorization_mul hfac_ne0 hch_ne0, Finsupp.add_apply]
          rw [hfac_add, Nat.descFactorial_eq_prod_range]
          have hne : ∀ i ∈ range (k + 1), n - i ≠ 0 := fun i hi => by
            have := mem_range.mp hi; omega
          rw [Nat.factorization_prod hne, Finsupp.finset_sum_apply]
          calc ∑ i ∈ range (k + 1), (n - i).factorization p
              = ∑ i ∈ range (k + 1), padicValNat p (n - i) :=
                Finset.sum_congr rfl fun i _ => Nat.factorization_def (n - i) hp
            _ ≤ ∑ i ∈ range (k + 1), padicValNat p (i + 1) := by
                refine Finset.sum_le_sum fun i hi => ?_
                have hik : i < k + 1 := mem_range.mp hi
                have hi_le : padicValNat p (i + 1) ≤ padicValNat p (Nat.factorial (k + 1)) :=
                  (padicValNat_dvd_iff_le hfac_ne0).mp
                    (pow_padicValNat_dvd.trans (Nat.dvd_factorial (Nat.succ_pos i) (by omega)))
                exact padicValNat_sub_le hp (by omega) hpow_n1 (by dsimp [L]; omega)
            _ = padicValNat p (Nat.factorial (k + 1)) := sum_padicValNat_succ_eq_fac hp (k + 1)
            _ ≤ L := Nat.le_succ _
        have hL_log : L ≤ Nat.log p (2 * n) := by
          have hle1 : p ^ L ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hpow_n1
          exact Nat.le_log_of_pow_le hp.one_lt (by omega)
        have hsub : Icc 1 L ⊆ (Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
          intro j hj
          obtain ⟨hj1, hjL⟩ := mem_Icc.mp hj
          refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hj1, hjL.trans hL_log⟩, ?_⟩
          have hdvd_j : p ^ j ∣ n + 1 := (Nat.pow_dvd_pow p hjL).trans hpow_n1
          obtain ⟨q, hq⟩ := hdvd_j
          have hq1 : 1 ≤ q := by
            by_contra h0
            have : q = 0 := by omega
            rw [this, mul_zero] at hq; omega
          have hpj2 : 2 ≤ p ^ j := by
            have h1 : p ≤ p ^ j := Nat.le_self_pow (by omega) p
            have h2 := hp.two_le; omega
          have hn_eq : n = p ^ j * (q - 1) + (p ^ j - 1) := by
            have : p ^ j * (q - 1) + p ^ j = p ^ j * q := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hq1]
            omega
          have hmod : n % p ^ j = p ^ j - 1 := by
            rw [hn_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]; omega
        have hcard : L ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
          have hc := Finset.card_le_card hsub
          simpa [Nat.card_Icc] using hc
        exact hlhs.trans hcard
      · intro p hp hkp hpB i hik hpdvd
        have hp_mem : p ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩
        have hp_dvd_n1 : p ∣ n + 1 := by
          rw [hn1]
          exact ((Finset.dvd_prod_of_mem _ hp_mem).trans (dvd_mul_left _ _)).trans (dvd_mul_right M (t + 1))
        have hsplit : (n - i) + (i + 1) = n + 1 := by omega
        have hp_dvd_i1 : p ∣ i + 1 := (Nat.dvd_add_right hpdvd).mp (hsplit.symm ▸ hp_dvd_n1)
        have hle := Nat.le_of_dvd (Nat.succ_pos i) hp_dvd_i1
        omega
  · intro p q hp hcb
    have hpos : 1 ≤ q.centralBinom.factorization p :=
      (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero q)).mp hcb
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (q + q)))] at hpos
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hpos)
    rw [mem_filter, mem_Ico] at hj
    refine Finset.card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_Icc.mpr ⟨hj.1.1, ?_⟩, ?_⟩⟩
    · rw [two_mul]; omega
    · omega

