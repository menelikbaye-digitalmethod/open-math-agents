import OMAReductions.R_Erdos396_erdos_396_R30
import Mathlib

/-!
# Erdos396.erdos_396.R30.H1

* Lucas' theorem (`Choose.choose_modEq_prod_range_choose_nat`) gives the digitwise congruence.
* Kummer (`Nat.factorization_choose'`): `p ∣ C(2n, n)` iff some `p ^ i ≤ 2 (n mod p ^ i)` with
  `1 ≤ i < a`; this happens iff some base-`p` digit `d_j` of `n` has `p ≤ 2 d_j`.
* For the falling factorial: a prime `p > max k √n` divides at most one of the `k + 1`
  consecutive factors, and only to the first power (`n < p ^ 2`), so the high-prime condition plus
  the low-prime comparison give divisibility via factorizations.
-/

namespace OMA.P_Erdos396_R30_H1

open Finset

lemma two_mod_lt (p n : ℕ) : ∀ i, (∀ j < i, 2 * (n / p ^ j % p) < p) →
    2 * (n % p ^ i) < p ^ i := by
  intro i
  induction i with
  | zero => intro _; simp [Nat.mod_one]
  | succ i ih =>
    intro h
    have h1 := ih (fun j hj => h j (by omega))
    have h2 := h i (by omega)
    rw [Nat.mod_pow_succ, pow_succ]
    generalize n % p ^ i = x at h1 ⊢
    generalize n / p ^ i % p = d at h2 ⊢
    generalize p ^ i = P at h1 ⊢
    nlinarith [Nat.mul_le_mul_left P (show 2 * d + 1 ≤ p by omega)]

lemma lucas_central (n p a : ℕ) (hp : p.Prime) (ha : 2 * n < p ^ a) :
    n.centralBinom % p =
      (∏ i ∈ range a, (((2 * n) / p ^ i) % p).choose ((n / p ^ i) % p)) % p := by
  haveI := Fact.mk hp
  rw [Nat.centralBinom_eq_two_mul_choose]
  exact Choose.choose_modEq_prod_range_choose_nat ha (by omega)

lemma dvd_centralBinom_iff (n p a : ℕ) (hp : p.Prime) (ha : 2 * n < p ^ a) :
    p ∣ n.centralBinom ↔ ∃ i ∈ range a, p ≤ 2 * ((n / p ^ i) % p) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.centralBinom_zero, Nat.dvd_one, Nat.zero_div, Nat.zero_mod, mul_zero,
      nonpos_iff_eq_zero]
    constructor
    · intro h
      exact absurd h hp.one_lt.ne'
    · rintro ⟨i, _, h⟩
      exact absurd h hp.pos.ne'
  have hC : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  rw [hp.dvd_iff_one_le_factorization hC, Nat.centralBinom_eq_two_mul_choose,
    show 2 * n = n + n from two_mul n,
    Nat.factorization_choose' (n := n) (k := n) (b := a) hp
      (Nat.log_lt_of_lt_pow (by omega) (by omega)), Finset.one_le_card]
  constructor
  · rintro ⟨i, hi⟩
    rw [Finset.mem_filter, Finset.mem_Ico] at hi
    by_contra hcon
    push_neg at hcon
    have := two_mod_lt p n i (fun j hj => hcon j (Finset.mem_range.mpr (by omega)))
    omega
  · rintro ⟨j, hj, hd⟩
    rw [Finset.mem_range] at hj
    have hjp : j + 1 < a := by
      by_contra hcon
      have hja : a = j + 1 := by omega
      have h1 : p ^ j * (n / p ^ j % p) ≤ n :=
        calc p ^ j * (n / p ^ j % p) ≤ p ^ j * (n / p ^ j) :=
              Nat.mul_le_mul_left _ (Nat.mod_le _ _)
          _ ≤ n := Nat.mul_div_le n (p ^ j)
      have h2 : p ^ a = p ^ j * p := by rw [hja, pow_succ]
      rw [h2] at ha
      generalize n / p ^ j % p = d at h1 hd
      generalize p ^ j = P at h1 ha
      nlinarith [Nat.mul_le_mul_left P hd]
    refine ⟨j + 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hjp⟩, ?_⟩⟩
    rw [Nat.mod_pow_succ, pow_succ]
    generalize n % p ^ j = x
    generalize n / p ^ j % p = d at hd
    generalize p ^ j = P
    nlinarith [Nat.mul_le_mul_left P hd]

lemma no_two (n p a b : ℕ) (ha : p ∣ n - a) (hb : p ∣ n - b) (hab : a < b) (hbp : b < p)
    (hbn : b < n) : False := by
  obtain ⟨c1, hc1⟩ := ha
  obtain ⟨c2, hc2⟩ := hb
  have e : p * c1 = p * c2 + (b - a) := by omega
  rcases le_or_gt c1 c2 with h | h
  · have := Nat.mul_le_mul_left p h
    omega
  · have := Nat.mul_le_mul_left p (show c2 + 1 ≤ c1 by omega)
    rw [Nat.mul_add, mul_one] at this
    omega

lemma fact_desc_le_one (n k p : ℕ) (hp : p.Prime) (hkp : k < p) (hnp : n < p ^ 2)
    (hkn : k < n) : (n.descFactorial (k + 1)).factorization p ≤ 1 := by
  rw [Nat.descFactorial_eq_prod_range,
    Nat.factorization_prod (fun j hj => by rw [Finset.mem_range] at hj; omega),
    Finsupp.finsetSum_apply]
  calc ∑ j ∈ range (k + 1), (n - j).factorization p
      ≤ ∑ j ∈ range (k + 1), (if p ∣ n - j then 1 else 0) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [Finset.mem_range] at hj
        split_ifs with hd
        · by_contra hc
          push_neg at hc
          have h2 : p ^ 2 ∣ n - j := (hp.pow_dvd_iff_le_factorization (by omega)).mpr hc
          have := Nat.le_of_dvd (by omega) h2
          omega
        · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    _ = ((range (k + 1)).filter (fun j => p ∣ n - j)).card := by rw [Finset.card_filter]
    _ ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro a ha b hb
        rw [Finset.mem_filter, Finset.mem_range] at ha hb
        by_contra hab
        rcases Nat.lt_or_gt_of_ne hab with h | h
        · exact no_two n p a b ha.2 hb.2 h (by omega) (by omega)
        · exact no_two n p b a hb.2 ha.2 h (by omega) (by omega)

lemma partB (k n : ℕ) (hkn : k < n) : (n.descFactorial (k + 1) ∣ n.centralBinom ↔
    ((∀ p : ℕ, p.Prime → p ≤ max k (Nat.sqrt n) →
        (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p) ∧
      ∀ p : ℕ, p.Prime → max k (Nat.sqrt n) < p → p ∣ n.descFactorial (k + 1) →
        ∃ i ∈ Finset.range (Nat.log p (2 * n) + 1), p ≤ 2 * ((n / p ^ i) % p))) := by
  have hD : n.descFactorial (k + 1) ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
    omega
  have hC : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  have hlog : ∀ p, p.Prime → 2 * n < p ^ (Nat.log p (2 * n) + 1) :=
    fun p hp => Nat.lt_pow_succ_log_self hp.one_lt _
  constructor
  · intro h
    refine ⟨fun p _ _ => Finsupp.le_def.mp ((Nat.factorization_le_iff_dvd hD hC).mpr h) p,
      fun p hp _ hpd => ?_⟩
    exact (dvd_centralBinom_iff n p _ hp (hlog p hp)).mp (hpd.trans h)
  · rintro ⟨hs, hb⟩
    rw [← Nat.factorization_le_iff_dvd hD hC, Finsupp.le_def]
    intro p
    by_cases hp : p.Prime
    · by_cases hle : p ≤ max k (Nat.sqrt n)
      · exact hs p hp hle
      · push_neg at hle
        by_cases hpd : p ∣ n.descFactorial (k + 1)
        · have h1 := (dvd_centralBinom_iff n p _ hp (hlog p hp)).mpr (hb p hp hle hpd)
          have h2 := (hp.dvd_iff_one_le_factorization hC).mp h1
          have hkp : k < p := lt_of_le_of_lt (le_max_left _ _) hle
          have hsq : Nat.sqrt n < p := lt_of_le_of_lt (le_max_right _ _) hle
          have h3 := fact_desc_le_one n k p hp hkp (Nat.sqrt_lt'.mp hsq) hkn
          omega
        · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
          exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _

end OMA.P_Erdos396_R30_H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R30.H1 :=
  ⟨fun n p a hp ha => ⟨OMA.P_Erdos396_R30_H1.lucas_central n p a hp ha,
      OMA.P_Erdos396_R30_H1.dvd_centralBinom_iff n p a hp ha⟩,
    fun k n hkn => OMA.P_Erdos396_R30_H1.partB k n hkn⟩
