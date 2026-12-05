import OMAReductions.R_Erdos396_erdos_396_R9_H2_R2
import Mathlib

/-!
Erdos 396, R9.H2.R2, H3: odd large-prime local transfer.

Kummer carry counting: the carries of `u + u` in base `p` inject into the carries of `n + n`
when `n = p ^ v * u + i0` with `i0 < p ^ v`.
-/

namespace E396

open Finset

/-- Kummer count for the central binomial coefficient. -/
theorem centralBinom_fact {p m b : ℕ} (hp : p.Prime) (hb : Nat.log p (m + m) < b) :
    (Nat.centralBinom m).factorization p =
      ((Finset.Ico 1 b).filter (fun i => p ^ i ≤ m % p ^ i + m % p ^ i)).card := by
  have h := Nat.factorization_choose' (p := p) (n := m) (k := m) (b := b) hp hb
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  exact h

/-- Residue of a shifted multiple. -/
theorem shift_mod {p v t u i0 : ℕ} (hp : p.Prime) (hi0 : i0 < p ^ v) :
    (p ^ v * u + i0) % p ^ (v + t) = p ^ v * (u % p ^ t) + i0 := by
  have hpt : 0 < p ^ t := pow_pos hp.pos t
  have hr : u % p ^ t + 1 ≤ p ^ t := Nat.mod_lt u hpt
  have h1 : p ^ v * (u % p ^ t + 1) ≤ p ^ v * p ^ t := Nat.mul_le_mul_left _ hr
  have hlt : p ^ v * (u % p ^ t) + i0 < p ^ (v + t) := by
    rw [pow_add]
    have : p ^ v * (u % p ^ t + 1) = p ^ v * (u % p ^ t) + p ^ v := by ring
    omega
  have hu : u = p ^ t * (u / p ^ t) + u % p ^ t := (Nat.div_add_mod u (p ^ t)).symm
  have heq : p ^ v * u + i0 = p ^ (v + t) * (u / p ^ t) + (p ^ v * (u % p ^ t) + i0) := by
    conv_lhs => rw [hu]
    rw [pow_add]
    ring
  rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- Transfer of the central binomial valuation along `u ↦ p ^ v * u + i0`. -/
theorem centralBinom_transfer {p v u i0 : ℕ} (hp : p.Prime) (hi0 : i0 < p ^ v) :
    (Nat.centralBinom u).factorization p ≤
      (Nat.centralBinom (p ^ v * u + i0)).factorization p := by
  set n := p ^ v * u + i0 with hn
  set bu := Nat.log p (u + u) + 1 with hbu
  set bn := v + bu + Nat.log p (n + n) + 1 with hbn
  rw [centralBinom_fact (b := bu) hp (by omega), centralBinom_fact (b := bn) hp (by omega)]
  apply Finset.card_le_card_of_injOn (fun t => v + t)
  · intro t ht
    simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at ht ⊢
    obtain ⟨⟨ht1, ht2⟩, ht3⟩ := ht
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [hn, shift_mod hp hi0]
    have h1 : p ^ v * p ^ t ≤ p ^ v * (u % p ^ t + u % p ^ t) := Nat.mul_le_mul_left _ ht3
    rw [pow_add]
    have : p ^ v * (u % p ^ t + u % p ^ t) = p ^ v * (u % p ^ t) + p ^ v * (u % p ^ t) := by ring
    omega
  · intro a _ b _ hab
    simpa using hab

theorem main_lemma :
    ∀ k n p : ℕ, p.Prime → p ≠ 2 → k < n → 2 * k < p →
      (2 * n < p ^ 2 → ∀ i ≤ k, ¬ p ∣ n - i) →
      (p ^ 2 ≤ 2 * n → ∀ i ≤ k, p ∣ n - i →
        (n - i).factorization p ≤
          (Nat.centralBinom ((n - i) / p ^ (n - i).factorization p)).factorization p) →
      (Nat.descFactorial n (k + 1)).factorization p ≤ (Nat.centralBinom n).factorization p := by
  intro k n p hp _ hkn hkp h1 h2
  have hprod : (Nat.descFactorial n (k + 1)).factorization p =
      ∑ i ∈ Finset.range (k + 1), (n - i).factorization p := by
    rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod]
    · simp
    · intro i hi
      have := Finset.mem_range.mp hi
      omega
  rw [hprod]
  by_cases hex : ∃ i, i ≤ k ∧ p ∣ n - i
  · obtain ⟨i0, hi0k, hi0⟩ := hex
    have hsum : ∑ i ∈ Finset.range (k + 1), (n - i).factorization p =
        (n - i0).factorization p := by
      apply Finset.sum_eq_single i0
      · intro j hj hne
        have hjk := Finset.mem_range.mp hj
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hjd
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hd := Nat.dvd_sub hjd hi0
          have he : (n - j) - (n - i0) = i0 - j := by omega
          rw [he] at hd
          have := Nat.le_of_dvd (by omega) hd
          omega
        · have hd := Nat.dvd_sub hi0 hjd
          have he : (n - i0) - (n - j) = j - i0 := by omega
          rw [he] at hd
          have := Nat.le_of_dvd (by omega) hd
          omega
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [hsum]
    have hbig : p ^ 2 ≤ 2 * n := by
      by_contra hcon
      exact h1 (by omega) i0 hi0k hi0
    have hle := h2 hbig i0 hi0k hi0
    set v := (n - i0).factorization p with hv
    set u := (n - i0) / p ^ v with hu
    have hne : n - i0 ≠ 0 := by omega
    have hvpos : 1 ≤ v := (hp.dvd_iff_one_le_factorization hne).mp hi0
    have hdecomp : p ^ v * u = n - i0 := Nat.ordProj_mul_ordCompl_eq_self (n - i0) p
    have hpv : p ≤ p ^ v := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ v := Nat.pow_le_pow_right hp.pos hvpos
    have hi0lt : i0 < p ^ v := by omega
    have hn : n = p ^ v * u + i0 := by omega
    have htr := centralBinom_transfer (u := u) hp hi0lt
    rw [← hn] at htr
    exact hle.trans htr
  · have hzero : ∑ i ∈ Finset.range (k + 1), (n - i).factorization p = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hik := Finset.mem_range.mp hi
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      exact hex ⟨i, by omega, hd⟩
    rw [hzero]
    exact Nat.zero_le _

end E396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R9_H2_R2.H3 := E396.main_lemma
