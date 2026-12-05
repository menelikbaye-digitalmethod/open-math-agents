import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R5
import Mathlib.Tactic

/-!
# Proof of Erdos1052.erdos_1052.R4.H1.R5.H1

For every simple Mersenne prime factor `p ∈ S_Mers(n)` (`1 + p = 2 ^ b`), `2 ≤ b`, `b` is prime,
and `p = 2 ^ b - 1` determines `b` injectively. Since `2 ^ (∑_{p ∈ S_Mers} b_p) = ∏_{p ∈ S_Mers} (1 + p)`
divides `2 * n`, we obtain `∑_{x ∈ B} x ≤ n.factorization 2 + 1` on the image `B` of distinct
exponents `≥ 2`, whence `|B| * (|B| + 3) ≤ 2 * ∑_{x ∈ B} x ≤ 2 * (n.factorization 2 + 1)`.
-/

namespace ProofErdos1052R4H1R5H1

open Finset OMA.R_Erdos1052_erdos_1052_R4 OMA.R_Erdos1052_erdos_1052_R4_H1_R5

private lemma two_pow_mul_sub_one_dvd (d : ℕ) : ∀ k : ℕ, 2 ^ d - 1 ∣ 2 ^ (d * k) - 1
  | 0 => by simp
  | k + 1 => by
    obtain ⟨c, hc⟩ := two_pow_mul_sub_one_dvd d k
    refine ⟨2 ^ d * c + 1, ?_⟩
    have h1d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    have h1dk : 1 ≤ 2 ^ (d * k) := Nat.one_le_pow (d * k) 2 (by decide)
    have hpow : 2 ^ (d * (k + 1)) = 2 ^ d * 2 ^ (d * k) := by
      rw [Nat.mul_add, mul_one, pow_add, mul_comm]
    rw [hpow]
    have h1mul : 1 ≤ 2 ^ d * 2 ^ (d * k) := Nat.mul_le_mul h1d h1dk
    zify [h1d, h1dk, h1mul] at hc ⊢
    linear_combination (2 : ℤ) ^ d * hc

private lemma mersenne_exp_prime {p b : ℕ} (hp : p.Prime) (hb2 : 2 ≤ b) (h1p : 1 + p = 2 ^ b) :
    b.Prime := by
  by_contra hnotP
  let d := b.minFac
  have hdP : d.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : d ∣ b := Nat.minFac_dvd b
  have hd2 : 2 ≤ d := hdP.two_le
  have hb_pos : 0 < b := by omega
  have hdlb : d < b := lt_of_le_of_ne (Nat.le_of_dvd hb_pos hd_dvd) (fun h => hnotP (h ▸ hdP))
  obtain ⟨k, hbk⟩ := hd_dvd
  have hdvd : 2 ^ d - 1 ∣ p := by
    have hp_eq : p = 2 ^ (d * k) - 1 := by rw [← hbk]; omega
    rw [hp_eq]
    exact two_pow_mul_sub_one_dvd d k
  have hgt1 : 1 < 2 ^ d - 1 := by
    have h4 : 2 ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd2
    omega
  have hltp : 2 ^ d - 1 < p := by
    have hlt : 2 ^ d < 2 ^ b := Nat.pow_lt_pow_right (by decide) hdlb
    omega
  rcases hp.eq_one_or_self_of_dvd (2 ^ d - 1) hdvd with h1 | hself <;> omega

private lemma unitary_perfect_even {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    1 ≤ n.factorization 2 := by
  have hnpos : 0 < n := hn.2
  have hbal := balance_eq hn
  by_contra! ha0
  have hn_not2 : ¬ 2 ∣ n := fun h2 => by
    have := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hnpos.ne').mp h2
    omega
  rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn2
  · simp at hbal
  · obtain ⟨p, hpP, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpP, hpn, hnpos.ne'⟩
    have hp_ne2 : p ≠ 2 := fun h => hn_not2 (h ▸ hpn)
    have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hpP.odd_of_ne_two hp_ne2)
    have hpow_odd : p ^ n.factorization p % 2 = 1 :=
      Nat.odd_iff.mp (Odd.pow (Nat.odd_iff.mpr hp_odd))
    have h2_dvd_fac : 2 ∣ 1 + p ^ n.factorization p := by omega
    have hall_other : ∃ q ∈ n.primeFactors.erase p, q ≠ 2 := by
      by_contra! hno
      have hsub : n.primeFactors ⊆ {p} := by
        intro q hq
        by_cases hqp : q = p
        · exact Finset.mem_singleton.mpr hqp
        · exfalso
          have hq2 := hno q (Finset.mem_erase.mpr ⟨hqp, hq⟩)
          exact hn_not2 (hq2 ▸ Nat.dvd_of_mem_primeFactors hq)
      have heq_pf : n.primeFactors = {p} :=
        Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hp_mem)
      have hpp := prod_ppow_eq hnpos.ne'
      rw [heq_pf, Finset.prod_singleton] at hbal hpp
      have hpos_pow : 1 ≤ p ^ n.factorization p := Nat.one_le_pow _ _ hpP.pos
      omega
    obtain ⟨q, hq_er, hq_ne2⟩ := hall_other
    have hq_mem : q ∈ n.primeFactors := Finset.mem_of_mem_erase hq_er
    have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_odd : q % 2 = 1 := Nat.odd_iff.mp (hqP.odd_of_ne_two hq_ne2)
    have hqpow_odd : q ^ n.factorization q % 2 = 1 :=
      Nat.odd_iff.mp (Odd.pow (Nat.odd_iff.mpr hq_odd))
    have h2_dvd_q : 2 ∣ 1 + q ^ n.factorization q := by omega
    have h4_dvd : 4 ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
      rw [← Finset.mul_prod_erase _ _ hp_mem,
        ← Finset.mul_prod_erase (n.primeFactors.erase p) _ hq_er, ← mul_assoc]
      have h4 : 4 ∣ (1 + p ^ n.factorization p) * (1 + q ^ n.factorization q) := by
        simpa using mul_dvd_mul h2_dvd_fac h2_dvd_q
      exact dvd_mul_of_dvd_left h4 _
    rw [hbal] at h4_dvd
    omega

private lemma quad_sum_ge_of_ge_two (B : Finset ℕ) :
    (∀ x ∈ B, 2 ≤ x) → B.card * (B.card + 3) ≤ 2 * ∑ x ∈ B, x := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    intro h2
    rcases B.eq_empty_or_nonempty with rfl | hne
    · simp
    · let x := B.max' hne
      have hxB : x ∈ B := B.max'_mem hne
      have hx2 : 2 ≤ x := h2 x hxB
      let B' := B.erase x
      have hB'sub : B' ⊂ B := Finset.erase_ssubset hxB
      have hih := ih B' hB'sub (fun y hy => h2 y (Finset.mem_of_mem_erase hy))
      have hsub_icc : B' ⊆ Finset.Icc 2 (x - 1) := by
        intro y hy
        have hyB : y ∈ B := Finset.mem_of_mem_erase hy
        have hy_ne : y ≠ x := Finset.ne_of_mem_erase hy
        have hy_le : y ≤ x := B.le_max' y hyB
        exact Finset.mem_Icc.mpr ⟨h2 y hyB, by omega⟩
      have hB'card_le : B'.card ≤ x - 2 := by
        have hc := Finset.card_le_card hsub_icc
        rw [Nat.card_Icc] at hc
        omega
      have hx_lb : B'.card + 2 ≤ x := by omega
      have hcard : B'.card + 1 = B.card := Finset.card_erase_add_one hxB
      have hsum : x + ∑ y ∈ B', y = ∑ y ∈ B, y := Finset.add_sum_erase B id hxB
      rw [← hcard, ← hsum]
      nlinarith

theorem prove_h1 : OMA.R_Erdos1052_erdos_1052_R4_H1_R5.H1 := by
  intro n hn
  have ha1 : 1 ≤ n.factorization 2 := unitary_perfect_even hn
  let S_Mers := n.primeFactors.filter
    (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ 1 + p = 2 ^ (1 + p).factorization 2)
  have hmers : ∀ p ∈ S_Mers, 2 ≤ (1 + p).factorization 2 ∧ ((1 + p).factorization 2).Prime ∧
      p = 2 ^ (1 + p).factorization 2 - 1 := by
    intro p hp
    obtain ⟨hp_pf, hp2, _, h1p⟩ := Finset.mem_filter.mp hp
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    have hp_ge2 := hpP.two_le
    have hp3 : 3 ≤ p := by omega
    let b := (1 + p).factorization 2
    have hb2 : 2 ≤ b := by
      by_contra! hlt
      have hb_le1 : b ≤ 1 := by omega
      have h2b : 2 ^ b ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hb_le1
      change 1 + p = 2 ^ b at h1p
      omega
    exact ⟨hb2, mersenne_exp_prime hpP hb2 h1p, by omega⟩
  have hinj : Set.InjOn (fun p => (1 + p).factorization 2) (S_Mers : Set ℕ) := by
    intro p1 hp1 p2 hp2 heq
    have h1 := (hmers p1 hp1).2.2
    have h2 := (hmers p2 hp2).2.2
    dsimp only at heq
    rw [h1, h2, heq]
  have hquad : S_Mers.card * (S_Mers.card + 3) ≤ 2 * (n.factorization 2 + 1) := by
    let bOf : ℕ → ℕ := fun p => (1 + p).factorization 2
    have hpow_dvd : 2 ^ (∑ p ∈ S_Mers, bOf p) ∣ 2 * n := by
      rw [← Finset.prod_pow_eq_pow_sum]
      have heq : ∏ p ∈ S_Mers, 2 ^ bOf p = ∏ p ∈ S_Mers, (1 + p ^ n.factorization p) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        obtain ⟨_, _, hp1, h1p⟩ := Finset.mem_filter.mp hp
        rw [hp1, pow_one]
        exact h1p.symm
      rw [heq, ← balance_eq hn]
      exact Finset.prod_dvd_prod_of_subset S_Mers n.primeFactors _ (Finset.filter_subset _ _)
    have hn_nz : n ≠ 0 := hn.2.ne'
    have h2n_nz : 2 * n ≠ 0 := by omega
    have hsum_le : (∑ p ∈ S_Mers, bOf p) ≤ n.factorization 2 + 1 := by
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two h2n_nz).mp hpow_dvd
      rw [Nat.factorization_mul (by decide) hn_nz, Finsupp.coe_add, Pi.add_apply,
        Nat.Prime.factorization_self Nat.prime_two] at hle
      omega
    let B := S_Mers.image bOf
    have hB_card : B.card = S_Mers.card := Finset.card_image_of_injOn hinj
    have hB_sum : ∑ x ∈ B, x = ∑ p ∈ S_Mers, bOf p := Finset.sum_image hinj
    have hB_ge2 : ∀ x ∈ B, 2 ≤ x := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      exact (hmers p hp).1
    have hq := quad_sum_ge_of_ge_two B hB_ge2
    rw [hB_card, hB_sum] at hq
    omega
  exact ⟨ha1, hmers, hinj, hquad⟩

end ProofErdos1052R4H1R5H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R5.H1 :=
  ProofErdos1052R4H1R5H1.prove_h1
