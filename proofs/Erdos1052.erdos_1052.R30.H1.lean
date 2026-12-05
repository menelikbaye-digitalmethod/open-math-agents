import OMAReductions.R_Erdos1052_erdos_1052_R30
import Mathlib

-- READY step Erdos1052.erdos_1052.R30.H1 | PR 126063 | by LB3 (claude-code, claude-opus-5-5)


theorem LB3v.bounds (n : ℕ) (hn : 0 < n) (h2 : 1 ≤ n.factorization 2)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    3 * 4 ^ (n.primeFactors.card - 1) ≤ 2 * n ∧
    (2 ≤ n.factorization 2 → 5 * 4 ^ (n.primeFactors.card - 1) ≤ 2 * n) := by
  have hn0 : n ≠ 0 := by omega
  have h2dvd : 2 ∣ n := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hn0).2 h2
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_two, h2dvd, hn0⟩
  have hsplit : (1 + 2 ^ n.factorization 2) *
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← hprod, ← Finset.prod_erase_mul _ _ h2mem]
    ring
  have hcard : (n.primeFactors.erase 2).card = n.primeFactors.card - 1 :=
    Finset.card_erase_of_mem h2mem
  have hlow : 4 ^ (n.primeFactors.erase 2).card ≤
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    refine Finset.pow_card_le_prod _ _ _ ?_
    intro p hp
    show 4 ≤ 1 + p ^ n.factorization p
    have hp2 : p ≠ 2 := Finset.ne_of_mem_erase hp
    have hpP : p ∈ n.primeFactors := Finset.mem_of_mem_erase hp
    obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.1 hpP
    have hp3 : 3 ≤ p := by
      have := hpp.two_le
      omega
    have he : 1 ≤ n.factorization p := (Nat.Prime.dvd_iff_one_le_factorization hpp hn0).1 hpd
    have hpow : p ^ 1 ≤ p ^ n.factorization p := Nat.pow_le_pow_right (by omega) he
    rw [pow_one] at hpow
    omega
  rw [hcard] at hlow
  have h21 : 2 ^ 1 ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by norm_num) h2
  rw [pow_one] at h21
  constructor
  · rw [← hsplit]
    exact Nat.mul_le_mul (by omega) hlow
  · intro h
    have h42 : 4 ≤ 2 ^ n.factorization 2 := by
      calc (4 : ℕ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by norm_num) h
    rw [← hsplit]
    exact Nat.mul_le_mul (by omega) hlow



namespace LB3u
open OMA.R_Erdos1052_erdos_1052_R30

lemma pow_prod (f : ℕ → ℕ) : ∀ P : Finset ℕ,
    (∏ S ∈ P.powerset, ∏ p ∈ S, f p) ^ 2 = (∏ p ∈ P, f p) ^ (2 ^ P.card) := by
  intro P
  induction P using Finset.induction_on with
  | empty => simp
  | insert a P ha ih =>
    rw [Finset.prod_powerset_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have e : ∏ S ∈ P.powerset, ∏ p ∈ insert a S, f p = f a ^ (2 ^ P.card) * ∏ S ∈ P.powerset, ∏ p ∈ S, f p := by
      rw [← Finset.card_powerset P, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun S hS => ?_
      rw [Finset.prod_insert (fun h => ha (Finset.mem_powerset.mp hS h))]
    rw [e, show (2:ℕ) ^ (P.card + 1) = 2 ^ P.card * 2 by ring, pow_mul,
      mul_pow (f a) (∏ x ∈ P, f x), ← ih]
    ring

lemma two_le_of_mem {n p : ℕ} (hp : p ∈ n.primeFactors) : 1 ≤ n.factorization p :=
  (Nat.prime_of_mem_primeFactors hp).dvd_iff_one_le_factorization
    (Nat.ne_of_gt (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp).2.2)) |>.mp
    (Nat.dvd_of_mem_primeFactors hp)

theorem solH1 : OMA.R_Erdos1052_erdos_1052_R30.H1 := by
  intro n hn h2 _ hprod
  set P := n.primeFactors with hP
  have h2P : 2 ∈ P := by
    rw [hP, Nat.mem_primeFactors]
    refine ⟨Nat.prime_two, ?_, hn.ne'⟩
    exact (Nat.prime_two.dvd_iff_one_le_factorization hn.ne').mpr h2
  have hcard : 1 ≤ P.card := Finset.card_pos.mpr ⟨2, h2P⟩
  -- product of unitary divisors
  have hU : ∏ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ S ∈ P.powerset, ∏ p ∈ S, p ^ n.factorization p := by
    exact Finset.prod_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
      (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (OMA.R_Erdos1052_erdos_1052_R30.mem_udiv.mp hd).1 hn.ne'))
      (fun S hS => OMA.R_Erdos1052_erdos_1052_R30.ppart_mem_udiv hn.ne' (Finset.mem_powerset.mp hS))
      (fun d hd => (OMA.R_Erdos1052_erdos_1052_R30.eq_ppart_of_mem_udiv hd).symm)
      (fun S hS => OMA.R_Erdos1052_erdos_1052_R30.primeFactors_ppart (Finset.mem_powerset.mp hS))
      (fun d hd => OMA.R_Erdos1052_erdos_1052_R30.eq_ppart_of_mem_udiv hd)
  have hsq := pow_prod (fun p => p ^ n.factorization p) P
  rw [OMA.R_Erdos1052_erdos_1052_R30.prod_primeFactors_pow_self hn.ne'] at hsq
  have hA : ∏ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      n ^ (2 ^ (P.card - 1)) := by
    rw [hU]
    have e : n ^ (2 ^ P.card) = (n ^ (2 ^ (P.card - 1))) ^ 2 := by
      rw [← pow_mul]; congr 1
      rw [← pow_succ]; congr 1; omega
    rw [e] at hsq
    exact Nat.pow_left_injective (by norm_num) hsq
  refine ⟨hA, ?_, ?_, ?_⟩
  · have hmem := OMA.R_Erdos1052_erdos_1052_R30.self_mem_udiv hn.ne'
    have hx := Finset.prod_erase_mul _ (fun d => d) hmem
    rw [← OMA.R_Erdos1052_erdos_1052_R30.proper_eq_erase, hA] at hx
    have hpos : 1 ≤ 2 ^ (P.card - 1) := Nat.one_le_two_pow
    have e : n ^ (2 ^ (P.card - 1)) = n ^ (2 ^ (P.card - 1) - 1) * n := by
      rw [← pow_succ]; congr 1; omega
    rw [e] at hx
    exact Nat.eq_of_mul_eq_mul_right hn hx
  · exact (LB3v.bounds n hn h2 hprod).1
  · exact (LB3v.bounds n hn h2 hprod).2

end LB3u

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R30.H1 := LB3u.solH1
