import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H3_R1
import Mathlib

/-!
A repeated component supplying 5 through an exponent divisible by 5
forces a third repeated prime. The quotient of its fifth cyclotomic
layer by 5 has residue 2 modulo 3. An odd-valuation prime of that
quotient is distinct from the supplying prime and is 11 modulo 30.
The remaining hypotheses retain the new source and split by support size.
-/

open scoped BigOperators

namespace FiveLayer

theorem component_mul {s : ℕ} (hs : 0 < s) :
    (s+1) * (s * (s-1) * (s^2+1) + 1) = s^5+1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
  ring

set_option maxHeartbeats 2000000 in
theorem fifth_layer {s : ℕ} (hs : 0 < s) (h2 : s%2=1) (h3 : s%3=1)
    (h5 : 5 ∣ 1 + s^5) : ∃ D : ℕ,
    (s * (s-1) * (s^2+1) + 1) = 5*D ∧ D % 3 = 2 ∧ ¬ 2 ∣ D ∧ ¬ 5 ∣ D ∧
    (∀ r : ℕ, r.Prime → r ∣ D → ¬ r ∣ s+1 ∧ 5 ∣ r-1) := by
  have h5m : (1 + s^5)%5=0 := Nat.mod_eq_zero_of_dvd h5
  have hsmod5 : s%5=4 := by
    rw [Nat.add_mod, Nat.pow_mod] at h5m
    have table : ∀ k : Fin 5, (1+(k:ℕ)^5%5)%5=0 → (k:ℕ)=4 := by decide
    exact table ⟨s%5, Nat.mod_lt _ (by decide)⟩ (by simpa using h5m)
  have h25 : (s * (s-1) * (s^2+1) + 1) % 25 = 5 := by
    have table : ∀ k : Fin 25, (k:ℕ)%5=4 →
        ((k:ℕ) * (((k:ℕ)+24)%25) * ((k:ℕ)^2+1)+1)%25=5 := by decide
    have hr5 : (s%25)%5=4 := (Nat.mod_mod_of_dvd s (by decide : 5 ∣ 25)).trans hsmod5
    have hdif : ((s%25+24)%25) %25 = (s-1)%25 := by rw [Nat.mod_mod]; omega
    have hdiffmod : ((s%25+24)%25) ≡ s-1 [MOD 25] := hdif
    have hmod := (((Nat.mod_modEq s 25).mul hdiffmod).mul
      (((Nat.mod_modEq s 25).pow 2).add_right 1)).add_right 1
    change (_ % 25) = (s * (s-1) * (s^2+1) + 1) % 25 at hmod
    exact hmod.symm.trans (table ⟨s%25, Nat.mod_lt _ (by decide)⟩ hr5)
  have hU2 : (s * (s-1) * (s^2+1) + 1) % 2 = 1 := by
    have hd2 : 2 ∣ s * (s-1) * (s^2+1) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by omega : 2 ∣ s-1) _) _
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd2] <;> decide
  have hU3 : (s * (s-1) * (s^2+1) + 1) % 3 = 1 := by
    have hd3 : 3 ∣ s * (s-1) * (s^2+1) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by omega : 3 ∣ s-1) _) _
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd3] <;> decide
  have div5 : 5 ∣ (s * (s-1) * (s^2+1) + 1) := by
    apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.mod_mod_of_dvd ((s * (s-1) * (s^2+1) + 1)) (by decide : 5 ∣ 25), h25]
  obtain ⟨D, hD⟩ := div5
  have hD3 : D%3=2 := by omega
  have nd2 : ¬ 2 ∣ D := by
    intro hd
    have hz := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hd 5)
    rw [hD] at hU2
    exact (by decide : (0:ℕ)≠1) (hz.symm.trans hU2)
  have nd5 : ¬ 5 ∣ D := by
    intro hd
    have dd : 25 ∣ 5*D := Nat.mul_dvd_mul_left 5 hd
    have hz := Nat.mod_eq_zero_of_dvd dd
    rw [hD] at h25
    exact (by decide : (0:ℕ)≠5) (hz.symm.trans h25)
  refine ⟨D,hD,hD3,nd2,nd5,?_⟩
  intro r rp rd
  have r2 : r ≠ 2 := fun e => nd2 (e ▸ rd)
  have r5 : r ≠ 5 := fun e => nd5 (e ▸ rd)
  have rU : r ∣ (s * (s-1) * (s^2+1) + 1) := by rw [hD]; exact dvd_mul_of_dvd_right rd _
  have not_small : ¬ r ∣ s+1 := by
    intro h
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at hz
    have hneg : (s : ZMod r) = -1 := eq_neg_of_add_eq_zero_left hz
    have hU := (ZMod.natCast_eq_zero_iff _ _).mpr rU
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ s)] at hU
    push_cast at hU
    norm_num [hneg] at hU
    have hr5 := (ZMod.natCast_eq_zero_iff 5 r).mp (by simpa using hU)
    exact r5 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_five).mp hr5)
  refine ⟨not_small,?_⟩
  letI : Fact r.Prime := ⟨rp⟩
  letI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have total : r ∣ s^5+1 := by
    rw [← component_mul hs]
    exact dvd_mul_of_dvd_right rU _
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr total
  push_cast at h
  have hpow : (-(s : ZMod r))^5 = 1 := by
    have hh : (s : ZMod r)^5 = -1 := eq_neg_of_add_eq_zero_left h
    simpa only [neg_pow, show (-1 : ZMod r)^5 = -1 by ring, hh, neg_mul_neg, one_mul]
  have hne : -(s : ZMod r) ≠ 1 := by
    intro hh
    apply not_small
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination -hh
  have hn0 : -(s : ZMod r) ≠ 0 := by
    intro hh
    simp [hh] at hpow
  have hord : orderOf (-(s : ZMod r)) = 5 := orderOf_eq_prime hpow hne
  exact hord ▸ ZMod.orderOf_dvd_card_sub_one hn0

end FiveLayer

namespace FiveLayer

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2
  (odd_factor_two_mod_three dvd_n_of_dvd_component mem_S_of_mod3_eq_two)

/-- The supplying component creates a new repeated prime in the fifth-power
layer, with exact odd valuation in that component. -/
theorem spawned {n q : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (h3 : ¬ 3 ∣ n) (even : ∀ p ∈ n.primeFactors, p%3=2 → n.factorization p%2=0)
    (qS : q ∈ S) (h5e : 5 ∣ n.factorization q)
    (h5shift : 5 ∣ 1+q^n.factorization q) :
    q ≠ 5 ∧ ∃ r ∈ S, r%30=11 ∧ r≠5 ∧ r≠q ∧ Odd ((1+q^n.factorization q).factorization r) := by
  obtain ⟨qp,q2,qn2⟩ := (hS q).mp qS
  have qn := (dvd_pow_self q (by decide : (2:ℕ) ≠ 0)).trans qn2
  have qpf : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨qp,qn,h.2.ne'⟩
  have he0 : n.factorization q ≠ 0 := by
    have hh := (qp.pow_dvd_iff_le_factorization h.2.ne').mp qn2
    omega
  have q5 : q ≠ 5 := by
    rintro rfl
    exact (by decide : ¬ (5:ℕ)∣1) ((Nat.dvd_add_left (dvd_pow_self 5 he0)).mp h5shift)
  refine ⟨q5,?_⟩
  obtain ⟨m, hm⟩ := h5e
  let s := q^m
  have hsexp : s^5 = q^n.factorization q := by
    rw [hm, Nat.mul_comm 5 m, pow_mul]
  have hs0 : 0 < s := pow_pos qp.pos _
  have hs2 : s%2=1 := Nat.odd_iff.mp ((qp.odd_of_ne_two q2).pow)
  have qn3 : q%3≠0 := fun hq => h3 ((Nat.dvd_of_mod_eq_zero hq).trans qn)
  have hs3 : s%3=1 := by
    apply (ZMod.natCast_eq_natCast_iff' s 1 3).mp
    change (s : ZMod 3) = 1
    by_cases q31 : q%3=1
    · have hq : (q : ZMod 3) = 1 := (ZMod.natCast_eq_natCast_iff' q 1 3).mpr q31
      simp [s, hq]
    · have q32 : q%3=2 := by omega
      have hq : (q : ZMod 3) = 2 := (ZMod.natCast_eq_natCast_iff' q 2 3).mpr q32
      have hem := even q qpf q32
      have mm : m = 2*(m/2) := by omega
      change ((q^m : ℕ) : ZMod 3) = 1
      rw [Nat.cast_pow, mm, pow_mul, hq, show (2:ZMod 3)^2=1 by decide, one_pow]
  obtain ⟨D,hD,hD3,hD2,hD5,shape⟩ := fifth_layer hs0 hs2 hs3 (by simpa only [hsexp] using h5shift)
  obtain ⟨r,rD,r3,rodd⟩ := odd_factor_two_mod_three hD3
  have rp := Nat.prime_of_mem_primeFactors rD
  have rd := Nat.dvd_of_mem_primeFactors rD
  have r2 : r≠2 := fun e => hD2 (e ▸ rd)
  have r5 : r≠5 := fun e => hD5 (e ▸ rd)
  have hshape := shape r rp rd
  have eq : (s+1)*(5*D) = 1+q^n.factorization q := by
    rw [← hD, component_mul hs0, hsexp, Nat.add_comm]
  have rt : r ∣ 1+q^n.factorization q := by
    rw [← eq]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right rd _) _
  have rq : r≠q := by
    intro same
    subst r
    exact qp.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self q he0)).mp rt)
  have r5not : ¬ r ∣ 5 := fun h => r5 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_five).mp h)
  have hnD : D≠0 := by omega
  have rh : Odd ((1+q^n.factorization q).factorization r) := by
    rw [← eq, Nat.factorization_mul (by omega) (mul_ne_zero (by decide : (5:ℕ)≠0) hnD), Finsupp.add_apply,
      Nat.factorization_mul (by decide : (5:ℕ)≠0) hnD, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hshape.1, Nat.factorization_eq_zero_of_not_dvd r5not,
      zero_add, zero_add]
    exact rodd
  have rn := dvd_n_of_dvd_component h qpf rp r2 rt
  have rs := mem_S_of_mod3_eq_two h hS even rp r2 r3 rn
  have rOdd := rp.eq_two_or_odd.resolve_left r2
  have r5div := hshape.2
  have rge := rp.two_le
  exact ⟨r,rs,by omega,r5,rq,rh⟩

end FiveLayer

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H3_R1_H3_R1

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → S.card = 3 →
    ¬ 3 ∣ n → padicValNat 2 n % 8 = 0 → 488 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    (∀ t : ℕ, 2 ≤ t → 2 ^ t ∣ padicValNat 2 n → ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →
      2 ^ (t + 2) ∣ q - 1) →
    (∃ z ∈ S, z % 3 = 2 ∧ 257 ≤ z ∧ z % 96 = 65 ∧ Odd ((2 ^ padicValNat 2 n + 1).factorization z) ∧
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ Odd ((1 + q ^ n.factorization q).factorization z)) →
    (padicValNat 2 n % 16 = 8 → 257 ∈ S) →
    (padicValNat 2 n % 32 = 16 → 65537 ∈ S) →
    (padicValNat 2 n % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) →
    (padicValNat 2 n % 128 = 64 → 274177 ∣ n ∧ 67280421310721 ∈ S) →
    (257 ∈ S →
      (n.factorization 257 % 4 = 2 → 5 ∈ S) ∧
      (n.factorization 257 % 8 = 4 → 17 ∈ S) ∧
      (n.factorization 257 % 16 = 8 → 1601 ∈ S ∧ 15377 ∈ S) ∧
      (n.factorization 257 % 32 = 16 → 25409 ∈ S)) →
    (65537 ∈ S →
      (n.factorization 65537 % 4 = 2 → 5 ∈ S ∧ 8681 ∈ S) ∧
      (n.factorization 65537 % 8 = 4 → 17 ∈ S) ∧
      (n.factorization 65537 % 16 = 8 → 257 ∈ S ∧ 311537 ∈ S)) →
    (641 ∈ S →
      (n.factorization 641 % 8 = 4 → 81569 ∈ S ∧ 1034849 ∈ S) ∧
      (n.factorization 641 % 16 = 8 → 17 ∈ S)) →
    5 ∈ S → n.factorization 7 ≠ 1 →
    (∃ q ∈ S, 5 ∣ n.factorization q ∧ 5 ∣ 1 + q ^ n.factorization q ∧
      ¬ ((q % 25 = 24 ∧ n.factorization q % 2 = 1) ∨
        ((q % 25 = 7 ∨ q % 25 = 18) ∧ n.factorization q % 4 = 2)) ∧ q ≠ 5 ∧
      ∃ r ∈ S, r % 30 = 11 ∧ r ≠ 5 ∧ r ≠ q ∧
        Odd ((1 + q ^ n.factorization q).factorization r)) →
    padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 4 ≤ S.card →
    ¬ 3 ∣ n → padicValNat 2 n % 8 = 0 → 488 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    (∀ t : ℕ, 2 ≤ t → 2 ^ t ∣ padicValNat 2 n → ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →
      2 ^ (t + 2) ∣ q - 1) →
    (∃ z ∈ S, z % 3 = 2 ∧ 257 ≤ z ∧ z % 96 = 65 ∧ Odd ((2 ^ padicValNat 2 n + 1).factorization z) ∧
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ Odd ((1 + q ^ n.factorization q).factorization z)) →
    (padicValNat 2 n % 16 = 8 → 257 ∈ S) →
    (padicValNat 2 n % 32 = 16 → 65537 ∈ S) →
    (padicValNat 2 n % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) →
    (padicValNat 2 n % 128 = 64 → 274177 ∣ n ∧ 67280421310721 ∈ S) →
    (257 ∈ S →
      (n.factorization 257 % 4 = 2 → 5 ∈ S) ∧
      (n.factorization 257 % 8 = 4 → 17 ∈ S) ∧
      (n.factorization 257 % 16 = 8 → 1601 ∈ S ∧ 15377 ∈ S) ∧
      (n.factorization 257 % 32 = 16 → 25409 ∈ S)) →
    (65537 ∈ S →
      (n.factorization 65537 % 4 = 2 → 5 ∈ S ∧ 8681 ∈ S) ∧
      (n.factorization 65537 % 8 = 4 → 17 ∈ S) ∧
      (n.factorization 65537 % 16 = 8 → 257 ∈ S ∧ 311537 ∈ S)) →
    (641 ∈ S →
      (n.factorization 641 % 8 = 4 → 81569 ∈ S ∧ 1034849 ∈ S) ∧
      (n.factorization 641 % 16 = 8 → 17 ∈ S)) →
    5 ∈ S → n.factorization 7 ≠ 1 →
    (∃ q ∈ S, 5 ∣ n.factorization q ∧ 5 ∣ 1 + q ^ n.factorization q ∧
      ¬ ((q % 25 = 24 ∧ n.factorization q % 2 = 1) ∨
        ((q % 25 = 7 ∨ q % 25 = 18) ∧ n.factorization q % 4 = 2)) ∧ q ≠ 5 ∧
      ∃ r ∈ S, r % 30 = 11 ∧ r ≠ 5 ∧ r ≠ q ∧
        Odd ((1 + q ^ n.factorization q).factorization r)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H3_R1.H3 := by
  intro h1 h2
  obtain ⟨A,hA⟩ := h1
  obtain ⟨B,hB⟩ := h2
  refine ⟨max A B, ?_⟩
  intro n hn S hS _ no3 a8 aMin simps even parity sources orders oddSeed
    h16 h32 h64 h128 h257 h65537 h641 h5 h7 witness
  obtain ⟨q,qS,q5e,q5shift,notSmall⟩ := witness
  obtain ⟨q5,r,rS,r30,r5,rq,rodd⟩ := FiveLayer.spawned hn hS no3 even qS q5e q5shift
  have hcard : 3 ≤ S.card := by
    have hsub : ({5,q,r} : Finset ℕ) ⊆ S := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> assumption
    simpa [q5, q5.symm, r5, r5.symm, rq, rq.symm] using Finset.card_le_card hsub
  have stronger : (∃ q ∈ S, 5 ∣ n.factorization q ∧ 5 ∣ 1 + q ^ n.factorization q ∧
      ¬ ((q % 25 = 24 ∧ n.factorization q % 2 = 1) ∨
        ((q % 25 = 7 ∨ q % 25 = 18) ∧ n.factorization q % 4 = 2)) ∧ q ≠ 5 ∧
      ∃ r ∈ S, r % 30 = 11 ∧ r ≠ 5 ∧ r ≠ q ∧
        Odd ((1 + q ^ n.factorization q).factorization r)) := ⟨q,qS,q5e,q5shift,notSmall,q5,r,rS,r30,r5,rq,rodd⟩
  rcases eq_or_lt_of_le hcard with eq | gt
  · exact (hA n hn S hS eq.symm no3 a8 aMin simps even parity sources orders oddSeed
      h16 h32 h64 h128 h257 h65537 h641 h5 h7 stronger).trans (Nat.le_max_left _ _)
  · exact (hB n hn S hS (by omega) no3 a8 aMin simps even parity sources orders oddSeed
      h16 h32 h64 h128 h257 h65537 h641 h5 h7 stronger).trans (Nat.le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H3_R1_H3_R1
