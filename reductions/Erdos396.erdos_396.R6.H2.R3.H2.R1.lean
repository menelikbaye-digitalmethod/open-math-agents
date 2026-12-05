import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3

/-! A logarithmically weighted union bound for carry-free prime divisors. -/
namespace OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R1

open Finset Nat
open scoped Classical

/-- The sum of binary logarithms of distinct prime factors fits within
the binary logarithm of an upper bound for the integer. -/
def H1 : Prop := ∀ n B : ℕ, 0 < n → n ≤ B →
  ∑ p ∈ (range (B+1)).filter (fun p => p.Prime ∧ p ∣ n), Nat.log 2 p ≤ Nat.log 2 B

/-- Among smooth multiples of each eligible prime, carry-free multiples
have relative frequency bounded in terms of the logarithmic size of the prime. -/
def H2 : Prop := ∀ k : ℕ,
  let M := (k+1).factorial * primorial (k+2)
  ∃ u C L : ℕ, 0 < u ∧ ∀ T ≥ L, ∀ i ≤ k,
    let S := (range T).filter fun t =>
      ∀ j ≤ k, ∀ p : ℕ, p.Prime → p ∣ M*(t+1)-1-j → p^u ≤ T
    ∀ p : ℕ, p.Prime → C < p → p^u ≤ T →
      Nat.log 2 (M*T) * (2*(k+1)) * (S.filter fun t =>
        p ∣ M*(t+1)-1-i ∧ ∀ r : ℕ, 2*((M*(t+1)-1) % p^r) < p^r).card ≤
      Nat.log 2 p * (S.filter fun t => p ∣ M*(t+1)-1-i).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R6_H2_R3.H2 := by
  classical
  intro budget sieve k
  let M := (k+1).factorial * primorial (k+2)
  obtain ⟨u,C,L,hu,hs⟩ := sieve k
  refine ⟨u,C,max L 2,hu,?_⟩
  intro T hT
  let S := (range T).filter fun t =>
    ∀ j ≤ k, ∀ p : ℕ, p.Prime → p ∣ M*(t+1)-1-j → p^u ≤ T
  intro _ i hi
  let n := fun t : ℕ => M*(t+1)-1-i
  let P := (range (M*T+1)).filter fun p => p.Prime ∧ C < p ∧ p^u ≤ T
  let A := fun p : ℕ => S.filter fun t => p ∣ n t ∧
    ∀ r : ℕ, 2*((M*(t+1)-1) % p^r) < p^r
  let D := Nat.log 2 (M*T)
  have hprim : 2 ≤ primorial (k+2) := by
    apply Nat.le_of_dvd (primorial_pos _)
    exact Nat.prime_two.dvd_primorial_iff.2 (by omega)
  have hfac := Nat.self_le_factorial (k+1)
  have hM : k+2 ≤ M := by dsimp [M]; nlinarith
  have hMT : 2 ≤ M*T := by have := le_trans (le_max_right L 2) hT; nlinarith
  have hD : 0 < D := Nat.log_pos (by decide) hMT
  have bounds (t) (ht : t ∈ S) : 0 < n t ∧ n t ≤ M*T := by
    have ht' := mem_range.mp (mem_filter.mp ht).1
    have hle := Nat.mul_le_mul_left M (show t+1 ≤ T by omega)
    dsimp [n]
    have : M ≤ M*(t+1) := by nlinarith
    omega
  refine Nat.le_of_mul_le_mul_left ?_ hD
  rw [← Nat.mul_assoc]
  calc
    _ ≤ (D*(2*(k+1))) * (P.biUnion A).card := by
      apply Nat.mul_le_mul_left
      apply card_le_card
      intro t ht
      obtain ⟨ht,p,hp,hC,hpow,hd,hr⟩ := mem_filter.mp ht
      have hb := bounds t ht
      have hple := Nat.le_of_dvd hb.1 (show p ∣ n t from hd)
      exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),hp,hC,hpow⟩,
        mem_filter.mpr ⟨ht,hd,hr⟩⟩
    _ ≤ (D*(2*(k+1))) * ∑ p ∈ P, (A p).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ p ∈ P, D*(2*(k+1))*(A p).card := Finset.mul_sum ..
    _ ≤ ∑ p ∈ P, Nat.log 2 p * (S.filter fun t => p ∣ n t).card := by
      apply sum_le_sum
      intro p hp
      obtain ⟨_,hprime,hC,hpow⟩ := mem_filter.mp hp
      exact hs T ((le_max_left ..).trans hT) i hi p hprime hC hpow
    _ = ∑ t ∈ S, ∑ p ∈ P, if p ∣ n t then Nat.log 2 p else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p hp
      rw [← sum_filter]
      simp [Nat.mul_comm]
    _ ≤ ∑ _t ∈ S, D := by
      apply sum_le_sum
      intro t ht
      rw [← sum_filter]
      apply le_trans _ (budget (n t) (M*T) (bounds t ht).1 (bounds t ht).2)
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hm,hd⟩ := mem_filter.mp hp
        obtain ⟨hb,hp',_⟩ := mem_filter.mp hm
        exact mem_filter.mpr ⟨hb,hp',hd⟩
      · intros
        exact Nat.zero_le _
    _ = D*S.card := by simp [Nat.mul_comm]

end OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R1
