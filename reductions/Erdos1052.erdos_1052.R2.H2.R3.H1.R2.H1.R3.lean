import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2
import Mathlib

/-!
# Replace the finite sieve by roughness of the successor odd part

H1 says that an odd integer m greater than one avoids every odd prime
at most D exactly when its least prime factor exceeds D.
H2 bounds the occupied shifts for which the odd part of 1+p has this
roughness property, for a cutoff D depending only on the fixed core.

Choose the finite sieve to contain all odd primes at most D. Any occupied
shift contains an odd Mersenne prime, so its odd part is greater than one.
Avoiding the sieve implies the roughness condition by H1. Thus the count
in H2 bounds the parent count. The remaining hypothesis has a numerical
cutoff instead of a freely chosen finite set of sieve primes.
-/

-- Credit: @weed1231
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3

open scoped Classical

def H1 : Prop :=
  ∀ m D : ℕ, 1 < m → (¬ 2 ∣ m) →
    ((∀ r : ℕ, r.Prime → r ≠ 2 → r ≤ D → ¬ r ∣ m) ↔ D < m.minFac)

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ D B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p =>
        (S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p)).Nonempty ∧
        D < (ordCompl[2] (1 + p)).minFac)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2.H1 := by
  classical
  intro roughness bound c hc powerful
  obtain ⟨D, B, hB⟩ := bound c hc powerful
  let T := (Finset.range (D + 1)).filter (fun r => r.Prime ∧ r ≠ 2)
  refine ⟨T, B, ?_, ?_⟩
  · intro r hr
    exact (Finset.mem_filter.mp hr).2
  intro a S b u ha hsize hinter support balance
  have sub : S.filter (fun p =>
      (S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p)).Nonempty ∧
      ∀ r ∈ T, ¬ r ∣ 1 + p) ⊆
      S.filter (fun p =>
        (S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p)).Nonempty ∧
        D < (ordCompl[2] (1 + p)).minFac) := by
    intro p hp
    obtain ⟨hpS, occupied, avoid⟩ := Finset.mem_filter.mp hp
    have hoccupied := occupied
    obtain ⟨q, hq⟩ := occupied
    obtain ⟨hqS, hq3, hqmer, hqdiv⟩ := Finset.mem_filter.mp hq
    let m := ordCompl[2] (1 + p)
    have hqprime := (support q hqS).1
    have hqodd : ¬ 2 ∣ q := by
      intro hd
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hqprime).mp hd
      omega
    have hqm : q ∣ m := Nat.dvd_ordCompl_of_dvd_not_dvd hqdiv hqodd
    have hmpos : 0 < m := Nat.ordCompl_pos 2 (by omega)
    have hm : 1 < m := by
      have := Nat.le_of_dvd hmpos hqm
      omega
    have hmodd : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
    have hrough : D < m.minFac := (roughness m D hm hmodd).mp (by
      intro r hr hr2 hrD hd
      have hrT : r ∈ T := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hr, hr2⟩
      exact avoid r hrT (hd.trans (Nat.ordCompl_dvd _ _)))
    exact Finset.mem_filter.mpr ⟨hpS, hoccupied, hrough⟩
  exact (Finset.card_le_card sub).trans (hB a S ha hsize hinter support balance)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3
