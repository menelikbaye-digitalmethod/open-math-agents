import OMAReductions.R_Erdos396_erdos_396_R2_H2_R4_H2_R1

/-! Count progression endpoints using consecutive marks and the carry criterion. -/
namespace OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R1_H2_R1

open Finset
open scoped BigOperators

/-- Pack progression endpoints into the intervals between consecutive marks. -/
def H1 : Prop :=
  ∀ (A S : Finset ℕ) (M T w : ℕ), 0 < M → 0 ∈ A → M * T ∈ A →
    (∀ t ∈ S, 0 < t ∧ t ≤ T ∧
      ∀ a ∈ A, a < M * t → a + w < M * t) →
    S.card ≤ ∑ ab ∈ (A ×ˢ A).filter (fun ab =>
      ab.1 < ab.2 ∧ ∀ c ∈ A, ab.1 < c → ab.2 ≤ c),
      (ab.2 / M - (ab.1 + w) / M)

/-- The carry-free direction of the central binomial coefficient test. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → (∀ d ∈ p.digits q, 2 * d < p) →
    ¬ p ∣ Nat.centralBinom q

/-- Count simultaneous shifts by testing the prime divisors of each cofactor's
central binomial coefficient. Only primes above the fixed cutoff matter. -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) → ∃ T : ℕ, ∃ S : Finset ℕ,
    (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < S.card ∧
    ∀ t ∈ S, 0 < t ∧ t ≤ T ∧ ∀ i ∈ Icc 1 (k + 1),
      ∀ p ∈ (M * t - i).primeFactors, B < p →
        p ∣ Nat.centralBinom ((M * t - i) / p)

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R1.H2 := by
  classical
  intro pack carry count k
  obtain ⟨B, hB, hs⟩ := count k
  refine ⟨B, hB, ?_⟩
  intro M hM hsm
  obtain ⟨T, S, hcard, hS⟩ := hs M hM hsm
  refine ⟨T, hcard.trans_le ?_⟩
  simp only [Nat.add_assoc]
  apply pack _ S M T (k + 1) (by omega) (mem_insert_self ..)
    (mem_insert_of_mem (mem_insert_self ..))
  intro t ht
  obtain ⟨htpos, htT, hshift⟩ := hS t ht
  refine ⟨htpos, htT, ?_⟩
  intro a ha hlt
  have hMt := Nat.mul_le_mul_left M htpos
  have htop := Nat.mul_le_mul_left M htT
  rcases mem_insert.mp ha with rfl | ha
  · simpa using hM.trans_le (by simpa using hMt)
  rcases mem_insert.mp ha with rfl | ha
  · omega
  obtain ⟨_, p, hp, hBp, hlow⟩ := mem_filter.mp ha
  by_contra! hclose
  have hi : M * t - a ∈ Icc 1 (k + 1) := mem_Icc.mpr ⟨by omega, by omega⟩
  have hh := hshift _ hi
  rw [show M * t - (M * t - a) = a by omega] at hh
  exact carry p _ (Nat.mem_primeFactors.mp hp).1 hlow (hh p hp hBp)

end OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R1_H2_R1
