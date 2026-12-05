import OMAReductions.R_Erdos396_erdos_396_R4_H2_R3_H2_R1_H1_R1

/-! A moving power threshold separates the one-integer exceptional-set estimate
from the simultaneous large-prime conditions on a block. -/

namespace OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R1_H1_R1_H2_R1

open Finset
open scoped Classical

/-- Below the power threshold, a failed carry omits the upper half of the
digits in every position. The estimated exceptional density tends to zero
as the threshold exponent tends to zero. This is a one-integer estimate. -/
def H1 : Prop := ∀ D : ℕ, ∃ k ≥ 1, ∃ A : ℕ, ∀ N ≥ A, ∃ E : Finset ℕ,
    D * E.card ≤ N ∧ ∀ m < N, m ∉ E → ∀ p : ℕ, p.Prime → p ^ k ≤ N →
      p ∣ m → ∃ t : ℕ, p ^ t ≤ 2 * ((m / p) % p ^ t)

/-- For each fixed power threshold only boundedly many prime factors per
integer lie above it. The density lower bound is uniform in the exponent,
while the scale at which it is attained may depend on the exponent. -/
def H2 : Prop := ∀ L : ℕ, ∃ C : ℕ, ∀ k ≥ 1, ∀ A : ℕ, ∃ N ≥ A,
    ∃ S : Finset ℕ, N < C * S.card ∧ ∀ n ∈ S, L ≤ n ∧ n < N ∧
      ∀ i < L, ∀ p : ℕ, p.Prime → N < p ^ k → p ∣ n - i →
        ∃ t : ℕ, p ^ t ≤ 2 * (((n - i) / p) % p ^ t)

/-- The uniform density constant in the power-threshold problem already
follows from the parent: at sufficiently large scales the threshold
exceeds its fixed prime cutoff. -/
lemma power_threshold_of_parent (h : OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R1_H1_R1.H2) : H2 := by
  obtain ⟨B, blocks⟩ := OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R1_H1_R1.large_iff_parent.mp h
  intro L
  obtain ⟨C, dense⟩ := blocks L
  refine ⟨C, fun k _ A => ?_⟩
  obtain ⟨N, hN, S, hs, good⟩ := dense (max A (B ^ k))
  refine ⟨N, (le_max_left ..).trans hN, S, hs, fun n hn => ?_⟩
  obtain ⟨hnL, hnN, test⟩ := good n hn
  refine ⟨hnL, hnN, fun i hi p hp hlarge hd => test i hi p hp ?_ hd⟩
  by_contra! hle
  exact hlarge.not_ge ((Nat.pow_le_pow_left hle k).trans ((le_max_right ..).trans hN))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R1_H1_R1.H2 := by
  intro small large L
  obtain ⟨C, blocks⟩ := large L
  obtain ⟨k, hk, A, sieve⟩ := small (2 * C * L)
  refine ⟨2 * C, fun J M => ?_⟩
  obtain ⟨N, hN, S, hsize, hS⟩ := blocks k hk (max A (max M ((2 ^ J) ^ (4 * J))))
  obtain ⟨E, hE, hgood⟩ := sieve N ((le_max_left ..).trans hN)
  obtain ⟨F, hF, cover⟩ := OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R1.shift_cover E L
  have lower := (le_max_right ..).trans hN
  refine ⟨J, le_rfl, N, (le_max_left ..).trans lower, (le_max_right ..).trans lower,
    S \ F, ?_, ?_⟩
  · have h := card_le_card_sdiff_add_card (s := S) (t := F)
    nlinarith only [hsize, hE, Nat.mul_le_mul_left (2 * C) hF, Nat.mul_le_mul_left C h]
  · intro n hn
    obtain ⟨hin, hout⟩ := mem_sdiff.mp hn
    obtain ⟨hnL, hnN, test⟩ := hS n hin
    refine ⟨hnL, hnN, fun i hi p hp _ hd => ?_⟩
    have carry : ∃ t : ℕ, p ^ t ≤ 2 * (((n - i) / p) % p ^ t) := by
      by_cases h : p ^ k ≤ N
      · exact hgood (n-i) (by omega) (fun he => hout (cover n i hi (by omega) he)) p hp h hd
      · exact test i hi p hp (by omega) hd
    split
    · exact (OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R1_H1_R1.single_digit hp hd
        (by assumption)).mp carry
    · exact carry

end OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R1_H1_R1_H2_R1
