import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2_H2_R2
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

-- Credit: @gdinsdale

/-!
# A power-scale cutoff for cofactor carries

H1 asks for a uniform estimate in any translated block up to a power of its
length. The error denominator and the number of shifted factors determine the
exponent, independently of the stride, translation and block length. H2 only
tests primes above that moving cutoff. The proof combines the two sets and
retains every carry outside their union.

The translated-block estimate follows from the low-digit count of
@RGerhardt-Pressmind (PR #91016), the residue sieve of @drdedge (PR #91725) and
the explicit geometric prime-band bound of @Cameron-Lyons and @Carson1903
(PRs #84081 and #70274).
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2_H2_R2_H2_R2
open Finset

/-- Density bound for simultaneous failed cofactor carries in any translated block
up to a fixed power of the block length. The exponent depends only on the requested
error denominator and the number of shifted factors. -/
def H1 : Prop :=
  ∀ k D : ℕ, 0 < D → ∃ u : ℕ, 2 ≤ u ∧
    ∀ B M z T Y : ℕ, 3 ≤ B → k + 1 ≤ B → k + 1 < M → 1 ≤ T → Y ^ (u + 2) ≤ T →
    ∃ E : Finset ℕ, E ⊆ range T ∧ E.card ≤ T / D ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → p ≤ Y →
        ∀ i ≤ k, (M * (t + (z + 1)) - 1) % p = i →
          ∃ j ≥ 1, p ^ j ≤ 2 * (((M * (t + (z + 1)) - 1 - i) / p) % p ^ j)

/-- Only test primes strictly above the (u+2)-th root of T. The denominator D
is fixed before the power depth u, leaving room for the uniform sieve loss. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 3 ≤ B ∧ k + 1 ≤ B ∧
    ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∃ D : ℕ, 0 < D ∧ ∀ u : ℕ, 2 ≤ u →
      ∃ T : ℕ, 1 ≤ T ∧ ∃ G : Finset ℕ, G ⊆ range T ∧
        T / D + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
        ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → T < p ^ (u + 2) →
          ∀ i ≤ k, (M * (t + 1) - 1) % p = i →
            ∃ j ≥ 1, p ^ j ≤ 2 * (((M * (t + 1) - 1 - i) / p) % p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2_H2_R2.H2 := by
  classical
  intro h1 h2 k
  obtain ⟨B, hB, hkB, htail⟩ := h2 k
  refine ⟨B, by omega, by omega, ?_⟩
  intro M hM hs
  obtain ⟨D, hD, hpow⟩ := htail M hM hs
  obtain ⟨u, hu, hprefix⟩ := h1 k D hD
  obtain ⟨T, hT, G, hGT, hGcard, hG⟩ := hpow u hu
  let Y := Nat.nthRoot (u + 2) T
  have hdeg : u + 2 ≠ 0 := by omega
  have hYT : Y ^ (u + 2) ≤ T := Nat.pow_nthRoot_le_iff.mpr (Or.inl hdeg)
  obtain ⟨E, _, hEcard, hE⟩ := hprefix B M 0 T Y hB hkB hM hT hYT
  refine ⟨T, range T \ (G \ E), sdiff_subset, ?_, ?_⟩
  · have hh : G.card ≤ (G \ E).card + E.card := card_le_card_sdiff_add_card
    have hsub : G \ E ⊆ range T := sdiff_subset.trans hGT
    have hle := card_le_card hsub
    rw [card_range] at hle
    rw [card_sdiff_of_subset hsub, card_range]
    omega
  · intro t ht htE p hp hBp i hi hmod
    have htV : t ∈ G \ E := by
      by_contra hn
      exact htE (mem_sdiff.mpr ⟨mem_range.mpr ht, hn⟩)
    obtain ⟨htG, htNo⟩ := mem_sdiff.mp htV
    by_cases hpY : p ≤ Y
    · exact hE t ht htNo p hp hBp hpY i hi hmod
    · exact hG t htG p hp hBp ((Nat.nthRoot_lt_iff hdeg).mp (Nat.lt_of_not_ge hpY)) i hi hmod

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2_H2_R2_H2_R2
