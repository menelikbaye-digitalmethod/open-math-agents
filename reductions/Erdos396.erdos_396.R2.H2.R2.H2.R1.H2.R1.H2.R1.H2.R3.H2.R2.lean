import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R3
import Mathlib

/-! The low-prime carry failures have density zero up to a growing logarithmic
cutoff. Split them from the remaining positive-density problem for high primes. -/

-- Credit: @ZenithRains

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R3_H2_R2

open Finset

private theorem scaled_tail_le {B M T : ℕ} (hB : 2 ≤ B)
    (hT : 4 * B ^ 2 * (M + 1) ≤ T) :
    B * (T / B + Nat.sqrt (M * T) + 1) ≤ 2 * T := by
  let y := Nat.sqrt (M * T)
  have hy : y * y ≤ M * T := Nat.sqrt_le _
  have hscaled : (2 * B * y) * (2 * B * y) ≤ T * T := calc
    _ = 4 * B ^ 2 * (y * y) := by ring
    _ ≤ 4 * B ^ 2 * (M * T) := Nat.mul_le_mul_left _ hy
    _ = (4 * B ^ 2 * M) * T := by ring
    _ ≤ T * T := Nat.mul_le_mul_right _ (by
      calc
        4 * B ^ 2 * M ≤ 4 * B ^ 2 * (M + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
        _ ≤ T := hT)
  have hy' : 2 * B * y ≤ T := Nat.mul_self_le_mul_self_iff.mp hscaled
  have hB' : 2 * B ≤ T := calc
    2 * B ≤ (2 * B) * (2 * B) := by
      simpa using Nat.mul_le_mul_left (2 * B) (show 1 ≤ 2 * B by omega)
    _ = 4 * B ^ 2 := by ring
    _ ≤ 4 * B ^ 2 * (M + 1) := by
      simpa using Nat.mul_le_mul_left (4 * B ^ 2) (show 1 ≤ M + 1 by omega)
    _ ≤ T := hT
  rw [Nat.mul_assoc] at hy'
  have hsum : B * y + B ≤ T := by omega
  have hdiv : B * (T / B) ≤ T := by
    simpa [Nat.mul_comm] using Nat.div_mul_le_self T B
  change B * (T / B + y + 1) ≤ 2 * T
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
  omega

/-- A positive-density supply of positions passing the mask above the cutoff. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∀ T₀ : ℕ, ∃ T ≥ T₀, ∃ G : Finset ℕ, G ⊆ range T ∧
      (2 * (k + 1) + 1) * T < B * G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p →
        M * T < p ^ (Nat.log 2 (Nat.log 2 (M * T)) + 2) →
        ∀ i ≤ k, (M * (t + 1) - 1) % p = i →
          p ≤ 2 * i ∨ ∃ j : ℕ, 1 ≤ j ∧
            p ^ j ≤ 2 * ((M * (t + 1) - 1 - i) / p % p ^ j)

/-- Exceptions to the carry mask at and below the cutoff have density zero. -/
def H2 : Prop :=
  ∀ k B M : ℕ, 2 ≤ B → k < B → k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∀ C : ℕ, 0 < C → ∃ T₀ : ℕ, ∀ T ≥ T₀, ∃ E : Finset ℕ,
      E ⊆ range T ∧ C * E.card ≤ T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p →
        p ^ (Nat.log 2 (Nat.log 2 (M * T)) + 2) ≤ M * T →
        ∀ i ≤ k, (M * (t + 1) - 1) % p = i →
          p ≤ 2 * i ∨ ∃ j : ℕ, 1 ≤ j ∧
            p ^ j ≤ 2 * ((M * (t + 1) - 1 - i) / p % p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R3.H2 := by
  intro high low k
  obtain ⟨B, hB, hkB, hhigh⟩ := high k
  refine ⟨B, hB, hkB, ?_⟩
  intro M hkM hsmooth
  obtain ⟨T₀, hlow⟩ := low k B M hB hkB hkM hsmooth B (by omega)
  obtain ⟨T, hT, G, hG, hGmany, hGgood⟩ :=
    hhigh M hkM hsmooth (max T₀ (4 * B ^ 2 * (M + 1)))
  obtain ⟨E, _, hEcard, hEgood⟩ := hlow T ((le_max_left _ _).trans hT)
  let R := range T
  let A := G \ E
  have hA : A ⊆ R := Finset.sdiff_subset.trans hG
  have hpart : (R \ A).card + A.card = T := by
    simpa [R] using Finset.card_sdiff_add_card_eq_card hA
  have hGcover : B * G.card ≤ B * A.card + B * E.card := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left B Finset.card_le_card_sdiff_add_card
  have hbudget : B * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1)) ≤
      2 * (k + 1) * T := calc
    _ = (k + 1) * (B * (T / B + Nat.sqrt (M * T) + 1)) := by ring
    _ ≤ (k + 1) * (2 * T) :=
      Nat.mul_le_mul_left _ (scaled_tail_le hB ((le_max_right _ _).trans hT))
    _ = 2 * (k + 1) * T := by ring
  have ha_gt : 2 * (k + 1) * T < B * A.card := by
    rw [Nat.add_mul, Nat.one_mul] at hGmany
    omega
  have hspare : (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < A.card :=
    lt_of_mul_lt_mul_left (hbudget.trans_lt ha_gt) (Nat.zero_le _)
  refine ⟨T, R \ A, Finset.sdiff_subset, by omega, ?_⟩
  intro t ht he p hp hpB i hik hmod
  have htA : t ∈ A := by
    by_contra h
    exact he (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr ht, h⟩)
  obtain ⟨htG, htE⟩ := Finset.mem_sdiff.mp htA
  rcases le_or_gt (p ^ (Nat.log 2 (Nat.log 2 (M * T)) + 2)) (M * T) with hc | hc
  · exact hEgood t ht htE p hp hpB hc i hik hmod
  · exact hGgood t htG p hp hpB hc i hik hmod

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R3_H2_R2
