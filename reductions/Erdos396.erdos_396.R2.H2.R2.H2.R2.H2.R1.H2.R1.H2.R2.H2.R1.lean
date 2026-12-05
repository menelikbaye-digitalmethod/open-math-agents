import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2

-- Reduction Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R1.H2.R2.H2.R1 of step Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R1.H2.R2.H2
-- Credit: @scott-cmd11

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R1

open Finset

private lemma big_prime_j_one {M T t i p : ℕ} (ht : t < T) (hp : p.Prime)
    (hbig : Nat.sqrt (M * T) < p) (hq : p ≤ 2 * ((M * (t + 1) - 1 - i) / p)) :
    ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((M * (t + 1) - 1 - i) / p) % p ^ j) := by
  have hsq : M * T < p * p := by simpa [sq] using Nat.sqrt_lt'.mp hbig
  have hMT : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M (by omega)
  have hs_lt : M * (t + 1) - 1 - i < p * p := by omega
  have hq_lt : (M * (t + 1) - 1 - i) / p < p :=
    (Nat.div_lt_iff_lt_mul hp.pos).mpr hs_lt
  refine ⟨1, le_rfl, ?_⟩
  rw [pow_one, Nat.mod_eq_of_lt hq_lt]
  exact hq

/-- Medium-prime (`B < p ≤ √(M * T)`) exceptional set `E₁ ⊆ range T` has `4 * E₁.card ≤ T` for all sufficiently large `B` and `T`. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ B₁ : ℕ, ∀ B : ℕ, B₁ ≤ B → ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T₁ : ℕ, ∀ T : ℕ, T₁ ≤ T →
      ∃ E₁ : Finset ℕ, E₁ ⊆ Finset.range T ∧ 4 * E₁.card ≤ T ∧
        ∀ t < T, t ∉ E₁ → ∀ p : ℕ, p.Prime → B < p → p ≤ Nat.sqrt (M * T) →
          ∀ i : ℕ, i ≤ k → (M * (t + 1) - 1) % p = i →
            ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((M * (t + 1) - 1 - i) / p) % p ^ j)

/-- Large-prime (`√(M * T) < p`) exceptional set `E₂ ⊆ range T` (with `∃ j ≥ 1` and `% p^j` eliminated in favour of `p ≤ 2 * ((M * (t + 1) - 1 - i) / p)`) has `4 * E₂.card ≤ T` for all sufficiently large `B` and `T`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B₂ : ℕ, ∀ B : ℕ, B₂ ≤ B → ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T₂ : ℕ, ∀ T : ℕ, T₂ ≤ T →
      ∃ E₂ : Finset ℕ, E₂ ⊆ Finset.range T ∧ 4 * E₂.card ≤ T ∧
        ∀ t < T, t ∉ E₂ → ∀ p : ℕ, p.Prime → B < p → Nat.sqrt (M * T) < p →
          ∀ i : ℕ, i ≤ k → (M * (t + 1) - 1) % p = i →
            p ≤ 2 * ((M * (t + 1) - 1 - i) / p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 k
  obtain ⟨B₁, hB₁⟩ := h1 k
  obtain ⟨B₂, hB₂⟩ := h2 k
  let B := max (max B₁ B₂) (4 * (k + 1) + 2)
  refine ⟨B, by omega, by omega, ?_⟩
  intro M hM hM_smooth
  obtain ⟨T₁, hT₁⟩ := hB₁ B (le_trans (le_max_left B₁ B₂) (le_max_left _ _)) M hM hM_smooth
  obtain ⟨T₂, hT₂⟩ := hB₂ B (le_trans (le_max_right B₁ B₂) (le_max_left _ _)) M hM hM_smooth
  let T := max (max T₁ T₂) (64 * (k + 1) ^ 2 * M + 16 * (k + 1) + 16)
  obtain ⟨E₁, hE₁_sub, hE₁_card, hE₁_ok⟩ :=
    hT₁ T (le_trans (le_max_left T₁ T₂) (le_max_left _ _))
  obtain ⟨E₂, hE₂_sub, hE₂_card, hE₂_ok⟩ :=
    hT₂ T (le_trans (le_max_right T₁ T₂) (le_max_left _ _))
  refine ⟨T, E₁ ∪ E₂, union_subset hE₁_sub hE₂_sub, ?_, ?_⟩
  · have h4div : 4 * ((k + 1) * (T / B)) ≤ T := by
      have h4B : 4 * (k + 1) ≤ B := by omega
      calc 4 * ((k + 1) * (T / B)) = (4 * (k + 1)) * (T / B) := by ring
        _ ≤ B * (T / B) := Nat.mul_le_mul_right _ h4B
        _ ≤ T := Nat.mul_div_le T B
    have hT_big : 64 * (k + 1) ^ 2 * M + 16 * (k + 1) + 16 ≤ T := le_max_right _ _
    have h8sqrt : 8 * (k + 1) * Nat.sqrt (M * T) ≤ T := by
      have hsq : (8 * (k + 1) * Nat.sqrt (M * T)) ^ 2 ≤ T ^ 2 := by
        have h1' : (Nat.sqrt (M * T)) ^ 2 ≤ M * T := by
          rw [sq]; exact Nat.sqrt_le (M * T)
        have h2' : 64 * (k + 1) ^ 2 * M ≤ T := by omega
        calc (8 * (k + 1) * Nat.sqrt (M * T)) ^ 2
            = 64 * (k + 1) ^ 2 * (Nat.sqrt (M * T)) ^ 2 := by ring
          _ ≤ 64 * (k + 1) ^ 2 * (M * T) := Nat.mul_le_mul_left _ h1'
          _ = (64 * (k + 1) ^ 2 * M) * T := by ring
          _ ≤ T * T := Nat.mul_le_mul_right T h2'
          _ = T ^ 2 := by ring
      nlinarith
    have h4tail : 4 * ((k + 1) * (Nat.sqrt (M * T) + 1)) < T := by
      have h8k : 8 * (k + 1) < T := by omega
      nlinarith
    have h4err : 4 * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1)) < 2 * T := by
      have : (k + 1) * (T / B + Nat.sqrt (M * T) + 1) =
          (k + 1) * (T / B) + (k + 1) * (Nat.sqrt (M * T) + 1) := by ring
      omega
    have hunion : (E₁ ∪ E₂).card ≤ E₁.card + E₂.card := card_union_le E₁ E₂
    omega
  · intro t ht htE p hp hpB
    have ht1 : t ∉ E₁ := fun h => htE (mem_union_left _ h)
    have ht2 : t ∉ E₂ := fun h => htE (mem_union_right _ h)
    refine ⟨?_, ?_⟩
    · intro hp2k
      exfalso
      omega
    · intro _ i hi hmod
      by_cases hle : p ≤ Nat.sqrt (M * T)
      · exact hE₁_ok t ht ht1 p hp hpB hle i hi hmod
      · have hgt : Nat.sqrt (M * T) < p := by omega
        exact big_prime_j_one ht hp hgt (hE₂_ok t ht ht2 p hp hpB hgt i hi hmod)

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R1
