import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R6

-- Reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R6.H2.R1 of step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R6.H2
-- Credit: @TheBarLab

/-!
# Prime-Cyclic `ZMod p` Transfer for 3-AP-Rich 4-AP-Free Ternary Sets (`R2.H1.R1.H2.R2.H1.R6.H2.R1`)

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R6.H2` by proving
unconditionally:
1. Non-triviality `3 ≤ S.card` whenever `S` is 3-AP-rich (`S.card < 2 * T_3(S)`);
2. Exact scale transfer from `p ∈ (8 * 3^m, 16 * 3^m]` (`C₀ = 16 * C₁`), reducing the ternary
   interval comparison `r 4 (3^m)` vs `r 3 (3^m)` to `4`-AP-free subsets `E ⊆ ZMod p` (`H2`) via
   the no-wraparound Bertrand prime embedding (`H1`).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R6_H2_R1

open Erdos142 Finset Real

/-- No-wraparound prime-modulus embedding: every `k`-AP-free `S ⊆ Icc 1 N` (`k ≥ 2`, `N ≥ 1`)
embeds injectively into a `k`-AP-free subset `E ⊆ ZMod p` for a prime `p ∈ (2 k N, 4 k N]`. -/
def H1 : Prop :=
  ∀ k N : ℕ, 2 ≤ k → 1 ≤ N →
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → (S : Set ℕ).IsAPOfLengthFree k →
    ∃ p : ℕ, p.Prime ∧ 2 * k * N < p ∧ p ≤ 4 * k * N ∧
      ∃ E : Finset (ZMod p), E.card = S.card ∧
        ∀ a d : ZMod p, d ≠ 0 → ∃ j : Fin k, a + (j.val : ZMod p) * d ∉ E

/-- Core: relative `4`-AP vs `3`-AP density comparison in prime cyclic groups `ZMod p`
(`8 * 3^m < p ≤ 16 * 3^m`) for `4`-AP-free subsets `E ⊆ ZMod p` with `3 ≤ E.card`. -/
def H2 : Prop :=
  ∃ θ C₁ : ℝ, 1 / 2 < θ ∧ 0 < C₁ ∧
    ∀ m : ℕ, 1 ≤ m → ∀ p : ℕ, p.Prime → 8 * 3 ^ m < p → p ≤ 16 * 3 ^ m →
      ∀ E : Finset (ZMod p), 3 ≤ E.card →
        (∀ a d : ZMod p, d ≠ 0 → ∃ j : Fin 4, a + (j.val : ZMod p) * d ∉ E) →
        (E.card : ℝ) ≤ C₁ * (p : ℝ) *
          ((Erdos142.r 3 (3 ^ m) : ℝ) / ((3 ^ m : ℕ) : ℝ)) ^ θ

lemma three_le_card_of_ap3_rich {M : ℕ} {S : Finset ℕ}
    (hrich : S.card < 2 * (((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter
      (fun p => p.1 ∈ S ∧ p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S)).card)) :
    3 ≤ S.card := by
  have hpos : 0 < ((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter
      (fun p => p.1 ∈ S ∧ p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S)).card := by omega
  obtain ⟨⟨a, d⟩, had⟩ := Finset.card_pos.mp hpos
  obtain ⟨had_prod, ha, had1, had2⟩ := Finset.mem_filter.mp had
  have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_product.mp had_prod).2).1
  have hsub : ({a, a + d, a + 2 * d} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard3 : ({a, a + d, a + 2 * d} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp; omega
    · simp; omega
  rw [← hcard3]
  exact Finset.card_le_card hsub

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R6.H2 := by
  intro hembed hcore
  obtain ⟨θ, C₁, hθ, hC₁, hbound⟩ := hcore
  refine ⟨θ, 16 * C₁, hθ, by positivity, ?_⟩
  intro m hm S hSIcc hfree hrich
  have h3m_pos : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
  have hS3 : 3 ≤ S.card := three_le_card_of_ap3_rich hrich
  obtain ⟨p, hp, hlt, hle, E, hEcard, hEfree⟩ := hembed 4 (3 ^ m) (by decide) h3m_pos S hSIcc hfree
  have hE3 : 3 ≤ E.card := by omega
  have hB := hbound m hm p hp (by omega) (by omega) E hE3 hEfree
  have hE_eq : (S.card : ℝ) = (E.card : ℝ) := by exact_mod_cast hEcard.symm
  have hp_le : (p : ℝ) ≤ 16 * ((3 ^ m : ℕ) : ℝ) := by exact_mod_cast hle
  have hratio_nn : (0 : ℝ) ≤ ((Erdos142.r 3 (3 ^ m) : ℝ) / ((3 ^ m : ℕ) : ℝ)) ^ θ :=
    Real.rpow_nonneg (by positivity) θ
  rw [hE_eq]
  calc (E.card : ℝ)
      ≤ C₁ * (p : ℝ) * ((Erdos142.r 3 (3 ^ m) : ℝ) / ((3 ^ m : ℕ) : ℝ)) ^ θ := hB
    _ ≤ C₁ * (16 * ((3 ^ m : ℕ) : ℝ)) * ((Erdos142.r 3 (3 ^ m) : ℝ) / ((3 ^ m : ℕ) : ℝ)) ^ θ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp_le hC₁.le) hratio_nn
    _ = 16 * C₁ * ((3 ^ m : ℕ) : ℝ) * ((Erdos142.r 3 (3 ^ m) : ℝ) / ((3 ^ m : ℕ) : ℝ)) ^ θ := by ring

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R6_H2_R1
