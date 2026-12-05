import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R2

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H2.R2.H2.R4 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H2.R2.H2
-- Credit: @drdedge

/-! Subprogression `k`-AP pullback and small-prime (`p < 2 ^ k`) absorption for local polynomial-phase correlation. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R2_H2_R4

open Erdos142 Real

def H1 : Prop :=
  ∀ (p k M : ℕ), p.Prime → 5 ≤ k → 1 ≤ M → M ≤ p →
    ∀ (A : Finset (ZMod p)) (a d : ZMod p), d ≠ 0 →
    (¬ ∃ u v : ZMod p, v ≠ 0 ∧ ∀ i : ℕ, i < k → u + (i : ZMod p) * v ∈ A) →
    ((Finset.range M).filter (fun j : ℕ => a + (j : ZMod p) * d ∈ A)).card ≤ Erdos142.r k M ∧
    (¬ ∃ b e : ℕ, 0 < e ∧ ∀ i : ℕ, i < k →
      b + i * e ∈ (Finset.range M).filter (fun j : ℕ => a + (j : ZMod p) * d ∈ A))

def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ C₁ C₂ : ℝ, 0 < C₁ → 0 < C₂ →
    ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
      ∀ p : ℕ, p.Prime → 2 ^ k ≤ p → ∀ A : Finset (ZMod p),
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ A) →
        0 < A.card →
        (∃ a d : ZMod p, d ≠ 0 ∧ ∃ M : ℕ, 1 ≤ M ∧ M ≤ p ∧
          (p : ℝ) ^ ((((A.card : ℝ) / (p : ℝ)) ^ k / (2 * ((k : ℝ) - 1))) ^ C₁) / 2 ≤ (M : ℝ) ∧
          ((Finset.range M).filter (fun j : ℕ => a + (j : ZMod p) * d ∈ A)).card ≤ Erdos142.r k M ∧
          (¬ ∃ b e : ℕ, 0 < e ∧ ∀ i : ℕ, i < k → b + i * e ∈ (Finset.range M).filter (fun j : ℕ => a + (j : ZMod p) * d ∈ A)) ∧
          ∃ φ : Polynomial ℝ, φ.natDegree ≤ k - 2 ∧
            (((A.card : ℝ) / (p : ℝ)) ^ k / (2 * ((k : ℝ) - 1))) ^ C₂ * (M : ℝ) ≤
              ‖∑ j ∈ Finset.range M,
                (Complex.ofReal ((if a + (j : ZMod p) * d ∈ A then (1 : ℝ) else 0) -
                  (A.card : ℝ) / (p : ℝ)) *
                  Complex.exp (2 * Real.pi * Complex.I * Complex.ofReal (φ.eval (j : ℝ))))‖) →
        (A.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R2.H2 := by
  intro h1 h2 k hk5 C₁ C₂ hC₁ hC₂
  rcases h2 k hk5 C₁ C₂ hC₁ hC₂ with ⟨C, c, ε, hC, hc, hε, hcore⟩
  let C' : ℝ := max C (Real.exp (c * Real.log ((2 ^ k : ℕ) : ℝ) ^ ε))
  have hC' : 0 < C' := lt_of_lt_of_le hC (le_max_left _ _)
  refine ⟨C', c, ε, hC', hc, hε, ?_⟩
  intro p hp hkp A hfree hpos hwit
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have h1_le_pR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hlogp_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg h1_le_pR
  by_cases hpbig : 2 ^ k ≤ p
  · rcases hwit with ⟨a, d, hd, M, hM1, hMp, hMpow, φ, hφdeg, hsum⟩
    have hpull := h1 p k M hp hk5 hM1 hMp A a d hd hfree
    have hA_le := hcore p hp hpbig A hfree hpos
      ⟨a, d, hd, M, hM1, hMp, hMpow, hpull.1, hpull.2, φ, hφdeg, hsum⟩
    have hexp_nonneg : 0 ≤ Real.exp (-c * Real.log (p : ℝ) ^ ε) := (Real.exp_pos _).le
    calc (A.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) := hA_le
      _ ≤ C' * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) := by
          apply mul_le_mul_of_nonneg_right _ hexp_nonneg
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) hp_pos.le
  · have hplt : p ≤ 2 ^ k := by omega
    have : Fact p.Prime := ⟨hp⟩
    have hA_le_p : (A.card : ℝ) ≤ (p : ℝ) := by
      have hc1 : A.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ A
      rw [ZMod.card] at hc1
      exact_mod_cast hc1
    have hlogp_le : Real.log (p : ℝ) ≤ Real.log ((2 ^ k : ℕ) : ℝ) :=
      Real.log_le_log hp_pos (by exact_mod_cast hplt)
    have hrpow : Real.log (p : ℝ) ^ ε ≤ Real.log ((2 ^ k : ℕ) : ℝ) ^ ε :=
      Real.rpow_le_rpow hlogp_nonneg hlogp_le hε.le
    have hexp_C' : Real.exp (c * Real.log (p : ℝ) ^ ε) ≤ C' :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrpow hc.le)).trans (le_max_right _ _)
    calc (A.card : ℝ) ≤ (p : ℝ) := hA_le_p
      _ = (Real.exp (c * Real.log (p : ℝ) ^ ε) * Real.exp (-c * Real.log (p : ℝ) ^ ε)) * (p : ℝ) := by
          rw [← Real.exp_add, show c * Real.log (p : ℝ) ^ ε + -c * Real.log (p : ℝ) ^ ε = 0 by ring,
            Real.exp_zero, one_mul]
      _ ≤ (C' * Real.exp (-c * Real.log (p : ℝ) ^ ε)) * (p : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hp_pos.le
          exact mul_le_mul_of_nonneg_right hexp_C' (Real.exp_pos _).le
      _ = C' * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) := by ring

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R2_H2_R4
