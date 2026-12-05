import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Quarter-interval balance and affine image-intersection reduction for Gowers density increment

Raising `C ≥ 3` (with `B ≥ 1`) forces `128 ≤ N` and ensures all four quarter-intervals of length
`N / 4` satisfy the logarithmic length bound (`H1`). Combined with quarter-interval containment
and covering (`H2`) and affine filter-to-image cardinality equality on `Finset.range` (`H3`),
any density excess on one of the four quarters closes immediately, reducing the target to the
quarter-balanced image-intersection form (`H4`).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H1_R3

def H1 : Prop :=
  ∀ (N s : ℕ) (C : ℝ) (B : ℕ), 3 ≤ C → 0 < B → 0 < s → s ≤ N →
    C * (2 + Real.log ((N : ℝ) / (s : ℝ))) ^ B ≤ Real.log (N : ℝ) →
    128 ≤ N ∧ Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (s : ℝ))) ^ B ≤ Real.log ((N / 4 : ℕ) : ℝ)

def H2 : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ), 16 ≤ N → A ⊆ Finset.range N →
    (∀ t < 4, t * (N / 4) + (N / 4 - 1) * 1 < N) ∧
    A.card ≤ (∑ t ∈ Finset.range 4, ((Finset.range (N / 4)).filter (fun i => t * (N / 4) + i * 1 ∈ A)).card) + 3

def H3 : Prop :=
  ∀ (A : Finset ℕ) (a d N' : ℕ), 0 < d →
    ((Finset.range N').filter (fun i => a + i * d ∈ A)).card =
      (((Finset.range N').image (fun i => a + i * d)) ∩ A).card

def H4 : Prop :=
  ∃ (C c : ℝ) (B q : ℕ), 3 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ 0 < B ∧
    ∀ (N p : ℕ) [NeZero p] (A : Finset ℕ), 128 ≤ N →
      A ⊆ Finset.range N → 0 < A.card → 8 * A.card ≤ 7 * N →
      Nat.Prime p → 4 * N < p → p ≤ 8 * N →
      A.card ≤ (∑ t ∈ Finset.range 4, ((Finset.range (N / 4)).filter (fun i => t * (N / 4) + i * 1 ∈ A)).card) + 3 →
      C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ) →
      (∀ t < 4,
        (((Finset.range (N / 4)).filter (fun i => t * (N / 4) + i * 1 ∈ A)).card : ℝ) / ((N / 4 : ℕ) : ℝ) <
          (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ))) →
      (((A.card : ℝ) / (N : ℝ)) ^ 4 / (128 * (4 : ℝ) ^ 4)) ^ 8 * (p : ℝ) ^ 4 ≤
        ∑ x : ZMod p, ∑ h : Fin 3 → ZMod p, ∏ ω : Fin 3 → Bool,
            ((if (x + ∑ j : Fin 3, if ω j then h j else 0).val ∈ A then (1 : ℝ) else 0) -
              ((A.card : ℝ) / (N : ℝ)) *
                (if (x + ∑ j : Fin 3, if ω j then h j else 0).val < N then (1 : ℝ) else 0)) →
      ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧ a + (N' - 1) * d < N ∧
        Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N' : ℝ) ∧
        (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
          ((((Finset.range N').image (fun i => a + i * d)) ∩ A).card : ℝ) / (N' : ℝ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2.H1 := by
  intro h1 h2 h3 h4
  rcases h4 with ⟨C, c, B, q, hC, hc, hc1, hB, hmain⟩
  refine ⟨C, c, B, q, by linarith, hc, hc1, hB, ?_⟩
  intro N p _ A hA hApos hAdens hp hplo hphi hlog hgow
  have hAleN : A.card ≤ N := by simpa using Finset.card_le_card hA
  obtain ⟨hN128, hlen⟩ := h1 N A.card C B hC hB hApos hAleN hlog
  obtain ⟨hcont, hcov⟩ := h2 N A (by omega) hA
  by_cases hbal :
      ∀ t < 4,
        (((Finset.range (N / 4)).filter (fun i => t * (N / 4) + i * 1 ∈ A)).card : ℝ) / ((N / 4 : ℕ) : ℝ) <
          (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ))
  · obtain ⟨a, d, N', hd, hN', hlt, hlen', hdens'⟩ :=
      hmain N p A hN128 hA hApos hAdens hp hplo hphi hcov hlog hbal hgow
    refine ⟨a, d, N', hd, hN', hlt, hlen', ?_⟩
    rw [h3 A a d N' hd]
    exact hdens'
  · push_neg at hbal
    obtain ⟨t, ht, hge⟩ := hbal
    exact ⟨t * (N / 4), 1, N / 4, by omega, by omega, hcont t ht, hlen, hge⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H1_R3
