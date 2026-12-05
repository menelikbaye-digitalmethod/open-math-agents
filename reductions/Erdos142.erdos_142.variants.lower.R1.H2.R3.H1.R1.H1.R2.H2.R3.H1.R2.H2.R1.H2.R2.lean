import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Modulo-3 progression balance and strict log-density reduction for Gowers density increment

Raising `C ≥ 2` (with `B ≥ 1`) forces `48 ≤ N` and ensures all three modulo-3 progressions
(`r + 3 * i`, `r < 3`, `i < N / 3`) satisfy the logarithmic length bound (`H1`). Combined with
mod-3 containment and covering (`H2`) and the strict density gap `0 < log (N / |A|)` from
`2 * k * |A| ≤ (2 * k - 1) * N` (`H3`), any mod-3 density excess closes immediately, leaving
only the mod-3-balanced core (`H4`).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H2_R2

def H1 : Prop :=
  ∀ (N s : ℕ) (C : ℝ) (B : ℕ), 2 ≤ C → 0 < B → 0 < s → s ≤ N →
    C * (2 + Real.log ((N : ℝ) / (s : ℝ))) ^ B ≤ Real.log (N : ℝ) →
    48 ≤ N ∧ Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (s : ℝ))) ^ B ≤ Real.log ((N / 3 : ℕ) : ℝ)

def H2 : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ), 6 ≤ N → A ⊆ Finset.range N →
    (∀ r < 3, r + (N / 3 - 1) * 3 < N) ∧
    A.card ≤ (∑ r ∈ Finset.range 3, ((Finset.range (N / 3)).filter (fun i => r + i * 3 ∈ A)).card) + 2

def H3 : Prop :=
  ∀ (k N s : ℕ), 4 ≤ k → 0 < s → 2 * k * s ≤ (2 * k - 1) * N →
    s < N ∧ (1 : ℝ) / (2 * (k : ℝ)) ≤ 1 - (s : ℝ) / (N : ℝ) ∧ 0 < Real.log ((N : ℝ) / (s : ℝ))

def H4 : Prop :=
  ∀ k : ℕ, 6 ≤ k →
  ∃ (C c : ℝ) (B q : ℕ), 2 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ 0 < B ∧
    ∀ (N p : ℕ) [NeZero p] (A : Finset ℕ), 48 ≤ N →
      A ⊆ Finset.range N → 0 < A.card → A.card < N → 2 * k * A.card ≤ (2 * k - 1) * N →
      0 < Real.log ((N : ℝ) / (A.card : ℝ)) →
      Nat.Prime p → k * N < p → p ≤ 2 * k * N →
      A.card ≤ (∑ r ∈ Finset.range 3, ((Finset.range (N / 3)).filter (fun i => r + i * 3 ∈ A)).card) + 2 →
      C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ) →
      (∀ r < 3,
        (((Finset.range (N / 3)).filter (fun i => r + i * 3 ∈ A)).card : ℝ) / ((N / 3 : ℕ) : ℝ) <
          (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ))) →
      (((A.card : ℝ) / (N : ℝ)) ^ k / (128 * (k : ℝ) ^ 4)) ^ (2 ^ (k - 1)) * (p : ℝ) ^ k ≤
        ∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p, ∏ ω : Fin (k - 1) → Bool,
            ((if (x + ∑ j : Fin (k - 1), if ω j then h j else 0).val ∈ A then (1 : ℝ) else 0) -
              ((A.card : ℝ) / (N : ℝ)) *
                (if (x + ∑ j : Fin (k - 1), if ω j then h j else 0).val < N then (1 : ℝ) else 0)) →
      ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧ a + (N' - 1) * d < N ∧
        Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N' : ℝ) ∧
        (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
          (((Finset.range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1.H2 := by
  intro h1 h2 h3 h4 k hk
  rcases h4 k hk with ⟨C, c, B, q, hC, hc, hc1, hB, hmain⟩
  refine ⟨C, c, B, q, by linarith, hc, hc1, hB, ?_⟩
  intro N p _ A hA hApos hAdens hp hplo hphi hlog hgow
  have hAleN : A.card ≤ N := by simpa using Finset.card_le_card hA
  obtain ⟨hN48, hlen⟩ := h1 N A.card C B hC hB hApos hAleN hlog
  obtain ⟨hcont, hcov⟩ := h2 N A (by omega) hA
  have hAdens' : 2 * k * A.card ≤ (2 * k - 1) * N := by omega
  obtain ⟨hAltN, _hgap, hlogpos⟩ := h3 k N A.card (by omega) hApos hAdens'
  by_cases hbal :
      ∀ r < 3,
        (((Finset.range (N / 3)).filter (fun i => r + i * 3 ∈ A)).card : ℝ) / ((N / 3 : ℕ) : ℝ) <
          (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ))
  · exact hmain N p A hN48 hA hApos hAltN hAdens hlogpos hp hplo hphi hcov hlog hbal hgow
  · push_neg at hbal
    obtain ⟨r, hr, hge⟩ := hbal
    exact ⟨r, 3, N / 3, by omega, by omega, hcont r hr, hlen, hge⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H2_R2
