import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Half-interval and parity-progression balance reduction for ZMod-p Gowers density increment

Raising `K ≥ 3` (with `A ≥ 1`) forces `32 ≤ N` and ensures both interval halves (`a ∈ {0, N/2}, d = 1`)
and both parity classes (`0 + 2j`, `1 + 2j`) satisfy the length bound `N * exp(-K * log(3/δ)^A) ≤ M` (`H1`).
Combined with containment and half/parity covering inequalities on `[1, N]` (`H2`, `H3`), any density
excess on a half or parity class closes immediately, leaving only the balanced core (`H4`).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R2

def H1 : Prop :=
  ∀ (N s : ℕ) (K A : ℝ), 3 ≤ K → 1 ≤ A → 0 < s → s ≤ N →
    K * Real.log (3 / ((s : ℝ) / (N : ℝ))) ^ A + 1 ≤ Real.log (N : ℝ) →
    32 ≤ N ∧ (N : ℝ) * Real.exp (-K * Real.log (3 / ((s : ℝ) / (N : ℝ))) ^ A) ≤ (((N - 1) / 2 : ℕ) : ℝ)

def H2 : Prop :=
  ∀ (N : ℕ) (S : Finset ℕ), 4 ≤ N → S ⊆ Finset.Icc 1 N →
    (∀ j ∈ Finset.Icc 1 (N / 2), 0 + j * 1 ∈ Finset.Icc 1 N ∧ N / 2 + j * 1 ∈ Finset.Icc 1 N) ∧
    (∀ j ∈ Finset.Icc 1 (N / 2), 0 + j * 2 ∈ Finset.Icc 1 N) ∧
    (∀ j ∈ Finset.Icc 1 ((N - 1) / 2), 1 + j * 2 ∈ Finset.Icc 1 N) ∧
    S.card ≤ ((Finset.Icc 1 (N / 2)).filter (fun j => 0 + j * 1 ∈ S)).card +
      ((Finset.Icc 1 (N / 2)).filter (fun j => N / 2 + j * 1 ∈ S)).card + 1

def H3 : Prop :=
  ∀ (N : ℕ) (S : Finset ℕ), 4 ≤ N → S ⊆ Finset.Icc 1 N →
    S.card ≤ ((Finset.Icc 1 (N / 2)).filter (fun j => 0 + j * 2 ∈ S)).card +
      ((Finset.Icc 1 ((N - 1) / 2)).filter (fun j => 1 + j * 2 ∈ S)).card + 1

def H4 : Prop :=
  ∀ k : ℕ, 5 ≤ k →
  ∃ K A B γ : ℝ, 3 ≤ K ∧ 1 ≤ A ∧ 0 ≤ B ∧ 0 < γ ∧
    ∀ (N p : ℕ) [NeZero p], p.Prime → 32 ≤ N → k ≤ N → 2 * N < p → p ≤ 4 * N →
      ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → 0 < S.card →
        let δ : ℝ := (S.card : ℝ) / (N : ℝ)
        let g : ZMod p → ℝ := fun x =>
          (if x.val ∈ S then (1 : ℝ) else 0) - δ * (if 1 ≤ x.val ∧ x.val ≤ N then 1 else 0)
        S.card ≤ ((Finset.Icc 1 (N / 2)).filter (fun j => 0 + j * 1 ∈ S)).card +
          ((Finset.Icc 1 (N / 2)).filter (fun j => N / 2 + j * 1 ∈ S)).card + 1 →
        S.card ≤ ((Finset.Icc 1 (N / 2)).filter (fun j => 0 + j * 2 ∈ S)).card +
          ((Finset.Icc 1 ((N - 1) / 2)).filter (fun j => 1 + j * 2 ∈ S)).card + 1 →
        (((Finset.Icc 1 (N / 2)).filter (fun j => 0 + j * 1 ∈ S)).card : ℝ) / ((N / 2 : ℕ) : ℝ) < δ * (1 + γ / Real.log (3 / δ) ^ B) →
        (((Finset.Icc 1 (N / 2)).filter (fun j => N / 2 + j * 1 ∈ S)).card : ℝ) / ((N / 2 : ℕ) : ℝ) < δ * (1 + γ / Real.log (3 / δ) ^ B) →
        (((Finset.Icc 1 (N / 2)).filter (fun j => 0 + j * 2 ∈ S)).card : ℝ) / ((N / 2 : ℕ) : ℝ) < δ * (1 + γ / Real.log (3 / δ) ^ B) →
        (((Finset.Icc 1 ((N - 1) / 2)).filter (fun j => 1 + j * 2 ∈ S)).card : ℝ) / (((N - 1) / 2 : ℕ) : ℝ) < δ * (1 + γ / Real.log (3 / δ) ^ B) →
        (δ ^ k / (256 * (k : ℝ) ^ 2)) ^ (2 ^ (k - 1)) ≤
          (1 / (p : ℝ) ^ k) * ∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p,
            ∏ ω : Fin (k - 1) → Bool, g (x + ∑ j : Fin (k - 1), if ω j = true then h j else 0) →
        K * Real.log (3 / δ) ^ A + 1 ≤ Real.log (N : ℝ) →
        ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧ (∀ j ∈ Finset.Icc 1 M, a + j * d ∈ Finset.Icc 1 N) ∧
          (N : ℝ) * Real.exp (-K * Real.log (3 / δ) ^ A) ≤ (M : ℝ) ∧
          δ * (1 + γ / Real.log (3 / δ) ^ B) ≤ (((Finset.Icc 1 M).filter (fun j => a + j * d ∈ S)).card : ℝ) / (M : ℝ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 k hk
  rcases h4 k hk with ⟨K, A, B, γ, hK, hA, hB, hγ, hmain⟩
  refine ⟨K, A, B, γ, by linarith, hA, hB, hγ, ?_⟩
  intro N p _ hp hkN h2Np hp4N S hSsub hSpos δ g hgow hlog
  have hSleN : S.card ≤ N := by simpa using Finset.card_le_card hSsub
  obtain ⟨hN32, hlen⟩ := h1 N S.card K A hK hA hSpos hSleN hlog
  obtain ⟨hc1, hc2, hc3, hcov1⟩ := h2 N S (by omega) hSsub
  have hcov2 := h3 N S (by omega) hSsub
  have hlen_half : (N : ℝ) * Real.exp (-K * Real.log (3 / δ) ^ A) ≤ ((N / 2 : ℕ) : ℝ) :=
    hlen.trans (by exact_mod_cast (show (N - 1) / 2 ≤ N / 2 by omega))
  by_cases hb1 : (((Finset.Icc 1 (N / 2)).filter (fun j => 0 + j * 1 ∈ S)).card : ℝ) / ((N / 2 : ℕ) : ℝ) < δ * (1 + γ / Real.log (3 / δ) ^ B)
  · by_cases hb2 : (((Finset.Icc 1 (N / 2)).filter (fun j => N / 2 + j * 1 ∈ S)).card : ℝ) / ((N / 2 : ℕ) : ℝ) < δ * (1 + γ / Real.log (3 / δ) ^ B)
    · by_cases hb3 : (((Finset.Icc 1 (N / 2)).filter (fun j => 0 + j * 2 ∈ S)).card : ℝ) / ((N / 2 : ℕ) : ℝ) < δ * (1 + γ / Real.log (3 / δ) ^ B)
      · by_cases hb4 : (((Finset.Icc 1 ((N - 1) / 2)).filter (fun j => 1 + j * 2 ∈ S)).card : ℝ) / (((N - 1) / 2 : ℕ) : ℝ) < δ * (1 + γ / Real.log (3 / δ) ^ B)
        · exact hmain N p hp hN32 hkN h2Np hp4N S hSsub hSpos hcov1 hcov2 hb1 hb2 hb3 hb4 hgow hlog
        · exact ⟨1, 2, (N - 1) / 2, by omega, by omega, hc3, hlen, le_of_not_gt hb4⟩
      · exact ⟨0, 2, N / 2, by omega, by omega, hc2, hlen_half, le_of_not_gt hb3⟩
    · exact ⟨N / 2, 1, N / 2, by omega, by omega, fun j hj => (hc1 j hj).2, hlen_half, le_of_not_gt hb2⟩
  · exact ⟨0, 1, N / 2, by omega, by omega, fun j hj => (hc1 j hj).1, hlen_half, le_of_not_gt hb1⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R2
