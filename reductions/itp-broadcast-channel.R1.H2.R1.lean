import OMAReductions.R_itp_broadcast_channel_R1

-- Reduction itp-broadcast-channel.R1.H2.R1 of step itp-broadcast-channel.R1.H2

/-!
# Closure Elimination and Zero-Capacity Single-Input Theorem for Broadcast Channels

Reduces `itp-broadcast-channel.R1.H2` (Marton's converse `bcCapacityRegion W ⊆ martonInnerBound W`
for all finite-alphabet two-receiver discrete memoryless broadcast channels `W`) by eliminating
the outer closure, empty alphabets, single-input channels (`kX = 1`), and the trivial zero rate
pair `(0, 0)`:

* `H1`:
  1. Channels with an empty input or output alphabet (`kX = 0 ∨ kY₁ = 0 ∨ kY₂ = 0`) have no
     operationally achievable rate pairs.
  2. Every nonempty-input broadcast channel (`0 < kX`) satisfies `(0, 0) ∈ martonInnerBound W`
     (witnessed by trivial singleton auxiliaries `kQ = kU = kV = 1` and a deterministic input).
  3. Any single-input broadcast channel (`kX = 1`) has zero capacity (`R₁ = 0 ∧ R₂ = 0` for every
     achievable rate pair), proved from the exact average-error identity `P_e = 1 - 1 / (M₁ * M₂)`.
* `H2`: pointwise Marton converse restricted to non-degenerate channels (`2 ≤ kX`, `1 ≤ kY₁`,
  `1 ≤ kY₂`) and operationally achievable rate pairs `(R₁, R₂)` with `0 < R₁ ∨ 0 < R₂`.
-/

namespace OMA.R_itp_broadcast_channel_R1_H2_R1

open OMA.S_itp_broadcast_channel

/-- Degenerate-alphabet impossibility, zero-rate feasibility `(0, 0) ∈ martonInnerBound W`, and the
exact zero-capacity converse for single-input broadcast channels (`kX = 1`). -/
def H1 : Prop :=
  (∀ (kX kY₁ kY₂ : ℕ) (W : Fin kX → Fin kY₁ × Fin kY₂ → ℝ), IsBC W →
    (kX = 0 ∨ kY₁ = 0 ∨ kY₂ = 0) → ∀ R₁ R₂ : ℝ, ¬ IsBCAchievable W R₁ R₂) ∧
  (∀ (kX kY₁ kY₂ : ℕ) (W : Fin kX → Fin kY₁ × Fin kY₂ → ℝ), IsBC W → 0 < kX →
    ((0 : ℝ), (0 : ℝ)) ∈ martonInnerBound W) ∧
  (∀ (kY₁ kY₂ : ℕ) (W : Fin 1 → Fin kY₁ × Fin kY₂ → ℝ), IsBC W →
    ∀ R₁ R₂ : ℝ, IsBCAchievable W R₁ R₂ → R₁ = 0 ∧ R₂ = 0)

/-- Pointwise Marton converse for non-degenerate broadcast channels (`2 ≤ kX`, `1 ≤ kY₁`, `1 ≤ kY₂`)
at positive operationally achievable rate pairs (`0 < R₁ ∨ 0 < R₂`). -/
def H2 : Prop :=
  ∀ (kX kY₁ kY₂ : ℕ), 2 ≤ kX → 1 ≤ kY₁ → 1 ≤ kY₂ →
    ∀ (W : Fin kX → Fin kY₁ × Fin kY₂ → ℝ), IsBC W →
    ∀ R₁ R₂ : ℝ, IsBCAchievable W R₁ R₂ → (0 < R₁ ∨ 0 < R₂) →
      (R₁, R₂) ∈ martonInnerBound W

theorem main : H1 → H2 → OMA.R_itp_broadcast_channel_R1.H2 := by
  intro hdeg hpos kX kY₁ kY₂ W hW
  unfold bcCapacityRegion
  refine closure_minimal ?_ isClosed_closure
  rintro ⟨R₁, R₂⟩ hach
  by_cases h0 : kX = 0 ∨ kY₁ = 0 ∨ kY₂ = 0
  · exact absurd hach (hdeg.1 kX kY₁ kY₂ W hW h0 R₁ R₂)
  · have hkY₁ : 1 ≤ kY₁ := by omega
    have hkY₂ : 1 ≤ kY₂ := by omega
    by_cases hkX1 : kX = 1
    · subst hkX1
      obtain ⟨rfl, rfl⟩ := hdeg.2.2 kY₁ kY₂ W hW R₁ R₂ hach
      exact hdeg.2.1 1 kY₁ kY₂ W hW Nat.one_pos
    · have hkX2 : 2 ≤ kX := by omega
      rcases eq_or_lt_of_le (show 0 ≤ R₁ from hach.1) with hR1 | hR1
      · rcases eq_or_lt_of_le (show 0 ≤ R₂ from hach.2.1) with hR2 | hR2
        · rw [← hR1, ← hR2]
          exact hdeg.2.1 kX kY₁ kY₂ W hW (by omega)
        · exact hpos kX kY₁ kY₂ hkX2 hkY₁ hkY₂ W hW R₁ R₂ hach (Or.inr hR2)
      · exact hpos kX kY₁ kY₂ hkX2 hkY₁ hkY₂ W hW R₁ R₂ hach (Or.inl hR1)

end OMA.R_itp_broadcast_channel_R1_H2_R1
