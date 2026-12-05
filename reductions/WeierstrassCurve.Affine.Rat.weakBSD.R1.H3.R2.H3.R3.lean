import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2
import Mathlib

-- Credit: @perturbedmuffin

/-! Bounded 2-primary exponent removes the Sha correction from the rank comparison. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3

/-- A nonzero element of order two cannot be divided by every power of two
when the primary component has bounded exponent. -/
private theorem divisible_card (S : Type*) [AddCommGroup S]
    (bound : ∃ b : ℕ, ∀ x : S, (∃ k : ℕ, (2 ^ k : ℕ) • x = 0) →
      (2 ^ b : ℕ) • x = 0) :
    Nat.card {x : S // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : S, (2 ^ j : ℕ) • y = x} = 1 := by
  obtain ⟨b, hb⟩ := bound
  let V := {x : S // (2 : ℕ) • x = 0 ∧
    ∀ j : ℕ, ∃ y : S, (2 ^ j : ℕ) • y = x}
  let zeroV : V := ⟨0, nsmul_zero _, fun j => ⟨0, nsmul_zero _⟩⟩
  let _ : Unique V :=
    { default := zeroV
      uniq := fun x => by
        apply Subtype.ext
        change x.val = 0
        obtain ⟨y, hy⟩ := x.property.2 b
        have hy₂ : (2 ^ (b + 1) : ℕ) • y = 0 := by
          rw [pow_succ', mul_smul, hy, x.property.1]
        exact hy.symm.trans (hb y ⟨b + 1, hy₂⟩) }
  exact Nat.card_unique

/-- Existence of the meromorphic continuation over the rationals. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

/-- Ordinary BSD rank equality for any given continuation. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
      meromorphicOrderAt L 1 = (Module.finrank ℤ E.Point : WithTop ℤ)

/-- Bounded exponent of the 2-primary Tate–Shafarevich group. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ b : ℕ, ∀ x : E.tateShafarevich, (∃ k : ℕ, (2 ^ k : ℕ) • x = 0) →
      (2 ^ b : ℕ) • x = 0

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2.H3 := by
  intro continuation rank_comparison bounded_sha E hE
  obtain ⟨L, hL⟩ := continuation E
  refine ⟨L, hL, ?_⟩
  rw [divisible_card E.tateShafarevich (bounded_sha E)]
  simpa only [Nat.log_one_right, add_zero] using rank_comparison E L hL

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3
