import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1
import Mathlib

/-! Separate the shape of the local Euler factors from Hasse's bound over finite fields. -/

open WeierstrassCurve

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1_H1_R1

/-- The local Euler factors of the L-function. At good reduction the coefficient at `p`
is `p + 1` minus the number of points of an elliptic curve over a field with `p` elements,
and the prime-power coefficients follow the recurrence of `1 - a_p T + p T^2`. At bad
reduction the local factor is `1 - a_p T` with `|a_p| ≤ 1`. -/
def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (p : ℕ), p.Prime →
    (∃ (F : Type) (_ : Field F) (_ : Finite F) (W : WeierstrassCurve F),
      W.IsElliptic ∧ Nat.card F = p ∧
      E.LFunction p = (p : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ) ∧
      ∀ k : ℕ, E.LFunction (p ^ (k + 2)) =
        E.LFunction p * E.LFunction (p ^ (k + 1)) - p * E.LFunction (p ^ k)) ∨
    ((∀ k : ℕ, E.LFunction (p ^ (k + 1)) = E.LFunction p * E.LFunction (p ^ k)) ∧
      |E.LFunction p| ≤ 1)

/-- Hasse's theorem: an elliptic curve over a finite field with `q` elements has
`q + 1 - t` points with `|t| ≤ 2 √q`. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (W : WeierstrassCurve F) [W.IsElliptic],
    |(Nat.card F : ℝ) + 1 - (Nat.card W.toAffine.Point : ℝ)| ≤ 2 * Real.sqrt (Nat.card F)

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1.H1 := by
  intro hloc hhasse E _ p hp
  rcases hloc E p hp with ⟨F, _, _, W, hW, hcard, ha, hrecur⟩ | hbad
  · left
    refine ⟨hrecur, ?_⟩
    have h := hhasse F W
    rw [hcard] at h
    rw [ha]
    push_cast
    exact h
  · right
    exact hbad

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1_H1_R1
