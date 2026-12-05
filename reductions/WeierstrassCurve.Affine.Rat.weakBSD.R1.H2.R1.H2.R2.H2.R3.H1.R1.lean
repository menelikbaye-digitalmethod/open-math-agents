import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R3

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R2.H2.R3.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R2.H2.R3.H1
-- Credit: @theopavlove

/-! Separate the rational analytic continuation and Selmer parity input
(Dokchitser–Dokchitser, Annals 172, Theorem 4.19) from evenness of the
divisible Sha corank. The latter does not follow from the parity theorem. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R3_H1_R1

open WeierstrassCurve

/-- Rational continuation and the parity of the 2-infinity Selmer corank,
not just the parity of the Mordell–Weil rank. The latter differs by the
logarithm of the persistent order-two layer. -/
def H1 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic],
  let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
    ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
  ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
    meromorphicOrderAt L 1 = a ∧
    a % 2 = (Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)) % 2

/-- Arithmetic input only: the persistent order-two layer has even dimension.
For a finite group killed by two this is the power-of-four count. Unlike the
Selmer parity theorem, this assertion involves no choice of continuation. -/
def H2 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic],
  ∃ k : ℕ, Nat.card {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
    ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x} = 4 ^ k

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R3.H1 := by
  intro hSelmer hCount E hE
  obtain ⟨L, a, hL, ha, hp⟩ := hSelmer E
  obtain ⟨k, hk⟩ := hCount E
  refine ⟨L, a, hL, ha, ?_⟩
  rw [hk, show (4 : ℕ) ^ k = 2 ^ (2 * k) by rw [pow_mul]; rfl,
    Nat.log_pow (by decide : 1 < 2)] at hp
  omega

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R3_H1_R1
