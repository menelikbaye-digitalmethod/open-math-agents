import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R1

/-! Separate the analytic comparison with dyadic Selmer parity from the parity
of the persistent dyadic contribution of Tate–Shafarevich. -/

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H1.R1.H2.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H1.R1.H2
-- Credit: @theopavlove

open WeierstrassCurve

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R1_H2_R2

/-- Analytic parity compared with point rank plus the persistent Sha contribution. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : Affine K) [E.IsElliptic] (L : ℂ → ℂ), HasseWeil.HasMeromorphicContinuation E L →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2^j : ℕ) • y = x}
    ∃ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) ∧
      m % 2 = ((Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V) : ℕ) : ℤ) % 2

/-- Only evenness of the persistent Sha dimension is needed, not its vanishing. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : Affine K) [E.IsElliptic],
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2^j : ℕ) • y = x}
    Even (Nat.log 2 (Nat.card V))

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R1.H2 := by
  intro compare sha K _ _ _ E _ L hL
  obtain ⟨m, hm, hp⟩ := compare K E L hL
  have hfin : meromorphicOrderAt L 1 ≠ ⊤ := hm.trans_ne WithTop.coe_ne_top
  apply (OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R1.frequent_sign_iff_parity
    (hL.1 1) hfin _).mpr
  rw [hm]
  simp only [WithTop.untop₀_coe]
  let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
    ∀ j : ℕ, ∃ y : E.tateShafarevich, (2^j : ℕ) • y = x}
  obtain ⟨i, hi⟩ := show Even (Nat.log 2 (Nat.card V)) from sha K E
  have hi' : (Nat.log 2 (Nat.card V) : ℤ) = (i : ℤ) + i := by exact_mod_cast hi
  change m % 2 = ((Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V) : ℕ) : ℤ) % 2 at hp
  rw [Nat.cast_add, hi'] at hp
  omega

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R1_H2_R2
