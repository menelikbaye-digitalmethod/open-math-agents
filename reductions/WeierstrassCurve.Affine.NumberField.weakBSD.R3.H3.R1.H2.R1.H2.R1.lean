import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R1.H2.R1.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R1.H2.R1.H2
-- Credit: @theopavlove

/-! The all-primes comparison splits into the fixed prime 2 and an arithmetic corank bound
that does not involve an L-series. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1_H2_R1

open WeierstrassCurve

/-- The comparison at the fixed prime 2, where its arithmetic side is a 2-descent invariant. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ n : ℕ, 0 < n → meromorphicOrderAt L 1 = (n : WithTop ℤ) →
    n ≤ Module.finrank ℤ E.Point + Nat.log 2
      (Nat.card {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
        ∀ j : ℕ, ∃ y : E.tateShafarevich, ((2 : ℕ) ^ j) • y = x})

/-- Only minimality at 2 is needed from the prime variation of the persistent Sha dimensions.
This condition is independent of the existence and the order of an analytic continuation. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : Affine K) [E.IsElliptic] (p : ℕ), p.Prime →
    let V (q : ℕ) := {x : E.tateShafarevich // q • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (q ^ j) • y = x}
    Nat.log 2 (Nat.card (V 2)) ≤ Nat.log p (Nat.card (V p))

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1.H2 := by
  intro fixedTwo minTwo K _ _ _ E _ L hL p hp n hn ho
  exact (fixedTwo K E L hL n hn ho).trans (Nat.add_le_add_left (minTwo K E p hp) _)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1_H2_R1
