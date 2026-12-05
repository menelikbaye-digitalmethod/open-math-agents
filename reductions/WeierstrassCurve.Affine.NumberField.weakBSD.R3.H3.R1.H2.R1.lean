import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1

/-! Separate an upper bound by the Selmer corank from the elimination of its Sha correction.
The prime may be chosen separately for each elliptic curve. -/

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R1.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R1.H2
-- Credit: @theopavlove

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1

/-- For each curve, some prime has trivial order-p torsion in the divisible part of the
p-primary Tate–Shafarevich group. The prime need not be uniform in the curve or field. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ p : ℕ, p.Prime ∧ Subsingleton {x : E.tateShafarevich // p • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (p ^ j : ℕ) • y = x}

/-- For every prime, the arithmetic order bound is allowed the contribution of the divisible
p-primary part of Sha. With finite first layer this correction is its p-corank. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → ∀ (p : ℕ), p.Prime →
    ∀ n : ℕ, 0 < n → meromorphicOrderAt L 1 = (n : WithTop ℤ) →
    n ≤ Module.finrank ℤ E.Point + Nat.log p
      (Nat.card {x : E.tateShafarevich // p • x = 0 ∧
        ∀ j : ℕ, ∃ y : E.tateShafarevich, (p ^ j : ℕ) • y = x})

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1.H2 := by
  intro hvanish hbound K _ _ _ E _ L hL n hn horder
  obtain ⟨p, hp, hsub⟩ := hvanish K E
  let V := {x : E.tateShafarevich // p • x = 0 ∧
    ∀ j : ℕ, ∃ y : E.tateShafarevich, (p ^ j : ℕ) • y = x}
  let : Subsingleton V := hsub
  let : Unique V := ⟨⟨⟨0, smul_zero p, fun j ↦ ⟨0, smul_zero (p ^ j)⟩⟩⟩,
    fun _ ↦ Subsingleton.elim _ _⟩
  have hcard : Nat.card V = 1 := Nat.card_unique
  have hb := hbound K E L hL p hp n hn horder
  change n ≤ Module.finrank ℤ E.Point + Nat.log p (Nat.card V) at hb
  rw [hcard, Nat.log_one_right, Nat.add_zero] at hb
  exact exists_linearIndependent_of_le_finrank hb

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1
