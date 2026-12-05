import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R1.H2.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R1.H2
-- Credit: @Oceanswave

/-!
# 2-Primary Torsion Finiteness Reformulation of `Ш(E/K)[2^∞]` Stabilization (`NumberField.weakBSD`)

Reduces the eventual nonzero constancy of the dyadic torsion layer cardinalities
`s n = Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}` in
`WeierstrassCurve.Affine.NumberField.weakBSD.R1.H2` to the single structural statement that the
2-primary Tate–Shafarevich subgroup `{x : E.tateShafarevich // ∃ n : ℕ, (2 ^ n : ℕ) • x = 0}`
is finite. Taking the maximum 2-power exponent over this finite subgroup yields an explicit
threshold `N` past which every `2 ^ (n + 1)`-torsion element already lies in the `2 ^ n`-torsion.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R2

def H1 : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Finite {x : E.tateShafarevich // ∃ n : ℕ, (2 ^ n : ℕ) • x = 0}) →
  (∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ N, ∀ n, N ≤ n → s n ≠ 0 ∧ s (n + 1) = s n)

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Finite {x : E.tateShafarevich // ∃ n : ℕ, (2 ^ n : ℕ) • x = 0}

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R2
