import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R1
import Mathlib


namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R1_H3_R1

-- standard: paired elementary divisors of the finite Cassels–Tate quotient
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], let S (n : ℕ) := Nat.card {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∃ y : E.tateShafarevich, (2^n : ℕ) • y = x}
    ∀ n, ∃ q : ℕ, S n = q^2 * S (n+1)

-- standard: multiplication of successive finite indices
def H2 : Prop :=
  ∀ (s : ℕ → ℕ), (∀ j, ∃ q : ℕ, s j = q^2 * s (j+1)) → ∀ n, ∃ t : ℕ, s 0 = t^2 * s n

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R1.H3 := by
  intro hct hchain E _ n
  let S (k : ℕ) := Nat.card {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
    ∃ y : E.tateShafarevich, (2^k : ℕ) • y = x}
  obtain ⟨t,ht⟩ := hchain S (hct E) n
  exact ⟨t, by simpa [S] using ht⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R1_H3_R1
