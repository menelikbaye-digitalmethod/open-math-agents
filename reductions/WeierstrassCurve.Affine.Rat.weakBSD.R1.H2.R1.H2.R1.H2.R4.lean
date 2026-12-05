import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R4 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.
-- Credit: @andrewmata361
--
-- H1: outside analytic rank 0 or 1, some 2-power layer of Sha is finite.
-- H2: outside analytic rank 0 or 1, some finite 2-power layer has order not
--     divisible by that power of 2.
-- main: both witnesses are used. The parent step keeps the non-divisibility.

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R4

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬ ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧
      (meromorphicOrderAt L 1 = 0 ∨ meromorphicOrderAt L 1 = 1)) →
    ∃ n : ℕ, Finite {a : E.tateShafarevich // 2 ^ n • a = 0}

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬ ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧
      (meromorphicOrderAt L 1 = 0 ∨ meromorphicOrderAt L 1 = 1)) →
    ∃ n : ℕ, Finite {a : E.tateShafarevich // 2 ^ n • a = 0} ∧
      ¬ 2 ^ n ∣ Nat.card {a : E.tateShafarevich // 2 ^ n • a = 0}

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 E _ hno
  obtain ⟨n, hn⟩ := h1 E hno
  obtain ⟨m, hm, hnot⟩ := h2 E hno
  have hlayers :
      (Finite {a : E.tateShafarevich // 2 ^ n • a = 0} ∧
        Finite {a : E.tateShafarevich // 2 ^ m • a = 0}) ∧
        ¬ 2 ^ m ∣ Nat.card {a : E.tateShafarevich // 2 ^ m • a = 0} :=
    ⟨⟨hn, hm⟩, hnot⟩
  exact ⟨m, hlayers.2⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R4
