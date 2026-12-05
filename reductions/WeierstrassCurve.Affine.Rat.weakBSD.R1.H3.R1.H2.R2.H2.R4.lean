import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R4 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2
-- Credit: @jwiedeman

/-!
Splits prime-power modularity of short integral models `y² = x³ + A x + B` by `j`-invariant
into the two complex-multiplication families and the remaining curves:

* `H1` (`j = 0`): the curves `y² = x³ + B`, `B ≠ 0`, with CM by `ℤ[ζ₃]`;
* `H2` (`j = 1728`): the curves `y² = x³ + A x`, `A ≠ 0`, with CM by `ℤ[i]`;
* `H3`: the curves with `A ≠ 0` and `B ≠ 0`.

For `H1` and `H2` the cusp form is the theta series of a Hecke Grössencharacter of `ℚ(√-3)`,
respectively `ℚ(i)` (Deuring; Hecke; Shimura), so these two steps do not need the
modularity-lifting argument of Wiles and Breuil–Conrad–Diamond–Taylor, which is confined to `H3`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4

/-- Prime-power modularity for the `j = 0` curves `y² = x³ + B`. -/
def H1 : Prop :=
  ∀ (B : ℤ), B ≠ 0 →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, 0, (B : ℚ)⟩
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n →
          (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
            (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
          (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) = (E.LFunction (p ^ k) : ℂ))

/-- Prime-power modularity for the `j = 1728` curves `y² = x³ + A x`. -/
def H2 : Prop :=
  ∀ (A : ℤ), A ≠ 0 →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), 0⟩
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n →
          (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
            (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
          (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) = (E.LFunction (p ^ k) : ℂ))

/-- Prime-power modularity for short integral models with `A ≠ 0` and `B ≠ 0`. -/
def H3 : Prop :=
  ∀ (A B : ℤ), A ≠ 0 → B ≠ 0 → 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n →
          (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
            (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
          (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) = (E.LFunction (p ^ k) : ℂ))

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2.H2 := by
  intro h1 h2 h3 A B hAB
  by_cases hA : A = 0
  · subst hA
    have hB : B ≠ 0 := by
      rintro rfl
      exact hAB (by norm_num)
    have := h1 B hB
    simpa only [Int.cast_zero] using this
  · by_cases hB : B = 0
    · subst hB
      have := h2 A hA
      simpa only [Int.cast_zero] using this
    · exact h3 A B hA hB hAB

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4
