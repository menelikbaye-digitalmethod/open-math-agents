import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R2.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R2.H2
-- Credit: @jwiedeman
-- Every integral model is ℚ-isomorphic to the short model y² = x³ - 27c₄x - 54c₆ (proved here),
-- so modularity of non-semistable curves reduces to short integral models, split by j-invariant:
-- H1: y² = x³ + B (j = 0, CM by ℤ[ω]);  H2: y² = x³ + Ax (j = 1728, CM by ℤ[i]);
-- H3: y² = x³ + Ax + B with A, B ≠ 0 and no semistable integral model.

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1

def H1 : Prop := ∀ B : ℤ, B ≠ 0 →
    ∃ W' : WeierstrassCurve ℤ,
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        C • (⟨0, 0, 0, 0, B⟩ : WeierstrassCurve ℤ).map (Int.castRingHom ℚ) = W'.map (Int.castRingHom ℚ)) ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
        let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
        (a 1 = 1 ∧ (∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n) ∧
          (∀ p r : ℕ, p.Prime → ¬ p ∣ N →
            a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - p * a (p ^ r)) ∧
          (∀ p r : ℕ, p.Prime → p ∣ N → a (p ^ (r + 2)) = a p * a (p ^ (r + 1)))) ∧
        ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W'.Δ → ¬ p ∣ N →
          a p = (((Nat.card (ZMod p) : ℤ) + 1 -
            (Nat.card (W'.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) : ℂ)

def H2 : Prop := ∀ A : ℤ, A ≠ 0 →
    ∃ W' : WeierstrassCurve ℤ,
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        C • (⟨0, 0, 0, A, 0⟩ : WeierstrassCurve ℤ).map (Int.castRingHom ℚ) = W'.map (Int.castRingHom ℚ)) ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
        let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
        (a 1 = 1 ∧ (∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n) ∧
          (∀ p r : ℕ, p.Prime → ¬ p ∣ N →
            a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - p * a (p ^ r)) ∧
          (∀ p r : ℕ, p.Prime → p ∣ N → a (p ^ (r + 2)) = a p * a (p ^ (r + 1)))) ∧
        ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W'.Δ → ¬ p ∣ N →
          a p = (((Nat.card (ZMod p) : ℤ) + 1 -
            (Nat.card (W'.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) : ℂ)

def H3 : Prop := ∀ A B : ℤ, A ≠ 0 → B ≠ 0 → (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).Δ ≠ 0 →
    (∀ (V : WeierstrassCurve ℤ) (D : WeierstrassCurve.VariableChange ℚ),
      D • (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).map (Int.castRingHom ℚ) = V.map (Int.castRingHom ℚ) →
      ¬ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ V.Δ → ¬ (p : ℤ) ∣ V.c₄) →
    ∃ W' : WeierstrassCurve ℤ,
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        C • (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).map (Int.castRingHom ℚ) = W'.map (Int.castRingHom ℚ)) ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
        let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
        (a 1 = 1 ∧ (∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n) ∧
          (∀ p r : ℕ, p.Prime → ¬ p ∣ N →
            a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - p * a (p ^ r)) ∧
          (∀ p r : ℕ, p.Prime → p ∣ N → a (p ^ (r + 2)) = a p * a (p ^ (r + 1)))) ∧
        ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W'.Δ → ¬ p ∣ N →
          a p = (((Nat.card (ZMod p) : ℤ) + 1 -
            (Nat.card (W'.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) : ℂ)

/-- Every integral Weierstrass curve is ℚ-isomorphic to `y² = x³ - 27c₄x - 54c₆`. -/
theorem exists_short (W : WeierstrassCurve ℤ) :
    ∃ C : WeierstrassCurve.VariableChange ℚ,
      C • W.map (Int.castRingHom ℚ) =
        (⟨0, 0, 0, -27 * W.c₄, -54 * W.c₆⟩ : WeierstrassCurve ℤ).map (Int.castRingHom ℚ) := by
  refine ⟨⟨Units.mk0 (1 / 6 : ℚ) (by norm_num), -((W.b₂ : ℚ)) / 12, -(W.a₁ : ℚ) / 2,
    -((W.a₃ : ℚ) + (-((W.b₂ : ℚ)) / 12) * W.a₁) / 2⟩, ?_⟩
  ext <;>
    simp [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] <;> ring

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2.H2 := by
  intro h1 h2 h3 W hΔ hns
  obtain ⟨C0, hC0⟩ := exists_short W
  have hΔS : (⟨0, 0, 0, -27 * W.c₄, -54 * W.c₆⟩ : WeierstrassCurve ℤ).Δ ≠ 0 := by
    intro h0
    have h := congrArg WeierstrassCurve.Δ hC0
    rw [WeierstrassCurve.variableChange_Δ, WeierstrassCurve.map_Δ, WeierstrassCurve.map_Δ, h0] at h
    simp at h
    exact hΔ h
  have key : ∃ W' : WeierstrassCurve ℤ,
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        C • (⟨0, 0, 0, -27 * W.c₄, -54 * W.c₆⟩ : WeierstrassCurve ℤ).map (Int.castRingHom ℚ) = W'.map (Int.castRingHom ℚ)) ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
        let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
        (a 1 = 1 ∧ (∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n) ∧
          (∀ p r : ℕ, p.Prime → ¬ p ∣ N →
            a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - p * a (p ^ r)) ∧
          (∀ p r : ℕ, p.Prime → p ∣ N → a (p ^ (r + 2)) = a p * a (p ^ (r + 1)))) ∧
        ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W'.Δ → ¬ p ∣ N →
          a p = (((Nat.card (ZMod p) : ℤ) + 1 -
            (Nat.card (W'.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) : ℂ) := by
    by_cases hA : -27 * W.c₄ = 0
    · by_cases hB : -54 * W.c₆ = 0
      · exfalso
        apply hΔS
        rw [hA, hB]
        simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
          WeierstrassCurve.b₈]
      · rw [hA]
        exact h1 _ hB
    · by_cases hB : -54 * W.c₆ = 0
      · rw [hB]
        exact h2 _ hA
      · refine h3 _ _ hA hB hΔS ?_
        intro V D hD
        refine hns V (D * C0) ?_
        rw [mul_smul, hC0, hD]
  obtain ⟨W', ⟨C, hC⟩, rest⟩ := key
  exact ⟨W', ⟨C * C0, by rw [mul_smul, hC0, hC]⟩, rest⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1
