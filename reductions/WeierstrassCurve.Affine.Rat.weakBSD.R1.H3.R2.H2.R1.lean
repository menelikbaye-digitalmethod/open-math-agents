import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H2.R1 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H2
-- Credit: @meat-daemon-404

/-!
# Reduction of Sha[2] finiteness to short integral Weierstrass models

Reduces finiteness of the 2-torsion subgroup of the Tate-Shafarevich group
(`Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}` for all elliptic curves `E` over `ℚ`)
to two independent components:

1. `H1` (Isomorphism invariance): admissible `VariableChange ℚ` preserves finiteness of `Sha[2]`.
2. `H2` (Short integral models): `Sha[2]` is finite for every short integral Weierstrass curve
   `y² = x³ + A x + B` with `A, B : ℤ` and `4 A³ + 27 B² ≠ 0`.

In `main` we prove unconditionally that every elliptic curve `E` over `ℚ` is
`VariableChange ℚ`-equivalent to a short integral model `⟨0, 0, 0, A, B⟩` with
`4 A³ + 27 B² ≠ 0`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H2_R1

/-- Admissible rational variable changes preserve finiteness of `Sha[2]`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (C : WeierstrassCurve.VariableChange ℚ),
    Finite {x : (C • E).tateShafarevich // (2 : ℕ) • x = 0} →
      Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

/-- Finiteness of `Sha[2]` for short integral Weierstrass curves `y² = x³ + A x + B`. -/
def H2 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

lemma exists_short_integral_model (E : WeierstrassCurve.Affine ℚ) [hE : E.IsElliptic] :
    ∃ (C : WeierstrassCurve.VariableChange ℚ) (A B : ℤ),
      4 * A ^ 3 + 27 * B ^ 2 ≠ 0 ∧
      C • E = (⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : WeierstrassCurve.Affine ℚ) := by
  let C₁ : WeierstrassCurve.VariableChange ℚ := ⟨1, 0, -E.a₁ / 2, -E.a₃ / 2⟩
  let E₁ : WeierstrassCurve.Affine ℚ := C₁ • E
  have h1a1 : E₁.a₁ = 0 := by
    simp only [E₁, C₁, WeierstrassCurve.variableChange_def]
    norm_num; ring
  have h1a3 : E₁.a₃ = 0 := by
    simp only [E₁, C₁, WeierstrassCurve.variableChange_def]
    norm_num; ring
  let C₂ : WeierstrassCurve.VariableChange ℚ := ⟨1, -E₁.a₂ / 3, 0, 0⟩
  let E₂ : WeierstrassCurve.Affine ℚ := C₂ • E₁
  have h2a1 : E₂.a₁ = 0 := by
    simp only [E₂, C₂, WeierstrassCurve.variableChange_def, h1a1]
    norm_num
  have h2a2 : E₂.a₂ = 0 := by
    simp only [E₂, C₂, WeierstrassCurve.variableChange_def, h1a1]
    norm_num; ring
  have h2a3 : E₂.a₃ = 0 := by
    simp only [E₂, C₂, WeierstrassCurve.variableChange_def, h1a1, h1a3]
    norm_num
  let d : ℕ := E₂.a₄.den * E₂.a₆.den
  have hd_pos : 0 < d := Nat.mul_pos E₂.a₄.pos E₂.a₆.pos
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  let u : ℚˣ := Units.mk0 (d : ℚ)⁻¹ (inv_ne_zero hd_ne)
  let C₃ : WeierstrassCurve.VariableChange ℚ := ⟨u, 0, 0, 0⟩
  let A : ℤ := E₂.a₄.num * (E₂.a₄.den : ℤ) ^ 3 * (E₂.a₆.den : ℤ) ^ 4
  let B : ℤ := E₂.a₆.num * (E₂.a₄.den : ℤ) ^ 6 * (E₂.a₆.den : ℤ) ^ 5
  have hA : (d : ℚ) ^ 4 * E₂.a₄ = (A : ℚ) := by
    have hnum : (E₂.a₄.num : ℚ) = E₂.a₄ * (E₂.a₄.den : ℚ) := (Rat.mul_den_eq_num E₂.a₄).symm
    simp only [d, A]
    push_cast
    rw [hnum]
    ring
  have hB : (d : ℚ) ^ 6 * E₂.a₆ = (B : ℚ) := by
    have hnum : (E₂.a₆.num : ℚ) = E₂.a₆ * (E₂.a₆.den : ℚ) := (Rat.mul_den_eq_num E₂.a₆).symm
    simp only [d, B]
    push_cast
    rw [hnum]
    ring
  let C : WeierstrassCurve.VariableChange ℚ := C₃ * C₂ * C₁
  have hCE : C • E = (⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : WeierstrassCurve.Affine ℚ) := by
    have h1 : C • E = C₃ • E₂ := by
      simp only [C, E₂, E₁, mul_smul]
    rw [h1]
    ext
    · simp only [C₃, WeierstrassCurve.variableChange_def, h2a1]; norm_num
    · simp only [C₃, WeierstrassCurve.variableChange_def, h2a1, h2a2]; norm_num
    · simp only [C₃, WeierstrassCurve.variableChange_def, h2a1, h2a3]; norm_num
    · simp only [C₃, WeierstrassCurve.variableChange_def, h2a1, h2a2, h2a3, u,
        Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv]
      simpa using hA
    · simp only [C₃, WeierstrassCurve.variableChange_def, h2a1, h2a2, h2a3, u,
        Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv]
      simpa using hB
  have hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    have hCE_ell : (C • E).IsElliptic := by
      rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.variableChange_Δ]
      exact (C.u⁻¹ ^ 12).isUnit.mul (E.isElliptic_iff.mp hE)
    have hΔ_ne : (C • E).Δ ≠ 0 := ((C • E).isElliptic_iff.mp hCE_ell).ne_zero
    rw [hCE] at hΔ_ne
    intro hzero
    apply hΔ_ne
    have hΔ_eq : (⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : WeierstrassCurve.Affine ℚ).Δ =
        -16 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) := by
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [hΔ_eq]
    have hq : (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) = 0 := by exact_mod_cast hzero
    rw [hq, mul_zero]
  exact ⟨C, A, B, hΔ, hCE⟩

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2.H2 := by
  intro hinv hshort E hE
  obtain ⟨C, A, B, hΔ, hCE⟩ := exists_short_integral_model E
  apply hinv E C
  rw [hCE]
  exact hshort A B hΔ

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H2_R1
