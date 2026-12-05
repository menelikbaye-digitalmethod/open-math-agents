import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R2
import Mathlib

/-! Normalize a rational-two-torsion model by a weighted scaling without
losing either its registered L-coefficients or its dyadic counts. Full rational
2-torsion and a single rational point of order 2 then give separate descent
regimes, distinguished by the discriminant of the remaining quadratic. -/

-- Credit: @theopavlove
namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R2_H2_R1

open WeierstrassCurve
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R2
  (descent_count_variableChange rational_LFunction_variableChange)
open scoped MatrixGroups

private lemma primitive_integral_pair (a b : ℤ) (hb : b ≠ 0) :
    ∃ (A B : ℤ) (u : ℕ), 0 < u ∧ a = (u:ℤ)^2 * A ∧ b = (u:ℤ)^4 * B ∧
      ∀ m : ℕ, 2 ≤ m → ¬ ((m:ℤ)^2 ∣ A ∧ (m:ℤ)^4 ∣ B) := by
  classical
  let P (n : ℕ) : Prop := ∃ (A B : ℤ) (u : ℕ), 0 < u ∧ B.natAbs = n ∧
    a = (u:ℤ)^2 * A ∧ b = (u:ℤ)^4 * B
  have hP : ∃ n, P n := ⟨_, a, b, 1, by decide, rfl, by simp, by simp⟩
  obtain ⟨A,B,u,hu,he,ha,hb'⟩ := Nat.find_spec hP
  refine ⟨A,B,u,hu,ha,hb',?_⟩
  rintro m hm ⟨⟨A',hA⟩,⟨B',hB⟩⟩
  have hp : P B'.natAbs := by
    refine ⟨A',B',u*m, by positivity, rfl, ?_, ?_⟩
    · rw [ha,hA, Nat.cast_mul,mul_pow,mul_assoc]
    · rw [hb',hB, Nat.cast_mul,mul_pow,mul_assoc]
  have hmin := Nat.find_min' hP hp
  rw [← he,hB,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at hmin
  have hB0 : B' ≠ 0 := by
    rintro rfl
    simp [hB] at hb'
    exact hb hb'
  have hpos : 0 < B'.natAbs := Int.natAbs_pos.mpr hB0
  have hm4 : 1 < m^4 := one_lt_pow₀ (by omega : 1 < m) (by decide)
  have hlt := Nat.mul_lt_mul_of_pos_right hm4 hpos
  omega

/-- Full rational 2-torsion: the quadratic factor has square discriminant. -/
def H1 : Prop := ∀ A B : ℤ, B ≠ 0 → A^2 ≠ 4*B → IsSquare (A^2 - 4*B) →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m:ℤ)^2 ∣ A ∧ (m:ℤ)^4 ∣ B)) →
    let W : Affine ℚ := ⟨0,A,0,B,0⟩
    ∀ (N : ℕ) [NeZero N]
      (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
      (d : ℕ),
      (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ)) →
      (∀ j < d, iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv d (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      let X := fun n : ℕ ↦
        Nat.card (W.Point ⧸ (nsmulAddMonoidHom (2^n) : W.Point →+ W.Point).range) *
        Nat.card {x : W.tateShafarevich // (2^n : ℕ) • x = 0}
      ∃ M, ∀ n ≥ M, X n ≠ 0 ∧ X (n+1) = 2^d * X n

/-- A single rational point of order two: the quadratic factor is irreducible. -/
def H2 : Prop := ∀ A B : ℤ, B ≠ 0 → A^2 ≠ 4*B → ¬ IsSquare (A^2 - 4*B) →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m:ℤ)^2 ∣ A ∧ (m:ℤ)^4 ∣ B)) →
    let W : Affine ℚ := ⟨0,A,0,B,0⟩
    ∀ (N : ℕ) [NeZero N]
      (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
      (d : ℕ),
      (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ)) →
      (∀ j < d, iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv d (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      let X := fun n : ℕ ↦
        Nat.card (W.Point ⧸ (nsmulAddMonoidHom (2^n) : W.Point →+ W.Point).range) *
        Nat.card {x : W.tateShafarevich // (2^n : ℕ) • x = 0}
      ∃ M, ∀ n ≥ M, X n ≠ 0 ∧ X (n+1) = 2^d * X n

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R2.H2 := by
  intro hsplit hirr a b hb ha
  dsimp only
  intro N hN f d hmatch hzero hne
  obtain ⟨A,B,u,hu,ha',hb',hprim⟩ := primitive_integral_pair a b hb
  have hB : B ≠ 0 := by rintro rfl; simp at hb'; exact hb hb'
  have hA : A^2 ≠ 4*B := by
    intro he
    apply ha
    rw [ha', hb', mul_pow, ← pow_mul]
    linear_combination ((u:ℤ)^4) * he
  let W : Affine ℚ := ⟨0,A,0,B,0⟩
  let V : Affine ℚ := ⟨0,a,0,b,0⟩
  have hBQ : (B:ℚ) ≠ 0 := by exact_mod_cast hB
  have hAQ : (A:ℚ)^2 - 4*(B:ℚ) ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast hA
  have hdisc : W.Δ = 16*(B:ℚ)^2*((A:ℚ)^2-4*(B:ℚ)) := by
    simp only [W, WeierstrassCurve.Δ, b₂,b₄,b₆,b₈]
    ring
  let : W.IsElliptic := W.isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr (by
    rw [hdisc]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hBQ)) hAQ))
  have huQ : (u:ℚ) ≠ 0 := by exact_mod_cast hu.ne'
  let v : VariableChange ℚ := ⟨(Units.mk0 (u:ℚ) huQ)⁻¹,0,0,0⟩
  have hV : V = v • W := by
    have hqa : (a:ℚ) = (u:ℚ)^2*(A:ℚ) := by exact_mod_cast ha'
    have hqb : (b:ℚ) = (u:ℚ)^4*(B:ℚ) := by exact_mod_cast hb'
    ext <;> simp [V, W, v, variableChange_def, hqa, hqb, pow_two]
  let X (E : Affine ℚ) (n : ℕ) :=
    Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2^n) : E.Point →+ E.Point).range) *
    Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0}
  change ∃ M, ∀ n ≥ M, X V n ≠ 0 ∧ X V (n+1) = 2^d * X V n
  have hcount : X V = X W := funext fun n ↦ by
    rw [hV]
    exact (descent_count_variableChange W v n).symm
  have hcoeff : ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ) := by
    intro n hn
    have hm := hmatch n hn
    change _ = (V.LFunction n : ℂ) at hm
    rwa [hV, rational_LFunction_variableChange W v] at hm
  rw [hcount]
  by_cases hs : IsSquare (A^2 - 4*B)
  · exact hsplit A B hB hA hs hprim N f d hcoeff hzero hne
  · exact hirr A B hB hA hs hprim N f d hcoeff hzero hne

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R2_H2_R1
