import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R3
import Mathlib


namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R3_H1_R1

-- exact-bsd:Lemma 2.6, complementary twist with prescribed splitting
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), HasseWeil.HasMeromorphicContinuation E L → (meromorphicOrderAt L 1 = 0 ∨ meromorphicOrderAt L 1 = 1) → let M : ℕ := 2 * E.Δ.num.natAbs * E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den
    ∃ (d : ℤ) (T : ℂ → ℂ), d < 0 ∧ (M : ℤ)^3 ∣ 1-d ∧ HasseWeil.HasMeromorphicContinuation (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ) T ∧
    (meromorphicOrderAt T 1 = 0 ∨ meromorphicOrderAt T 1 = 1) ∧ meromorphicOrderAt T 1 ≠ meromorphicOrderAt L 1

-- standard: reduction of congruences modulo prime powers
def H2 : Prop :=
  ∀ (M : ℕ) (d : ℤ), (M : ℤ)^3 ∣ 1-d → ∀ (p : ℕ), p.Prime → p ∣ M →
    ¬ (p : ℤ) ∣ d ∧ ∃ x : ℤ, (p : ℤ)^3 ∣ x^2-d

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R3.H1 := by
  intro htw hlocal E _ L hL ho
  obtain ⟨d,T,hd,hm,hT,ht,hn⟩ := htw E L hL ho
  refine ⟨d,hd,hlocal _ d hm,T,hT,?_⟩
  rcases ho with ho | ho <;> rcases ht with ht | ht <;> simp_all

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R3_H1_R1
