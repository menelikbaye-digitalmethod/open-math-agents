import OMAReductions.R_CongruentNumber_Tunnell_odd_R2
import Mathlib

/-! Tunnell's odd square-value step: an entire continuation on every odd squarefree
twist, a nonzero modular-symbol calculation for every prime 3 modulo 8, and a
remaining zero criterion. The period in the registered parent is allowed to
depend on the twist. Both the nonzero and zero cases are handled explicitly. -/
namespace OMA.R_CongruentNumber_Tunnell_odd_R2_H2_R1

/-- The actual quadratic twist has an entire continuation normalized by its Dirichlet series. -/
def H1 : Prop := ∀ n : ℕ, Squarefree n → Odd n →
  let E : WeierstrassCurve ℚ := ⟨0,0,0,-(n:ℚ)^2,0⟩
  ∃ L : ℂ → ℂ, (∀ z, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, 2 < s.re → L s = E.LSeries s

/-- The central value is nonzero and the signed ternary count is 4 modulo 8
on the full prime family p=3 modulo 8. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → p%8=3 →
  let E : WeierstrassCurve ℚ := ⟨0,0,0,-(p:ℚ)^2,0⟩
  ∃ L : ℂ → ℂ, (∀ z, AnalyticAt ℂ L z) ∧
    (∀ s : ℂ, 2 < s.re → L s = E.LSeries s) ∧ L 1 ≠ 0 ∧
    (2*((CongruentNumber.A p).ncard : ℤ) - (CongruentNumber.B p).ncard) % 8 = 4

/-- The remaining central-value zero criterion on the complementary twists.
Our checked eta-theta identity identifies this count difference with twice the Fourier coefficient. -/
def H3 : Prop := ∀ n : ℕ, Squarefree n → Odd n → (n%8=1 ∨ (n%8=3 ∧ ¬n.Prime)) →
  let E : WeierstrassCurve ℚ := ⟨0,0,0,-(n:ℚ)^2,0⟩
  ∀ L : ℂ → ℂ, (∀ z, AnalyticAt ℂ L z) → (∀ s : ℂ, 2 < s.re → L s = E.LSeries s) →
    (L 1 = 0 ↔ (2*((CongruentNumber.A n).ncard : ℤ) - (CongruentNumber.B n).ncard) = 0)

theorem main : H1 → H2 → H3 → OMA.R_CongruentNumber_Tunnell_odd_R2.H2 := by
  intro h₁ h₂ h₃ n hs ho hmod
  let E : WeierstrassCurve ℚ := ⟨0,0,0,-(n:ℚ)^2,0⟩
  let D : ℤ := 2*((CongruentNumber.A n).ncard:ℤ)-(CongruentNumber.B n).ncard
  obtain ⟨L,ha,hL,hcrit⟩ : ∃ L : ℂ→ℂ, (∀ z, AnalyticAt ℂ L z) ∧
      (∀ s : ℂ, 2 < s.re → L s=E.LSeries s) ∧ (L 1=0 ↔ D=0) := by
    by_cases hp : n.Prime ∧ n%8=3
    · obtain ⟨L,ha,hL,hv,hD⟩ := h₂ n hp.1 hp.2
      change D%8=4 at hD
      exact ⟨L,ha,hL,⟨fun h ↦ (hv h).elim,fun h ↦ by omega⟩⟩
    · obtain ⟨L,ha,hL⟩ := h₁ n hs ho
      have hm : n%8=1 ∨ (n%8=3 ∧ ¬n.Prime) := by tauto
      exact ⟨L,ha,hL,h₃ n hs ho hm L ha hL⟩
  refine ⟨L,fun z _ ↦ ha z,fun s hz ↦ hL s hz,?_⟩
  have hcast : (D:ℂ) = 2*((CongruentNumber.A n).ncard:ℂ) - (CongruentNumber.B n).ncard := by
    dsimp [D]; push_cast; rfl
  rw [← hcast]
  by_cases h : D=0
  · exact ⟨1,one_ne_zero,by rw [(hcrit.mpr h), h]; simp⟩
  · have hD : (D:ℂ) ≠ 0 := by exact_mod_cast h
    have hv : L 1 ≠ 0 := mt hcrit.mp h
    exact ⟨L 1/(D:ℂ)^2,div_ne_zero hv (pow_ne_zero _ hD), (div_mul_cancel₀ _ (pow_ne_zero _ hD)).symm⟩

end OMA.R_CongruentNumber_Tunnell_odd_R2_H2_R1
