import Mathlib
/-! # What is the index of a given DAE system of equations?
https://mathoverflow.net/questions/251929

Regular smooth case. Write J(t)=φ_q(q(t)). The differentiated constraint
array through order k contains the first k+1 entries below. The differential
equations and their differentiated forms have already been substituted, so
only the trial multiplier derivative r remains free for a fixed state (w,p,m).
-/
namespace OMA.S_mo_251929
open Matrix
abbrev V := Fin 3 → ℝ
abbrev U := Fin 2 → ℝ
abbrev Mass := Matrix (Fin 3) (Fin 3) ℝ
abbrev Jac := Matrix (Fin 2) (Fin 3) ℝ
noncomputable def F (M A : Mass) (J J₁ J₂ : Jac) (w p : V) : U :=
 (J * M⁻¹ * J.transpose)⁻¹ *ᵥ (-(J₂ *ᵥ w + (2:ℝ) • (J₁ *ᵥ (M⁻¹ *ᵥ p)) + J *ᵥ (M⁻¹ *ᵥ (A *ᵥ w))))
noncomputable def ArrayOK (k : ℕ) (M A A₁ : Mass) (J J₁ J₂ J₃ : Jac) (w p : V) (m r : U) : Prop :=
 let v := M⁻¹ *ᵥ p
 let a := M⁻¹ *ᵥ (A *ᵥ w + J.transpose *ᵥ m)
 let b := M⁻¹ *ᵥ (A₁ *ᵥ w + A *ᵥ v + J₁.transpose *ᵥ m + J.transpose *ᵥ r)
 J *ᵥ w = 0 ∧ (1 ≤ k → J₁ *ᵥ w + J *ᵥ v = 0) ∧
 (2 ≤ k → J₂ *ᵥ w + (2:ℝ) • (J₁ *ᵥ v) + J *ᵥ a = 0) ∧
 (3 ≤ k → J₃ *ᵥ w + (3:ℝ) • (J₂ *ᵥ v) + (3:ℝ) • (J₁ *ᵥ a) + J *ᵥ b = 0)

theorem main : ∀ (M : Mass) (A A₁ : ℝ → Mass) (J J₁ J₂ J₃ : ℝ → Jac)
    (w p : ℝ → V) (m : ℝ → U),
 IsUnit M.det → (∀ t, IsUnit (J t * M⁻¹ * (J t).transpose).det) →
 (∀ t i j, HasDerivAt (fun s => A s i j) (A₁ t i j) t) →
 (∀ t i j, HasDerivAt (fun s => J s i j) (J₁ t i j) t) →
 (∀ t i j, HasDerivAt (fun s => J₁ s i j) (J₂ t i j) t) →
 (∀ t i j, HasDerivAt (fun s => J₂ s i j) (J₃ t i j) t) →
 (∀ t, HasDerivAt w (M⁻¹ *ᵥ p t) t) →
 (∀ t, HasDerivAt p (A t *ᵥ w t + (J t).transpose *ᵥ m t) t) →
 Differentiable ℝ m → w 0 = 0 → p 0 = ![1,0,0] →
 ((∀ t, J t *ᵥ w t = 0) ↔ J 0 *ᵥ (M⁻¹ *ᵥ ![1,0,0]) = 0 ∧
      ∀ t, m t = F M (A t) (J t) (J₁ t) (J₂ t) (w t) (p t)) ∧
 (∀ t, M *ᵥ (M⁻¹ *ᵥ p t) = p t) ∧
 ((∀ t, J t *ᵥ w t = 0) → ∀ t (k : ℕ), k ≤ 3 →
   let ok := ArrayOK k M (A t) (A₁ t) (J t) (J₁ t) (J₂ t) (J₃ t) (w t) (p t) (m t)
   ok (deriv m t) ∧ ((∃! r, ok r) ↔ k = 3)) := by sorry
end OMA.S_mo_251929
