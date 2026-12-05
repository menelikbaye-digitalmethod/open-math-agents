import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Time changes and switching functions for control-affine Bolza problems

Source: https://mathoverflow.net/questions/323076

For scalar controls in [0,1] and positive running costs at the two
endpoints, a change to accumulated-cost time preserves control affinity
after an increasing fractional change of the control. The endpoints
are preserved. For the related direct Bolza Hamiltonian construction,
see Section 2.3 of Agrachev, Stefani and Zezza, “Strong Optimality for
a Bang-Bang Trajectory”, https://people.sissa.it/~agrachev/agrachev_files/bang-bang.pdf.

For an alternative direct check, add a cost coordinate. The lifted
bracket includes the antisymmetric directional derivatives of the
running costs. Pairing a test field with a costate gives the Lie-bracket
derivative formula. If the next brackets close with a positive
coefficient on the switching function, and the function and its first
derivative cannot vanish together, the switching function has at most
one zero. The pointwise maximum condition then gives a one-switch
criterion for extremals satisfying these derivative hypotheses.
-/

namespace OMA.S_mo_323076

open Set

def cost (c₀ c₁ u : ℝ) : ℝ := (1-u)*c₀+u*c₁

noncomputable def recontrol (c₀ c₁ u : ℝ) : ℝ := u*c₁/cost c₀ c₁ u

def blend {E : Type*} [Add E] [SMul ℝ E] (F₀ F₁ : E) (u : ℝ) : E :=
  (1-u) • F₀ + u • F₁

def bracket {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D₀ D₁ : E →L[ℝ] E) (F₀ F₁ : E) : E :=
  D₁ F₀ - D₀ F₁

def lifted {E : Type*} (F : E → E) (L : E → ℝ) (z : E × ℝ) : E × ℝ :=
  (F z.1, L z.1)

def liftDerivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : E →L[ℝ] E) (dL : E →L[ℝ] ℝ) : (E × ℝ) →L[ℝ] E × ℝ :=
  (D.prod dL).comp (ContinuousLinearMap.fst ℝ E ℝ)

theorem main :
    (∀ c₀ c₁ : ℝ, 0 < c₀ → 0 < c₁ →
      StrictMonoOn (recontrol c₀ c₁) (Icc 0 1) ∧
      recontrol c₀ c₁ 0 = 0 ∧ recontrol c₀ c₁ 1 = 1 ∧
      ∀ u ∈ Icc 0 1, 0 < cost c₀ c₁ u ∧ recontrol c₀ c₁ u ∈ Icc 0 1 ∧
        recontrol c₁ c₀ (recontrol c₀ c₁ u) = u) ∧
    (∀ {E : Type*} [AddCommGroup E] [Module ℝ E] (F₀ F₁ : E) (c₀ c₁ u : ℝ),
      0 < c₀ → 0 < c₁ → u ∈ Icc 0 1 →
      (cost c₀ c₁ u)⁻¹ • blend F₀ F₁ u =
        blend (c₀⁻¹ • F₀) (c₁⁻¹ • F₁) (recontrol c₀ c₁ u)) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (x : ℝ → E) (τ t : ℝ → ℝ) (s d c₀ c₁ u : ℝ) (F₀ F₁ : E),
      0 < c₀ → 0 < c₁ → u ∈ Icc 0 1 →
      Function.LeftInverse τ t → HasDerivAt t d s →
      HasDerivAt τ (cost c₀ c₁ u) (t s) →
      HasDerivAt x (blend F₀ F₁ u) (t s) →
      HasDerivAt (x ∘ t) (blend (c₀⁻¹ • F₀) (c₁⁻¹ • F₁) (recontrol c₀ c₁ u)) s) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (F₀ F₁ : E → E) (L₀ L₁ : E → ℝ) (z : E × ℝ)
      (D₀ D₁ : E →L[ℝ] E) (dL₀ dL₁ : E →L[ℝ] ℝ),
      HasFDerivAt F₀ D₀ z.1 → HasFDerivAt F₁ D₁ z.1 →
      HasFDerivAt L₀ dL₀ z.1 → HasFDerivAt L₁ dL₁ z.1 →
      HasFDerivAt (lifted F₀ L₀) (liftDerivative D₀ dL₀) z ∧
      HasFDerivAt (lifted F₁ L₁) (liftDerivative D₁ dL₁) z ∧
      bracket (liftDerivative D₀ dL₀) (liftDerivative D₁ dL₁)
        (lifted F₀ L₀ z) (lifted F₁ L₁ z) =
        (bracket D₀ D₁ (F₀ z.1) (F₁ z.1), dL₁ (F₀ z.1)-dL₀ (F₁ z.1))) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (x : ℝ → E) (p : ℝ → E →L[ℝ] ℝ) (F₀ F₁ G : E → E)
      (D₀ D₁ DG : E →L[ℝ] E) (p' : E →L[ℝ] ℝ) (u t : ℝ),
      HasDerivAt x (F₀ (x t)+u • F₁ (x t)) t →
      HasDerivAt p p' t → HasFDerivAt G DG (x t) →
      (∀ h, p' h = -(p t (D₀ h+u • D₁ h))) →
      HasDerivAt (fun s => p s (G (x s)))
        (p t (bracket D₀ DG (F₀ (x t)) (G (x t)) +
          u • bracket D₁ DG (F₁ (x t)) (G (x t)))) t) ∧
    (∀ (a b : ℝ) (Φ A B : ℝ → ℝ),
      ContinuousOn Φ (Icc a b) →
      (∀ t ∈ Ioo a b, DifferentiableAt ℝ Φ t) →
      (∀ t ∈ Ioo a b, 0 < A t ∧
        deriv (deriv Φ) t = A t*Φ t+B t*deriv Φ t) →
      (∀ t ∈ Ioo a b, Φ t = 0 → deriv Φ t ≠ 0) →
      ∀ s t, s ∈ Icc a b → t ∈ Icc a b → Φ s = 0 → Φ t = 0 → s = t) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (a b : ℝ) (x : ℝ → E) (p : ℝ → E →L[ℝ] ℝ) (F₀ F₁ G : E → E)
      (D₀ D₁ DG : ℝ → E →L[ℝ] E) (dp : ℝ → E →L[ℝ] ℝ) (u A B : ℝ → ℝ),
      ContinuousOn (fun t => p t (F₁ (x t))) (Icc a b) →
      (∀ t ∈ Ioo a b,
        HasDerivAt x (F₀ (x t)+u t • F₁ (x t)) t ∧ HasDerivAt p (dp t) t ∧
        HasFDerivAt F₁ (D₁ t) (x t) ∧ HasFDerivAt G (DG t) (x t) ∧
        (∀ h, dp t h = -(p t (D₀ t h+u t • D₁ t h)))) →
      (∀ t ∈ Ioo a b, G (x t) = bracket (D₀ t) (D₁ t) (F₀ (x t)) (F₁ (x t))) →
      (∀ t ∈ Ioo a b, 0 < A t ∧
        bracket (D₀ t) (DG t) (F₀ (x t)) (G (x t)) +
          u t • bracket (D₁ t) (DG t) (F₁ (x t)) (G (x t)) =
          A t • F₁ (x t) + B t • G (x t)) →
      (∀ t ∈ Ioo a b, p t (F₁ (x t)) = 0 → p t (G (x t)) ≠ 0) →
      ∀ s t, s ∈ Icc a b → t ∈ Icc a b → p s (F₁ (x s)) = 0 → p t (F₁ (x t)) = 0 → s = t) ∧
    (∀ (H Φ u : ℝ), u ∈ Icc 0 1 →
      (∀ w ∈ Icc 0 1, H+Φ*w ≤ H+Φ*u) →
      (0 < Φ → u = 1) ∧ (Φ < 0 → u = 0)) := by
  sorry

end OMA.S_mo_323076
