import Mathlib

/-!
# Compatibility of isomorphisms of Gelfand triples

Source: https://mathoverflow.net/questions/184345

When the upper inclusion square commutes, the lower square commutes and the
canonical dual pairing is preserved exactly when the Hilbert-space equivalence
preserves inner products and the dual equivalence is the transpose of the
primal one. Even both inclusion squares alone are insufficient, as witnessed
by two copies of the real line.
-/

open scoped InnerProductSpace

namespace OMA.S_mo_184345

noncomputable section

abbrev Dual (𝕜 V : Type*) [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] :=
  V →L[𝕜] 𝕜

def canonical {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (j : V →L[𝕜] H) (h : H) : Dual 𝕜 V :=
  (innerSL 𝕜 h).comp j

def upperSquare {𝕜 V₁ V₂ H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V₁] [NormedSpace 𝕜 V₁] [NormedAddCommGroup V₂] [NormedSpace 𝕜 V₂]
    [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁] [NormedAddCommGroup H₂] [NormedSpace 𝕜 H₂]
    (j₁ : V₁ →L[𝕜] H₁) (j₂ : V₂ →L[𝕜] H₂) (e : V₁ ≃L[𝕜] V₂) (p : H₁ ≃L[𝕜] H₂) : Prop :=
  ∀ v, p (j₁ v) = j₂ (e v)

def lowerSquare {𝕜 V₁ V₂ H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V₁] [NormedSpace 𝕜 V₁] [NormedAddCommGroup V₂] [NormedSpace 𝕜 V₂]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
    (j₁ : V₁ →L[𝕜] H₁) (j₂ : V₂ →L[𝕜] H₂) (p : H₁ ≃L[𝕜] H₂)
    (d : Dual 𝕜 V₂ ≃L[𝕜] Dual 𝕜 V₁) : Prop :=
  ∀ h, d (canonical j₂ (p h)) = canonical j₁ h

def preservesPairing {𝕜 V₁ V₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V₁] [NormedSpace 𝕜 V₁] [NormedAddCommGroup V₂] [NormedSpace 𝕜 V₂]
    (e : V₁ ≃L[𝕜] V₂) (d : Dual 𝕜 V₂ ≃L[𝕜] Dual 𝕜 V₁) : Prop :=
  ∀ φ v, d φ v = φ (e v)

def realInclusion : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ

theorem main :
    (∀ (𝕜 V₁ V₂ H₁ H₂ : Type*) [RCLike 𝕜]
      [NormedAddCommGroup V₁] [NormedSpace 𝕜 V₁] [NormedAddCommGroup V₂] [NormedSpace 𝕜 V₂]
      [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
      [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
      (j₁ : V₁ →L[𝕜] H₁) (j₂ : V₂ →L[𝕜] H₂) (e : V₁ ≃L[𝕜] V₂) (p : H₁ ≃L[𝕜] H₂)
      (d : Dual 𝕜 V₂ ≃L[𝕜] Dual 𝕜 V₁),
      DenseRange j₁ → upperSquare j₁ j₂ e p →
        (lowerSquare j₁ j₂ p d ∧ preservesPairing e d ↔
          (∀ x y, ⟪p x, p y⟫_𝕜 = ⟪x, y⟫_𝕜) ∧
          ∀ φ, d φ = φ.comp (e : V₁ →L[𝕜] V₂))) ∧
    (∃ (e p : ℝ ≃L[ℝ] ℝ) (d : Dual ℝ ℝ ≃L[ℝ] Dual ℝ ℝ),
      upperSquare realInclusion realInclusion e p ∧
      lowerSquare realInclusion realInclusion p d ∧ ¬preservesPairing e d) := by
  sorry

end
end OMA.S_mo_184345
