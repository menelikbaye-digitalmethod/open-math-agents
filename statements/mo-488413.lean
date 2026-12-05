import Mathlib

/-! # Equivalent condition of surjectivity of H²(X,ℂ) → H⁰˒²(X)
Source: https://mathoverflow.net/questions/488413 -/
namespace OMA.S_mo_488413

/-- Degree 1–3 of the de Rham complex `T` and the zeroth Dolbeault column `C`.
`p` takes the (0,k) component, and `s` includes pure (0,2)-forms. -/
structure Forms where
  T₁ : ModuleCat ℂ
  T₂ : ModuleCat ℂ
  T₃ : ModuleCat ℂ
  C₁ : ModuleCat ℂ
  C₂ : ModuleCat ℂ
  C₃ : ModuleCat ℂ
  D₁ : T₁ →ₗ[ℂ] T₂
  D₂ : T₂ →ₗ[ℂ] T₃
  b₁ : C₁ →ₗ[ℂ] C₂
  b₂ : C₂ →ₗ[ℂ] C₃
  p₁ : T₁ →ₗ[ℂ] C₁
  p₂ : T₂ →ₗ[ℂ] C₂
  p₃ : T₃ →ₗ[ℂ] C₃
  sqD : D₂.comp D₁ = 0
  sqb : b₂.comp b₁ = 0
  comm₁ : p₂.comp D₁ = b₁.comp p₁
  comm₂ : p₃.comp D₂ = b₂.comp p₂
  lift₁ : Function.Surjective p₁
  s : C₂ →ₗ[ℂ] T₂
  lift₂ : p₂.comp s = LinearMap.id

namespace Forms
variable (F : Forms)
def Z := LinearMap.ker F.D₂
def W := LinearMap.ker F.b₂
def B := F.D₁.range.comap (F.Z.subtype)
def E := F.b₁.range.comap (F.W.subtype)
def R := F.p₂.ker.map F.D₂
def A := (F.W.map (F.D₂.comp F.s)) ⊔ F.R

def proj : F.Z →ₗ[ℂ] F.W :=
  (F.p₂.comp F.Z.subtype).codRestrict F.W (fun x => by
    change F.b₂ (F.p₂ x) = 0
    have h := LinearMap.congr_fun F.comm₂ (x : F.T₂)
    change F.p₃ (F.D₂ x) = F.b₂ (F.p₂ x) at h
    rw [← h, show F.D₂ x = 0 from x.property, map_zero])

def f : (F.Z ⧸ F.B) →ₗ[ℂ] (F.W ⧸ F.E) :=
  F.B.mapQ F.E F.proj (by
    intro x hx
    change (x : F.T₂) ∈ F.D₁.range at hx
    obtain ⟨y, hy⟩ := hx
    change F.p₂ x ∈ F.b₁.range
    exact ⟨F.p₁ y, by rw [← hy]; exact (LinearMap.congr_fun F.comm₁ y).symm⟩)
end Forms

/-- The obstruction vanishes exactly when the derivative of each closed
(0,2)-form has a primitive of type (2,0)+(1,1). -/
theorem main : ∀ F : Forms,
    ∃ δ : (F.W ⧸ F.E) →ₗ[ℂ] (F.A ⧸ F.R.comap F.A.subtype),
      (∀ x : F.W, δ (Submodule.Quotient.mk x) =
        Submodule.Quotient.mk (⟨F.D₂ (F.s x),
          Submodule.mem_sup_left ⟨x, x.property, rfl⟩⟩ : F.A)) ∧
      Function.Exact F.f δ ∧ Function.Surjective δ ∧
      (Function.Surjective F.f ↔ F.A = F.R) ∧
      (Function.Surjective F.f ↔ ∀ x : F.C₂, F.b₂ x = 0 →
        ∃ y : F.T₂, F.p₂ y = 0 ∧ F.D₂ y = F.D₂ (F.s x)) := by sorry
end OMA.S_mo_488413
