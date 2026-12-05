import Mathlib

namespace OMA.S_mo_281963

variable {Γ U F : Type*} [Group Γ] [TopologicalSpace U] [TopologicalSpace F]

def orbit {X : Type*} [TopologicalSpace X] (a : Γ →* X ≃ₜ X) : Setoid X where
  r x y := ∃ g : Γ, a g x = y
  iseqv := by
    refine ⟨fun x => ⟨1, by simp⟩, ?_, ?_⟩
    · rintro x y ⟨g, rfl⟩
      exact ⟨g⁻¹, by simp [← Homeomorph.mul_apply]⟩
    · rintro x y z ⟨g, rfl⟩ ⟨h, rfl⟩
      exact ⟨h * g, by simp [Homeomorph.mul_apply]⟩

def diagonal (a : Γ →* U ≃ₜ U) (ρ : Γ →* F ≃ₜ F) :
    Γ →* (U × F) ≃ₜ (U × F) where
  toFun g := (a g).prodCongr (ρ g)
  map_one' := by ext x <;> simp
  map_mul' g h := by ext x <;> simp [Homeomorph.mul_apply]

abbrev Base (a : Γ →* U ≃ₜ U) := Quotient (orbit a)

abbrev Bundle (a : Γ →* U ≃ₜ U) (ρ : Γ →* F ≃ₜ F) :=
  Quotient (orbit (diagonal a ρ))

def baseMk (a : Γ →* U ≃ₜ U) (u : U) : Base a :=
  Quotient.mk (orbit a) u

def bundleMk (a : Γ →* U ≃ₜ U) (ρ : Γ →* F ≃ₜ F) (x : U × F) : Bundle a ρ :=
  Quotient.mk (orbit (diagonal a ρ)) x

def baseOf (a : Γ →* U ≃ₜ U) (ρ : Γ →* F ≃ₜ F) : Bundle a ρ → Base a :=
  @Quotient.lift _ _ (orbit (diagonal a ρ)) (fun x => baseMk a x.1) (by
    rintro x y ⟨g, rfl⟩
    exact @Quotient.sound _ (orbit a) _ _ ⟨g, rfl⟩)

/-- Each point has an open neighborhood disjoint from all its nonidentity translates. -/
def LocalDeck (a : Γ →* U ≃ₜ U) : Prop :=
  ∀ u : U, ∃ V : Set U, IsOpen V ∧ u ∈ V ∧
    ∀ (v : U) (g : Γ), v ∈ V → a g v ∈ V → g = 1

variable {T : Type*} [TopologicalSpace T]

def FiberFamily (a : Γ →* U ≃ₜ U) (ρ σ : Γ →* F ≃ₜ F)
    (f : Bundle a ρ × T → Bundle a σ) : Prop :=
  Continuous f ∧ ∀ e t, baseOf a σ (f (e, t)) = baseOf a ρ e

def DeckFamily (a : Γ →* U ≃ₜ U) (ρ σ : Γ →* F ≃ₜ F)
    (h : (U × F) × T → U × F) : Prop :=
  Continuous h ∧ (∀ x t, (h (x, t)).1 = x.1) ∧
    ∀ g x t, h (diagonal a ρ g x, t) = diagonal a σ g (h (x, t))

def Descends (a : Γ →* U ≃ₜ U) (ρ σ : Γ →* F ≃ₜ F)
    (h : (U × F) × T → U × F) (f : Bundle a ρ × T → Bundle a σ) : Prop :=
  ∀ x t, bundleMk a σ (h (x, t)) = f (bundleMk a ρ x, t)

theorem main : ∀ {Γ U F T : Type*} [Group Γ] [TopologicalSpace U]
    [TopologicalSpace F] [TopologicalSpace T] (a : Γ →* U ≃ₜ U)
    (ρ σ : Γ →* F ≃ₜ F), LocalDeck a →
    (∀ f : Bundle a ρ × T → Bundle a σ, FiberFamily a ρ σ f →
      ∃! h : (U × F) × T → U × F, DeckFamily a ρ σ h ∧ Descends a ρ σ h f) ∧
    (∀ h : (U × F) × T → U × F, DeckFamily a ρ σ h →
      ∃! f : Bundle a ρ × T → Bundle a σ, FiberFamily a ρ σ f ∧ Descends a ρ σ h f) := by
  sorry

end OMA.S_mo_281963
