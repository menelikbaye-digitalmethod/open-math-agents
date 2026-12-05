import Mathlib

/-!
# Nonabelian first cohomology and continuous sections

Source: https://mathoverflow.net/questions/250188

The continuous cocycles and continuous sections are defined for arbitrary
topological groups. A section of the split extension has second coordinate
equal to the identity map on `G`, so its continuity for the product topology
is exactly continuity of its first coordinate. The equivalence therefore
applies to discrete coefficients and profinite coefficients without a
finiteness assumption.
-/

namespace OMA.S_mo_250188

variable {A G : Type*} [Group A] [Group G] [TopologicalSpace A] [TopologicalSpace G]

def Cocycles (φ : G →* MulAut A) :=
  {f : G → A // Continuous f ∧ ∀ g h, f (g*h) = f g * φ g (f h)}

def Sections (φ : G →* MulAut A) :=
  {s : G →* A ⋊[φ] G // (∀ g, (s g).right = g) ∧ Continuous (fun g => (s g).left)}

def CocycleRelated (φ : G →* MulAut A) (f h : Cocycles φ) : Prop :=
  ∃ a : A, ∀ g, h.val g = a * f.val g * φ g a⁻¹

def SectionRelated (φ : G →* MulAut A) (s t : Sections φ) : Prop :=
  ∃ a : A, ∀ g, t.val g = SemidirectProduct.inl a * s.val g * (SemidirectProduct.inl a)⁻¹

def trivialCocycle (φ : G →* MulAut A) : Cocycles φ :=
  ⟨fun _ => 1, continuous_const, by simp⟩

def standardSection (φ : G →* MulAut A) : Sections φ :=
  ⟨SemidirectProduct.inr, fun _ => rfl, continuous_const⟩

theorem main : ∀ (A G : Type*) [Group A] [Group G] [TopologicalSpace A] [TopologicalSpace G]
    (φ : G →* MulAut A),
    ∃ e : Quot (CocycleRelated φ) ≃ Quot (SectionRelated φ),
      e (Quot.mk _ (trivialCocycle φ)) = Quot.mk _ (standardSection φ) ∧
      ∀ f s, (∀ g, (s.val g).left = f.val g) → e (Quot.mk _ f) = Quot.mk _ s := by
  sorry

end OMA.S_mo_250188
