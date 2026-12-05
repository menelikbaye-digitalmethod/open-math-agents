import Mathlib
/-! # Highest weight spaces in arbitrary representations?
https://mathoverflow.stackexchange.com/questions/178716 -/
namespace OMA.S_mo_178716
variable {G W V U : Type*} [Group G] [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
def Hom (r : Representation ℂ G V) (s : Representation ℂ G U) := {f : V →ₗ[ℂ] U // ∀ g x, f (r g x) = s g (f x)}
def hw (r : Representation ℂ G W) (s : Representation ℂ G V) (w : W) : Submodule ℂ V where
  carrier := {x | ∃ f : Hom r s, f.val w = x}
  zero_mem' := ⟨⟨0, by simp⟩, rfl⟩
  add_mem' := by rintro _ _ ⟨f,rfl⟩ ⟨h,rfl⟩; exact ⟨⟨f.val+h.val, by simp [f.property,h.property]⟩,rfl⟩
  smul_mem' := by rintro c _ ⟨f,rfl⟩; exact ⟨⟨c • f.val, by simp [f.property]⟩,rfl⟩
def Copies (r : Representation ℂ G W) (s : Representation ℂ G V) (n : ℕ) := ∃ e : V ≃ₗ[ℂ] (Fin n → W), ∀ g x i, e (s g x) i = r g (e x i)
theorem main : ∀ (G W V U : Type*) [Group G] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U] (r : Representation ℂ G W) (s : Representation ℂ G V) (t : Representation ℂ G U) (w : W), w ≠ 0 → (∀ P : Submodule ℂ W, (∀ g x, x ∈ P → r g x ∈ P) → P = ⊥ ∨ P = ⊤) → ∀ n m, Copies r s n → Copies r t m → Module.finrank ℂ (hw r s w) = n ∧ ∀ L : hw r s w →ₗ[ℂ] hw r t w, ∃! f : Hom s t, ∀ x : hw r s w, f.val x = L x := by sorry
end OMA.S_mo_178716
