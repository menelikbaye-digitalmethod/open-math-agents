import Mathlib

/-!
# Correspondence between invariant forms and Lie groups
Source: https://mathoverflow.net/questions/5934

The pointwise-stabilizer correspondence is a polarity: the double polar is the
largest subgroup with the same invariant forms, and dually the largest family
of forms with the same stabilizer. This formalizes the general algebraic
correspondence for homogeneous alternating forms in every finite dimension.
-/
namespace OMA.S_mo_5934
abbrev V (n : ℕ) := Fin n → ℝ
abbrev LinAut (n : ℕ) := V n ≃ₗ[ℝ] V n
abbrev Form (n : ℕ) := Σ k : ℕ, V n [⋀^Fin k]→ₗ[ℝ] ℝ

def fixes {n : ℕ} (g : LinAut n) (f : Form n) : Prop :=
  ∀ v : Fin f.1 → V n, f.2 (fun i => g (v i)) = f.2 v

def invForms {n : ℕ} (S : Set (LinAut n)) : Set (Form n) := {f | ∀ g ∈ S, fixes g f}

def stab {n : ℕ} (F : Set (Form n)) : Subgroup (LinAut n) where
  carrier := {g | ∀ f ∈ F, fixes g f}
  one_mem' := by intro f hf v; rfl
  mul_mem' := by
    intro a b ha hb f hf v
    exact (ha f hf (fun i => b (v i))).trans (hb f hf v)
  inv_mem' := by
    intro a ha f hf v
    simpa using (ha f hf (fun i => a.symm (v i))).symm

theorem main :
    ∀ (n : ℕ) (S : Set (LinAut n)) (F : Set (Form n)),
      (S ⊆ stab F ↔ F ⊆ invForms S) ∧
      invForms (Subgroup.closure S : Set (LinAut n)) = invForms S ∧
      IsGreatest {H : Subgroup (LinAut n) | invForms H = invForms S} (stab (invForms S)) ∧
      IsGreatest {E : Set (Form n) | stab E = stab F} (invForms (stab F)) := by sorry
end OMA.S_mo_5934
