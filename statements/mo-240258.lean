import Mathlib
/-! # Are the quantum groups Cq[SU(1,1)] and Cp[SL₂(ℝ)] isomorphic?
https://mathoverflow.net/questions/240258
-/
namespace OMA.S_mo_240258
structure Entries (A : Type) where
  a : A
  b : A
  c : A
  d : A

def Entries.gens {A : Type} (x : Entries A) : Set A := {x.a, x.b, x.c, x.d}

def Relations {A : Type} [Ring A] [Algebra ℂ A] (q : ℂ) (x : Entries A) : Prop :=
  x.a * x.b = q⁻¹ • (x.b * x.a) ∧ x.a * x.c = q⁻¹ • (x.c * x.a) ∧
  x.b * x.d = q⁻¹ • (x.d * x.b) ∧ x.c * x.d = q⁻¹ • (x.d * x.c) ∧
  x.b * x.c = x.c * x.b ∧ x.a * x.d - q⁻¹ • (x.b * x.c) = 1 ∧
  x.d * x.a - q • (x.b * x.c) = 1

def Presented {A : Type} [Ring A] [Algebra ℂ A] (q : ℂ) (x : Entries A) : Prop :=
  Relations q x ∧ Algebra.adjoin ℂ x.gens = ⊤ ∧
  ∀ (B : Type) [Ring B] [Algebra ℂ B] (y : Entries B), Relations q y →
    ∃ f : A →ₐ[ℂ] B, f x.a = y.a ∧ f x.b = y.b ∧ f x.c = y.c ∧ f x.d = y.d

theorem main : ∀ (q : ℝ) (p : ℂ), q ≠ 0 → q ≠ 1 → ‖p‖ = 1 →
  ∀ (A B : Type) [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]
    (x : Entries A) (y : Entries B), Presented (q : ℂ) x → Presented p y →
    star x.a = x.d → star x.b = (q : ℂ)⁻¹ • x.c → star x.c = (q : ℂ) • x.b → star x.d = x.a →
    star y.a = y.a → star y.b = p⁻¹ • y.b → star y.c = p • y.c → star y.d = y.d →
    ¬ Nonempty (A ≃⋆ₐ[ℂ] B) := by sorry
end OMA.S_mo_240258
