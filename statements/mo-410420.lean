import Mathlib

/-! # More rigorous presentations of Martin-Löf type theory?
https://mathoverflow.net/questions/410420

An interpretation of contextual judgments by families and sections. The two
variables in the branch premise extend Γ; they are not terms required in Γ.
-/
namespace OMA.S_mo_410420
universe u v w z

abbrev Ext (Γ : Type u) (A : Γ → Type v) := Sigma A
abbrev Tm {Γ : Type u} (A : Γ → Type v) := (γ : Γ) → A γ

def SumTy {Γ : Type u} (A : Γ → Type v) (B : Ext Γ A → Type w) (γ : Γ) :=
  (x : A γ) × B ⟨γ,x⟩

def pack {Γ : Type u} {A : Γ → Type v} {B : Ext Γ A → Type w} (p : Ext (Ext Γ A) B) : Ext Γ (SumTy A B) :=
  ⟨p.1.1, ⟨p.1.2, p.2⟩⟩

/-- The branch judgment in Γ,x:A,y:B is equivalent to the explicit iterated
Π judgment in Γ. The elimination judgment, for *any* scrutinee term (also
after a substitution σ into Γ), is determined uniquely by the branch on
pairs. Taking σ to be the identity gives the rule in the original context. -/
theorem main :
  ∀ (Γ : Type u) (A : Γ → Type v)
    (B : Ext Γ A → Type w)
    (C : Ext Γ (SumTy A B) → Type z),
    ∃ curryBranch : Tm (C ∘ pack) ≃ Tm (fun γ => (x : A γ) → (y : B ⟨γ,x⟩) → C ⟨γ,⟨x,y⟩⟩),
    (∀ d γ x y, curryBranch d γ x y = d ⟨⟨γ,x⟩,y⟩) ∧
    ∀ d : Tm (C ∘ pack), ∃! elim : ∀ (Δ : Type u) (σ : Δ → Γ)
      (c : Tm (SumTy A B ∘ σ)), Tm (fun δ => C ⟨σ δ,c δ⟩),
      ∀ (Δ : Type u) (σ : Δ → Γ) (a : Tm (A ∘ σ)) (b : Tm (fun δ => B ⟨σ δ,a δ⟩)) δ,
        elim Δ σ (fun i => ⟨a i,b i⟩) δ = curryBranch d (σ δ) (a δ) (b δ) := by
  sorry
end OMA.S_mo_410420
