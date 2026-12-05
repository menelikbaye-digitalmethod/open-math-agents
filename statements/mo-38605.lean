import Mathlib

namespace OMA.S_mo_38605

def Stable {k G A : Type*} [Group G] [Field k] [AddCommGroup A] [Module k A]
    (ρ : Representation k G A) (J : Submodule k A) : Prop :=
  ∀ g : G, ∀ a : A, a ∈ J → ρ g a ∈ J

def Invariants {k G A : Type*} [Group G] [Field k] [AddCommGroup A] [Module k A]
    (ρ : Representation k G A) : Submodule k A where
  carrier := {a | ∀ g : G, ρ g a = a}
  zero_mem' := by intro g; simp
  add_mem' := by intro a b ha hb g; simp [map_add, ha g, hb g]
  smul_mem' := by intro c a ha g; simp [map_smul, ha g]

def JInvariants {k G A : Type*} [Group G] [Field k] [AddCommGroup A] [Module k A]
    (ρ : Representation k G A) (J : Submodule k A) : Submodule k (Invariants ρ) where
  carrier := {x | (x : A) ∈ J}
  zero_mem' := by simpa using J.zero_mem
  add_mem' := by intro x y hx hy; simpa using J.add_mem hx hy
  smul_mem' := by intro c x hx; simpa using J.smul_mem c hx

def InvariantsQuotient {k G A : Type*} [Group G] [Field k] [AddCommGroup A] [Module k A]
    (ρ : Representation k G A) (J : Submodule k A) (hJ : Stable ρ J) :
    Submodule k (A ⧸ J) where
  carrier :=
    {x | ∀ g : G,
      Submodule.mapQ J J (ρ g) (fun a ha => hJ g a ha) x = x}
  zero_mem' := by intro g; simp
  add_mem' := by intro x y hx hy g; rw [map_add, hx g, hy g]
  smul_mem' := by intro c x hx g; rw [map_smul, hx g]

theorem main :
    ∀ (k : Type*) [Field k]
    (G : Type*) [Group G]
    (A : Type*) [AddCommGroup A] [Module k A]
    (ρ : Representation k G A)
    (J C : Submodule k A)
    (hJ : Stable ρ J) (hC : Stable ρ C)
    (hsup : J ⊔ C = ⊤) (hinf : J ⊓ C = ⊥),
    Nonempty ((Invariants ρ ⧸ JInvariants ρ J) ≃ₗ[k]
      InvariantsQuotient ρ J hJ) := by
  sorry

end OMA.S_mo_38605
