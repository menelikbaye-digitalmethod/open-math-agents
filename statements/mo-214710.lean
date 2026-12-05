import Mathlib

namespace OMA.S_mo_214710

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}

abbrev Word (n : ℕ) := Fin n → Fin n

noncomputable def relations (ρ : Equiv.Perm (Fin n) →* (M ≃ₗ[K] M)) :
    Submodule K (Word n →₀ M) :=
  Submodule.span K {z | ∃ (w : Word n) (g : Equiv.Perm (Fin n)) (a : M),
    z = Finsupp.single (w ∘ g) a - Finsupp.single w (ρ g a)}

abbrev SchurDegree (ρ : Equiv.Perm (Fin n) →* (M ≃ₗ[K] M)) :=
  (Word n →₀ M) ⧸ relations ρ

noncomputable def term (ρ : Equiv.Perm (Fin n) →* (M ≃ₗ[K] M))
    (w : Word n) : M →ₗ[K] SchurDegree ρ :=
  (relations ρ).mkQ.comp (Finsupp.lsingle w)

noncomputable def multilinearPart (ρ : Equiv.Perm (Fin n) →* (M ≃ₗ[K] M)) :
    Submodule K (SchurDegree ρ) :=
  Submodule.span K {z | ∃ (g : Equiv.Perm (Fin n)) (a : M), z = term ρ g a}

theorem main : ∀ (n : ℕ) (K M : Type*) [Field K] [AddCommGroup M] [Module K M]
    (ρ : Equiv.Perm (Fin n) →* (M ≃ₗ[K] M)),
    ∃ e : M →ₗ[K] SchurDegree ρ, Function.Injective e ∧
      LinearMap.range e = multilinearPart ρ ∧
      ∀ (g : Equiv.Perm (Fin n)) (a : M), e (ρ g a) = term ρ g a := by
  sorry

end OMA.S_mo_214710
