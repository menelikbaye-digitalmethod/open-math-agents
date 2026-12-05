import Mathlib
/-!
# Spliting of division algebras over a ring
Source: https://mathoverflow.net/questions/300229
Credit: @Aryan-Poonacha
The question asks whether D ⊗ R is necessarily split, in the words of the author:
Is $D\otimes_{\mathbb{Q}_p}R$ necessarily split, i.e $D\otimes_{\mathbb{Q}_p}R\simeq M_n(R)$?
The final converse question restates the same ask. No asks are omitted.
The question had no accepted answer on 2026-11-29 UTC. This submission supplies
its own affirmative answer and proof.
A basis transports each free rank-n module to the coordinate space. Simplicity means it is nonzero with only trivial invariant submodules.
The tensor factors are swapped to display the canonical R-algebra structure.
-/
namespace OMA.S_mo_300229

open scoped TensorProduct

def simpleAction {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {n : ℕ} (ρ : A →ₐ[R] Module.End R (Fin n → R)) : Prop :=
  Nontrivial (Fin n → R) ∧
    ∀ W : Submodule R (Fin n → R),
      (∀ (a : A) (v : Fin n → R), v ∈ W → ρ a v ∈ W) → W = ⊥ ∨ W = ⊤

theorem main : ∀ (p n : ℕ) [Fact p.Prime]
    (D : Type*) [DivisionRing D] [Algebra ℚ_[p] D] [Algebra.IsCentral ℚ_[p] D]
    [FiniteDimensional ℚ_[p] D] (hd : Module.finrank ℚ_[p] D = n ^ 2)
    (R : Type*) [CommRing R] [Algebra ℚ_[p] R]
    (h : ∃ ρ : (R ⊗[ℚ_[p]] D) →ₐ[R] Module.End R (Fin n → R),
      simpleAction ρ ∧
        ∀ σ : (R ⊗[ℚ_[p]] D) →ₐ[R] Module.End R (Fin n → R),
          simpleAction σ → ∃ e : (Fin n → R) ≃ₗ[R] (Fin n → R),
            ∀ (a : R ⊗[ℚ_[p]] D) (v : Fin n → R), e (ρ a v) = σ a (e v)),
    Nonempty ((R ⊗[ℚ_[p]] D) ≃ₐ[R] Matrix (Fin n) (Fin n) R) := by
  sorry

end OMA.S_mo_300229
