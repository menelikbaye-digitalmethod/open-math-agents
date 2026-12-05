import Mathlib

/-!
# Maximal subgroups of infinite index in ascending HNN extensions of free groups

Source: https://mathoverflow.net/questions/513352
Credit: Sudharsan Rajendiran

Question: does every ascending HNN extension of a finite rank non-abelian free group have a
maximal subgroup of infinite index? The asker lists results in the literature that support a
positive answer (hyperbolic case via acylindrical hyperbolicity, large case, BS(1,n) case);
we state this positive answer.

Formalization conventions:
* The free group of rank n ≥ 2 is FreeGroup (Fin n).
* An ascending HNN extension is given by an injective endomorphism φ of F = FreeGroup (Fin n):
  it is G = ⟨F, t | t x t⁻¹ = φ(x)⟩, i.e. Mathlib's HNNExtension F ⊤ φ(F) e, where
  e : ⊤ ≃* φ(F) is x ↦ φ(x).
* A maximal subgroup is a coatom in the lattice of subgroups (a proper subgroup contained in no
  other proper subgroup); infinite index means Subgroup.index = 0.
-/

namespace OMA.S_mo_513352

/-- The isomorphism ⊤ ≃* φ(F) induced by an injective endomorphism φ. -/
noncomputable def ascIso {n : ℕ} (φ : FreeGroup (Fin n) →* FreeGroup (Fin n))
    (hφ : Function.Injective φ) :
    (⊤ : Subgroup (FreeGroup (Fin n))) ≃* φ.range :=
  Subgroup.topEquiv.trans (MonoidHom.ofInjective hφ)

/-- The ascending HNN extension of FreeGroup (Fin n) along the injective endomorphism φ. -/
abbrev AscHNN {n : ℕ} (φ : FreeGroup (Fin n) →* FreeGroup (Fin n))
    (hφ : Function.Injective φ) : Type :=
  HNNExtension (FreeGroup (Fin n)) ⊤ φ.range (ascIso φ hφ)

theorem main :
    ∀ (n : ℕ), 2 ≤ n →
      ∀ (φ : FreeGroup (Fin n) →* FreeGroup (Fin n)) (hφ : Function.Injective φ),
        ∃ M : Subgroup (AscHNN φ hφ), IsCoatom M ∧ M.index = 0 := by
  sorry

end OMA.S_mo_513352
