import Mathlib

/-!
# Trace of the chiral matrix of a subspace

Source: https://mathoverflow.net/questions/261315
Credit: @Aryan-Poonacha

Use an orthonormal basis of the complex quadratic space extending an
orthonormal basis of the nondegenerate subspace. In these coordinates a
Clifford representation is precisely a family of generator actions E with
square one and pairwise anticommutation. It is irreducible exactly when its
only subspaces invariant under all these generators are zero and the whole
space. The list l specifies the ordered basis of the subspace. The power of
i is kept explicit, since either sign can normalize the square to one.
-/

namespace OMA.S_mo_261315

open Module

theorem main :
    ∀ (n : ℕ) (S : Type) [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S] [Nontrivial S]
      (E : Fin n → Module.End ℂ S),
      (∀ i, E i * E i = 1) →
      (∀ i j, i ≠ j → E i * E j = -(E j * E i)) →
      (∀ U : Submodule ℂ S, (∀ i x, x ∈ U → E i x ∈ U) → U = ⊥ ∨ U = ⊤) →
      ∀ (l : List (Fin n)), l.Nodup → ∀ r : ℕ,
      let Γ := Complex.I ^ r • (l.map E).prod
      Γ ^ 2 = 1 →
      let t := LinearMap.trace ℂ S Γ
      let d : ℂ := Module.finrank ℂ S
      if l = [] then t = Complex.I ^ r * d
      else if (∃ i, i ∉ l) ∨ Even l.length then t = 0
      else t = d ∨ t = -d := by
  sorry

end OMA.S_mo_261315
