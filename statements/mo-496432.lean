import Mathlib

/-!
# The decomposition induced by an isogeny of complex abelian varieties

Source: https://mathoverflow.net/questions/496432 (SHP, 19 June 2025)
Credit: @sobrien032

“In Birkenhake-Lange's book Complex abelian varieties, it is claimed (beginning of Section 6.5)
that any decomposition `Λ = Λ₁ ⊕ Λ₂` into isotropic sublattices (with respect to `E`) induces
a similar decomposition `Γ = Γ₁ ⊕ Γ₂` such that `Γᵢ ⊂ Λᵢ`.”
“Why? Isn't the following a counterexample?”

`main` states the universal decomposition claim as quoted by the asker.

* `V` is a finite-dimensional complex inner product space with norm induced by the positive
  definite Hermitian form `H`. The question makes `H` linear in its first argument, so
  `alternatingForm x y` is the imaginary part of Mathlib's `inner ℂ y x`.
  The Lean universe is fixed since any finite-dimensional complex inner product space
  has a model in `Type` via an orthonormal basis.
* A full lattice is a discrete ℤ-submodule spanning `V` over ℝ, expressed by
  `DiscreteTopology` and `IsZLattice ℝ`. The identity map on `V` induces the isogeny
  `V/Γ → V/Λ` by the inclusion of full lattices `Γ ≤ Λ`. A nonzero `relIndex` states that
  the index of `Γ` in `Λ` is finite, as infinite index has value zero in Mathlib.
* The integrality of `E` on `Λ` is the Riemann form condition from the ample
  Appell–Humbert data. Once this condition and positivity are imposed, the semicharacter and
  line bundle play no further role in the lattice claim.
* An isotropic sublattice is a ℤ-submodule on which `E` vanishes on every pair. An internal
  direct sum means intersection `⊥` and sum `⊔` equal to the given lattice. The inclusions
  of the summands allow equality. Isotropy of the resulting summands follows from inclusion
  in the corresponding isotropic sublattices.
* The counterexample question is addressed by testing the universal claim. The open-ended
  follow-up asking what the authors intended is omitted because it specifies no replacement
  proposition.
-/

namespace OMA.S_mo_496432

/-- The imaginary part of the Hermitian form, linear in its first argument. -/
noncomputable def alternatingForm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (x y : V) : ℝ :=
  (inner ℂ y x).im

/-- The restriction of the alternating form to the sublattice vanishes. -/
def IsIsotropic {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (L : Submodule ℤ V) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, alternatingForm x y = 0

theorem main :
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
      (Λ Γ : Submodule ℤ V) [DiscreteTopology Λ] [DiscreteTopology Γ]
      [IsZLattice ℝ Λ] [IsZLattice ℝ Γ],
      Γ ≤ Λ →
      Γ.toAddSubgroup.relIndex Λ.toAddSubgroup ≠ 0 →
      (∀ x ∈ Λ, ∀ y ∈ Λ, ∃ n : ℤ, alternatingForm x y = (n : ℝ)) →
      ∀ (Λ₁ Λ₂ : Submodule ℤ V),
        IsIsotropic Λ₁ → IsIsotropic Λ₂ →
        Λ₁ ⊓ Λ₂ = ⊥ → Λ₁ ⊔ Λ₂ = Λ →
        ∃ Γ₁ Γ₂ : Submodule ℤ V, Γ₁ ≤ Λ₁ ∧ Γ₂ ≤ Λ₂ ∧ Γ₁ ⊓ Γ₂ = ⊥ ∧ Γ₁ ⊔ Γ₂ = Γ := by
  sorry

end OMA.S_mo_496432
