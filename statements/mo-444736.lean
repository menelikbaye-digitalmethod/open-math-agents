import Mathlib

/-!
# Finding a primitive idempotent for an irreducible character in group algebras

Source: https://mathoverflow.net/questions/444736

Let `G` be a finite group and `ℂ[G] := MonoidAlgebra ℂ G` its complex group algebra.
For an idempotent `e ∈ ℂ[G]`, left multiplication by `h ∈ G` preserves the left ideal
`ℂ[G] e`, and the character of this representation is `h ↦ Tr(L_h |_{ℂ[G] e})`.

This theorem formalizes the complete answer to MO 444736:
1. **Conjugacy-class character formula:** For every idempotent `e ∈ ℂ[G]` and `h ∈ G`,
   the module trace on `ℂ[G] e` equals `charOfIdempotent e h = ∑ x : G, e (x⁻¹ * h⁻¹ * x)`
   `= |C_G(h)| * ∑_{g ∈ Cl(h⁻¹)} e(g)`.
2. **Closed-form primitive idempotents from matrix coefficients:** Given any irreducible
   matrix representation `ρ : G →* Matrix (Fin d) (Fin d) ℂ` (`d ≥ 1`), the elements
   `matIdempotent ρ i := (d / |G|) • ∑ g, single g ((ρ g⁻¹) i i)` satisfy:
   (a) pairwise orthogonal idempotence: `e_i * e_j = δ_{ij} e_i`,
   (b) decomposition of the central idempotent `∑ i, e_i = e_cent` (which is central and idempotent),
   (c) primitivity: each `e_i` is nonzero and cannot be written as a sum of two nonzero
       orthogonal idempotents,
   (d) exact character: `charOfIdempotent (matIdempotent ρ i) h = (ρ h).trace`.
3. **Obstruction for character-only (central) formulas when `d ≥ 2`:** For any irreducible
   representation `ρ` of dimension `d ≥ 2`, no central idempotent `e ∈ ℂ[G]` can have
   character equal to `h ↦ (ρ h).trace`.
-/

namespace OMA.S_mo_444736

/-- The trace of left multiplication by `h` composed with right multiplication by `e` on `ℂ[G]`. -/
noncomputable def charOfIdempotent {G : Type} [Group G] [Fintype G]
    (e : MonoidAlgebra ℂ G) (h : G) : ℂ :=
  LinearMap.trace ℂ (MonoidAlgebra ℂ G)
    (LinearMap.mulLeft ℂ (MonoidAlgebra.single h 1) ∘ₗ LinearMap.mulRight ℂ e)

/-- The left ideal `ℂ[G] e` as a `ℂ`-submodule of `MonoidAlgebra ℂ G`. -/
noncomputable def leftIdeal {G : Type} [Group G] (e : MonoidAlgebra ℂ G) :
    Submodule ℂ (MonoidAlgebra ℂ G) :=
  LinearMap.range (LinearMap.mulRight ℂ e)

/-- Left multiplication by `h ∈ G` restricted to the left ideal `ℂ[G] e`. -/
noncomputable def leftMulOnIdeal {G : Type} [Group G] (e : MonoidAlgebra ℂ G) (h : G) :
    Module.End ℂ (leftIdeal e) :=
  (LinearMap.mulLeft ℂ (MonoidAlgebra.single h 1)).restrict fun _ hx => by
    rcases hx with ⟨a, rfl⟩
    exact ⟨MonoidAlgebra.single h 1 * a, by simp [mul_assoc]⟩

/-- A matrix representation `ρ : G →* Matrix (Fin d) (Fin d) ℂ` is irreducible if `ℂ^d` has
no nontrivial `G`-invariant subspaces. -/
def IsIrredMatRep {G : Type} [Group G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ W : Submodule ℂ (Fin d → ℂ), (∀ g : G, ∀ v ∈ W, (ρ g).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤

/-- The primitive idempotent attached to the `(i, i)` matrix coefficient of `ρ`. -/
noncomputable def matIdempotent {G : Type} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (i : Fin d) : MonoidAlgebra ℂ G :=
  ((d : ℂ) / (Fintype.card G : ℂ)) • ∑ g : G, MonoidAlgebra.single g ((ρ g⁻¹) i i)

/-- The central idempotent attached to the character `g ↦ (ρ g).trace`. -/
noncomputable def centIdempotent {G : Type} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) : MonoidAlgebra ℂ G :=
  ((d : ℂ) / (Fintype.card G : ℂ)) • ∑ g : G, MonoidAlgebra.single g ((ρ g⁻¹).trace)

theorem main :
    -- (1) Conjugacy-class character formula for any idempotent e ∈ ℂ[G]
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G]
      (e : MonoidAlgebra ℂ G), e * e = e → ∀ h : G,
        LinearMap.trace ℂ (leftIdeal e) (leftMulOnIdeal e h) = charOfIdempotent e h ∧
        charOfIdempotent e h = ∑ x : G, e.coeff (x⁻¹ * h⁻¹ * x) ∧
        charOfIdempotent e h =
          (Fintype.card {x : G // x * h = h * x} : ℂ) *
            ∑ g ∈ Finset.univ.filter (fun g : G => ∃ x : G, x⁻¹ * h⁻¹ * x = g), e.coeff g) ∧
    -- (2) Closed-form matrix-coefficient primitive idempotents for any irreducible ρ (d ≥ 1)
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G]
      (d : ℕ), 1 ≤ d → ∀ (ρ : G →* Matrix (Fin d) (Fin d) ℂ), IsIrredMatRep ρ →
        (∀ i j : Fin d,
          matIdempotent ρ i * matIdempotent ρ j = if i = j then matIdempotent ρ i else 0) ∧
        (∑ i : Fin d, matIdempotent ρ i = centIdempotent ρ ∧
          centIdempotent ρ * centIdempotent ρ = centIdempotent ρ ∧
          ∀ a : MonoidAlgebra ℂ G, a * centIdempotent ρ = centIdempotent ρ * a) ∧
        (∀ i : Fin d,
          matIdempotent ρ i ≠ 0 ∧
          ∀ f₁ f₂ : MonoidAlgebra ℂ G,
            f₁ * f₁ = f₁ → f₂ * f₂ = f₂ → f₁ * f₂ = 0 → f₂ * f₁ = 0 →
              matIdempotent ρ i = f₁ + f₂ → f₁ = 0 ∨ f₂ = 0) ∧
        (∀ i : Fin d, ∀ h : G,
          charOfIdempotent (matIdempotent ρ i) h = (ρ h).trace)) ∧
    -- (3) Obstruction: no central idempotent has character χ_ρ when d ≥ 2
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G]
      (d : ℕ), 2 ≤ d → ∀ (ρ : G →* Matrix (Fin d) (Fin d) ℂ), IsIrredMatRep ρ →
        ¬ ∃ e : MonoidAlgebra ℂ G,
          e * e = e ∧
          (∀ a : MonoidAlgebra ℂ G, a * e = e * a) ∧
          (∀ h : G, charOfIdempotent e h = (ρ h).trace)) := by
  sorry

end OMA.S_mo_444736
