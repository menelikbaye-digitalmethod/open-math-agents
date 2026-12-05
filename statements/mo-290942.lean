import Mathlib

/-!
# Any two faces of the standard simplex are "homotopic"?

Source: MathOverflow (not formalized), https://mathoverflow.net/questions/290942
Credit: @fabiengrilleau

The question. For `0 ≤ i < j ≤ n`, is there a (surjective) map of simplicial sets
`h : Δ^{n-1} × Δ^1 → Δ^n` with `h ∘ (1 × d^1) = d^i` and `h ∘ (1 × d^0) = d^j`? Here
`1 × d^1` and `1 × d^0` are the inclusions of the two ends of the prism (at the vertices `0` and
`1` of `Δ^1`), and `d^i, d^j : Δ^{n-1} → Δ^n` are the coface maps.

In Mathlib these ends are `SSet.ι₀` and `SSet.ι₁ : X ⟶ X ⊗ Δ[1]`, the product of simplicial sets is
`⊗`, and the coface maps are `SSet.stdSimplex.δ`. A map `h` with `ι₀ ≫ h = f` and `ι₁ ≫ h = g` is
exactly what Mathlib's `SSet.Homotopy f g` records. Below `n = m + 1`.

The statement below says, for every `m` and `i < j` in `Fin (m + 2)`:
1. no such map exists in the direction asked (`d^i` at the `0` end and `d^j` at the `1` end);
2. with the two ends exchanged (`d^j` at the `0` end and `d^i` at the `1` end) there is exactly one
   such map;
3. that map is surjective on `k`-simplices for every `k`.

Provenance: no answer was posted when the page and its six comments were read on 2026-11-29 UTC.
One comment suggests taking "the unique map of posets satisfying your requirement on the
vertices", and the asker replies that they will try to write it formally. The statement below and
its proof are this submission's own.
-/

universe u

namespace OMA.S_mo_290942

open CategoryTheory MonoidalCategory Simplicial

theorem main : ∀ (m : ℕ) (i j : Fin (m + 2)), i < j →
    (¬ ∃ h : (Δ[m] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[m + 1],
        SSet.ι₀ ≫ h = SSet.stdSimplex.δ i ∧ SSet.ι₁ ≫ h = SSet.stdSimplex.δ j) ∧
    (∃! h : (Δ[m] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[m + 1],
        SSet.ι₀ ≫ h = SSet.stdSimplex.δ j ∧ SSet.ι₁ ≫ h = SSet.stdSimplex.δ i) ∧
    ∀ h : (Δ[m] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[m + 1],
      SSet.ι₀ ≫ h = SSet.stdSimplex.δ j → SSet.ι₁ ≫ h = SSet.stdSimplex.δ i →
        ∀ k : ℕ, Function.Surjective (h.app (Opposite.op ⦋k⦌)) := by
  sorry

end OMA.S_mo_290942
