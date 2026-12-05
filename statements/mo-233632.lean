import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Finset.Card

/-!
# Complexity of `ℤ^n` tilings

Source: https://mathoverflow.net/questions/233632
Credit: @yhay81

For a finite set `T ⊂ ℤ^n` and a full rank lattice `Λ ⊂ ℤ^n`, the question calls `T` a
`Λ`-tile when (i) the translates `T + λ₁` and `T + λ₂` are disjoint for all `λ₁ ≠ λ₂` in `Λ`,
and (ii) the union of the translates `T + λ`, `λ ∈ Λ`, is `ℤ^n`. It asks for the complexity
of deciding whether `T` is a `Λ`-tile for some `Λ`. A comment proposes, for a given `Λ`, the
following criterion: with `A` a matrix whose columns are a basis of `Λ`, `T` is a `Λ`-tile if
and only if (a) `|det A| = |T|` and (b) `A⁻¹ (u - v) ∉ ℤ^n` for all distinct `u, v ∈ T`. The
asker accepts it as showing that verification is in P.

That criterion is stated here. The lattice is `Λ = A ℤ^n` for an integer `n × n` matrix `A`
with `det A ≠ 0`. Condition (b) says that `u - v` is not of the form `A x` with `x ∈ ℤ^n`,
i.e. `u - v ∉ Λ`; it is written in that form.

Not stated here: the complexity questions (deciding whether some lattice `Λ` exists), the
Golomb-Welch conjecture, and the non-lattice tilings of the cited paper.
-/

namespace OMA.S_mo_233632

/-- `T` is a `Λ`-tile of `ℤ^n`: (i) distinct translates are disjoint, (ii) they cover `ℤ^n`. -/
def IsTile {n : ℕ} (T : Finset (Fin n → ℤ)) (Λ : Set (Fin n → ℤ)) : Prop :=
  (∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ → ∀ u ∈ T, ∀ v ∈ T, u + l₁ ≠ v + l₂) ∧
    ∀ z : Fin n → ℤ, ∃ u ∈ T, ∃ l ∈ Λ, z = u + l

/-- For `Λ = A ℤ^n` with `det A ≠ 0`: `T` is a `Λ`-tile iff `|T| = |det A|` and no difference
of two distinct elements of `T` lies in `Λ`. -/
theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (T : Finset (Fin n → ℤ)), A.det ≠ 0 →
      (IsTile T (Set.range A.mulVec) ↔
        T.card = A.det.natAbs ∧
          ∀ u ∈ T, ∀ v ∈ T, u ≠ v → u - v ∉ Set.range A.mulVec) := by
  sorry

end OMA.S_mo_233632
