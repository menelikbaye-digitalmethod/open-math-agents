import Mathlib

/-!
# Length of full exceptional sequences in a triangulated category

Source: https://mathoverflow.net/questions/182853
Credit: @futurum-dev

Let `D` be a `k`-linear triangulated category (over a field `k`). A sequence `E₀, ..., Eₙ`
of objects of `D` is an exceptional sequence if `Hom(Eᵢ, Eⱼ[l]) = 0` for all `0 ≤ i < j ≤ n`
and all `l ∈ ℤ`, and `Hom(Eᵢ, Eᵢ[l])` is `0` for `l ≠ 0` and isomorphic to `k` for `l = 0`.
It is full if the `Eᵢ` generate `D`, i.e., every full triangulated subcategory containing all
`Eᵢ` is equivalent to `D` (via its inclusion). Do all full exceptional sequences of `D` have
the same length `n`?

`main` states the affirmative answer: any two full exceptional sequences in a `k`-linear
triangulated category have the same length.
-/

namespace OMA.S_mo_182853

open CategoryTheory Pretriangulated Limits

universe u v w

/-- A sequence `E : Fin (n + 1) → D` of objects in a `k`-linear triangulated category is an
exceptional sequence if `Hom(E i, E j⟦l⟧) = 0` for `i < j` and all `l : ℤ`,
`Hom(E i, E i⟦l⟧) = 0` for `l ≠ 0`, and `Hom(E i, E i⟦0⟧) ≃ₗ[k] k`. -/
def IsExceptionalSequence {k : Type w} [Field k] {D : Type u} [Category.{v} D]
    [HasZeroObject D] [HasShift D ℤ] [Preadditive D] [Linear k D]
    [∀ l : ℤ, (shiftFunctor D l).Additive] [Pretriangulated D]
    {n : ℕ} (E : Fin (n + 1) → D) : Prop :=
  (∀ (i j : Fin (n + 1)), i < j → ∀ l : ℤ, Subsingleton (E i ⟶ (E j)⟦l⟧)) ∧
  (∀ (i : Fin (n + 1)) (l : ℤ), l ≠ 0 → Subsingleton (E i ⟶ (E i)⟦l⟧)) ∧
  (∀ (i : Fin (n + 1)), Nonempty ((E i ⟶ (E i)⟦(0 : ℤ)⟧) ≃ₗ[k] k))

/-- An exceptional sequence `E` is full if every full triangulated subcategory of `D`
containing all `E i` has inclusion functor an equivalence to `D`. -/
def IsFullExceptionalSequence {k : Type w} [Field k] {D : Type u} [Category.{v} D]
    [HasZeroObject D] [HasShift D ℤ] [Preadditive D] [Linear k D]
    [∀ l : ℤ, (shiftFunctor D l).Additive] [Pretriangulated D]
    {n : ℕ} (E : Fin (n + 1) → D) : Prop :=
  IsExceptionalSequence (k := k) E ∧
  ∀ (P : ObjectProperty D) [P.IsTriangulated], (∀ i, P (E i)) → P.ι.IsEquivalence

/-- Any two full exceptional sequences in a `k`-linear triangulated category have the same
length. -/
theorem main :
    ∀ (k : Type w) [Field k] (D : Type u) [Category.{v} D]
      [HasZeroObject D] [HasShift D ℤ] [Preadditive D] [Linear k D]
      [∀ l : ℤ, (shiftFunctor D l).Additive] [Pretriangulated D] [IsTriangulated D]
      (n m : ℕ) (E : Fin (n + 1) → D) (F : Fin (m + 1) → D),
      IsFullExceptionalSequence (k := k) E →
      IsFullExceptionalSequence (k := k) F →
      n = m := by
  sorry

end OMA.S_mo_182853
