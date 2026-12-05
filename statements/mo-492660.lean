import Mathlib

/-!
# Set compression in `ℤ₂ⁿ`

Source: https://mathoverflow.net/questions/492660 (asked by RFZ)

Consider `ℤ₂ⁿ` with its standard basis `e_1, …, e_n`. For `x, y ∈ ℤ₂ⁿ` write `x ≺ y` if
`x_i < y_i` for the largest coordinate `i` with `x_i ≠ y_i`. For `T ⊆ ℤ₂ⁿ`, the initial segment
`IS(a, T)` is the set of the `a` smallest elements of `T` for `≺`. For `I ⊆ [n]` let
`H_I = ⟨e_i : i ∈ I⟩`. A set `A ⊆ ℤ₂ⁿ` is `I`-compressed if `IS(|A ∩ T|, T) = A ∩ T` for every
coset `T ∈ ℤ₂ⁿ / H_I`.

Claim: if `A` is `I`-compressed, then it is `J`-compressed for all `J ⊆ I`.

Formalization notes:
* `ℤ₂ⁿ` is `Fin n → ZMod 2` and coordinates are indexed by `Fin n`.
* `IS(a, T)` is the set of `x ∈ T` having fewer than `a` elements of `T` below them; for a
  finite totally ordered set this is the set of the `a` smallest elements.
* The coset of `H_I` through `x` is `{y | ∀ i ∉ I, y i = x i}`; every coset is of this form.
-/

namespace OMA.S_mo_492660

/-- The order `x ≺ y`: at the largest coordinate where they differ, `x` has `0` and `y` has `1`. -/
def LexLt {n : ℕ} (x y : Fin n → ZMod 2) : Prop :=
  ∃ i, x i = 0 ∧ y i = 1 ∧ ∀ j, i < j → x j = y j

/-- The initial segment `IS(a, T)`: the elements of `T` with fewer than `a` elements of `T`
below them. -/
def IS {n : ℕ} (a : ℕ) (T : Set (Fin n → ZMod 2)) : Set (Fin n → ZMod 2) :=
  {x | x ∈ T ∧ {y | y ∈ T ∧ LexLt y x}.ncard < a}

/-- The coset `x + H_I`. -/
def coset {n : ℕ} (I : Finset (Fin n)) (x : Fin n → ZMod 2) : Set (Fin n → ZMod 2) :=
  {y | ∀ i, i ∉ I → y i = x i}

/-- `A` is `I`-compressed. -/
def IsCompressed {n : ℕ} (I : Finset (Fin n)) (A : Set (Fin n → ZMod 2)) : Prop :=
  ∀ x, IS (A ∩ coset I x).ncard (coset I x) = A ∩ coset I x

/-- An `I`-compressed set is `J`-compressed for every `J ⊆ I`. -/
theorem main : ∀ (n : ℕ) (I J : Finset (Fin n)) (A : Set (Fin n → ZMod 2)),
    J ⊆ I → IsCompressed I A → IsCompressed J A := by
  sorry

end OMA.S_mo_492660
