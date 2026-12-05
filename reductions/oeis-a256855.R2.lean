import OMAStatements.S_oeis_a256855
import Mathlib
/-!
# Reduction oeis-a256855.R2: split at 1000
Sun's three mixed pentagonal representations. `H1` settles all three for `n ≤ 1000` with explicit witnesses; `H2` is the open range `n > 1000` for all three.
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a256855_R2

/-- All three representations for `n ≤ 1000`. -/
def H1 : Prop :=
  (∀ n : ℕ, n ≤ 1000 → ∃ x y : ℕ, ∃ z : ℤ,
      (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1)) ∧
  (∀ n : ℕ, n ≤ 1000 → ∃ x y : ℕ, ∃ z : ℤ,
      (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2) ∧
  (∀ n : ℕ, n ≤ 1000 → ∃ x y : ℕ, ∃ z : ℤ,
      (n : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2)

/-- All three representations for `n > 1000` (the open core). -/
def H2 : Prop :=
  (∀ n : ℕ, 1000 < n → ∃ x y : ℕ, ∃ z : ℤ,
      (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1)) ∧
  (∀ n : ℕ, 1000 < n → ∃ x y : ℕ, ∃ z : ℤ,
      (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2) ∧
  (∀ n : ℕ, 1000 < n → ∃ x y : ℕ, ∃ z : ℤ,
      (n : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a256855.main := by
  rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
  refine ⟨fun n => ?_, fun n => ?_, fun n => ?_⟩
  · by_cases h : n ≤ 1000
    · exact a1 n h
    · exact b1 n (by omega)
  · by_cases h : n ≤ 1000
    · exact a2 n h
    · exact b2 n (by omega)
  · by_cases h : n ≤ 1000
    · exact a3 n h
    · exact b3 n (by omega)

end OMA.R_oeis_a256855_R2
