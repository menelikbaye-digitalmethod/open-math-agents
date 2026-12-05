import OMAStatements.S_oeis_a273278
import Mathlib

-- Reduction oeis-a273278.R1 of A273278: four squares with x^2 y^2 + 3 y^2 z^2 + 2 z^2 w^2 a square.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A273278 to the numbers 7 mod 8
Credit: @loopstudioapp

Taking `z = 0` makes the expression `x^2 y^2`, a square, so every sum of three squares works.
Doubling all four variables multiplies the expression by 16, so a representation of `m` gives
one of `4 m`. Writing `n = 4^a m` with `4 ∤ m`, the only numbers left are the `m ≡ 7 (mod 8)`.
H1 is the needed part of Legendre's three-square theorem (true, but not in Mathlib).
H2 is the open core: the numbers `≡ 7 (mod 8)`.
-/

namespace OMA.R_oeis_a273278_R1

/-- Legendre's three-square theorem for `n` with `4 ∤ n` and `n % 8 ≠ 7`. -/
def H1 : Prop :=
  ∀ n : ℕ, ¬ 4 ∣ n → n % 8 ≠ 7 → ∃ a b c : ℕ, n = a ^ 2 + b ^ 2 + c ^ 2

/-- The conjecture for the numbers `≡ 7 (mod 8)`. -/
def H2 : Prop :=
  ∀ m : ℕ, m % 8 = 7 → ∃ x y z w : ℕ, m = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
    IsSquare (x ^ 2 * y ^ 2 + 3 * y ^ 2 * z ^ 2 + 2 * z ^ 2 * w ^ 2)

theorem scale (n : ℕ)
    (h : ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (x ^ 2 * y ^ 2 + 3 * y ^ 2 * z ^ 2 + 2 * z ^ 2 * w ^ 2)) :
    ∃ x y z w : ℕ, 4 * n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (x ^ 2 * y ^ 2 + 3 * y ^ 2 * z ^ 2 + 2 * z ^ 2 * w ^ 2) := by
  obtain ⟨x, y, z, w, hn, r, hr⟩ := h
  refine ⟨2 * x, 2 * y, 2 * z, 2 * w, by rw [hn]; ring, 4 * r, ?_⟩
  have e : (2 * x) ^ 2 * (2 * y) ^ 2 + 3 * (2 * y) ^ 2 * (2 * z) ^ 2 + 2 * (2 * z) ^ 2 * (2 * w) ^ 2
      = 16 * (x ^ 2 * y ^ 2 + 3 * y ^ 2 * z ^ 2 + 2 * z ^ 2 * w ^ 2) := by ring
  rw [e, hr]; ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a273278.main := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h4 : 4 ∣ n
    · obtain ⟨k, rfl⟩ := h4
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; exact ⟨0, 0, 0, 0, by simp, 0, by simp⟩
      · exact scale k (ih k (by omega))
    · by_cases h7 : n % 8 = 7
      · exact h2 n h7
      · obtain ⟨a, b, c, h⟩ := h1 n h4 h7
        exact ⟨a, b, 0, c, by rw [h]; ring, a * b, by ring⟩

end OMA.R_oeis_a273278_R1
