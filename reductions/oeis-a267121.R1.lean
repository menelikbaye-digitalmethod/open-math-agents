import OMAStatements.S_oeis_a267121
import Mathlib

-- Reduction oeis-a267121.R1 of A267121: four squares with x > 0 and x y z (x + 9y + 11z + 10w) a square
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A267121 to the numbers 7 mod 8
Credit: @loopstudioapp

Taking `y = 0` makes the product `0`, a square, so every positive sum of three squares has a representation.
Doubling all four variables multiplies the expression by 16 and keeps the side conditions,
so a representation of `m` gives one of `4 m`. Writing `n = 4^a m` with `4 ∤ m`, the only
numbers left are the `m ≡ 7 (mod 8)`.
H1 is the needed part of Legendre's three-square theorem (true, but not in Mathlib).
H2 is the open core: the numbers `≡ 7 (mod 8)`.
-/

namespace OMA.R_oeis_a267121_R1

/-- Legendre's three-square theorem for `n` with `4 ∤ n` and `n % 8 ≠ 7`. -/
def H1 : Prop :=
  ∀ n : ℕ, ¬ 4 ∣ n → n % 8 ≠ 7 → ∃ a b c : ℕ, n = a ^ 2 + b ^ 2 + c ^ 2

/-- The conjecture for the numbers `≡ 7 (mod 8)`. -/
def H2 : Prop :=
  ∀ m : ℕ, m % 8 = 7 → ∃ x y z w : ℕ, 0 < x ∧ m = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (x * y * z * (x + 9 * y + 11 * z + 10 * w))

theorem scale (n : ℕ) (h : ∃ x y z w : ℕ, 0 < x ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (x * y * z * (x + 9 * y + 11 * z + 10 * w))) : ∃ x y z w : ℕ, 0 < x ∧ 4 * n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (x * y * z * (x + 9 * y + 11 * z + 10 * w)) := by
  obtain ⟨x, y, z, w, hx, hn, r, hr⟩ := h
  refine ⟨2 * x, 2 * y, 2 * z, 2 * w, by omega, by rw [hn]; ring, 4 * r, ?_⟩
  have e : 2 * x * (2 * y) * (2 * z) * (2 * x + 9 * (2 * y) + 11 * (2 * z) + 10 * (2 * w)) = 16 * (x * y * z * (x + 9 * y + 11 * z + 10 * w)) := by ring
  rw [e, hr]; ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a267121.main := by
  intro h1 h2 n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h4 : 4 ∣ n
    · obtain ⟨k, rfl⟩ := h4
      exact scale k (ih k (by omega) (by omega))
    · by_cases h7 : n % 8 = 7
      · exact h2 n h7
      · obtain ⟨a, b, c, h⟩ := h1 n h4 h7
        rcases Nat.eq_zero_or_pos a with ha | ha
        · rcases Nat.eq_zero_or_pos b with hb | hb
          · subst ha hb
            have hc : 0 < c := by
              rcases Nat.eq_zero_or_pos c with hc | hc
              · subst hc; simp at h; omega
              · exact hc
            exact ⟨c, 0, 0, 0, by omega, by rw [h]; ring, 0, by simp⟩
          · exact ⟨b, 0, a, c, by omega, by rw [h]; ring, 0, by simp⟩
        · exact ⟨a, 0, b, c, by omega, by rw [h]; ring, 0, by simp⟩

end OMA.R_oeis_a267121_R1
