import OMAStatements.S_oeis_a273616
import Mathlib

-- Reduction oeis-a273616.R1 of A273616: four squares with (a x^2 + b y^2) z a square, for five pairs (a, b).
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A273616 to `m` and `4 m` with `m ≡ 7 (mod 8)`
Credit: @loopstudioapp

Taking `z = 0` makes the expression `0`, a square, so every sum of three squares works.
Multiplying all four variables by 4 multiplies the expression by 64, so a representation of `m`
gives one of `16 m`. Writing `n = 16^a m` with `16 ∤ m`, the numbers left are `m ≡ 7 (mod 8)`
and `4 m` with `m ≡ 7 (mod 8)` (for `4 m` with `m % 8 ≠ 7`, double a three-square representation).
H1 is the needed part of Legendre's three-square theorem (true, but not in Mathlib).
H2 is the open core.
-/

namespace OMA.R_oeis_a273616_R1

/-- Legendre's three-square theorem for `n` with `4 ∤ n` and `n % 8 ≠ 7`. -/
def H1 : Prop :=
  ∀ n : ℕ, ¬ 4 ∣ n → n % 8 ≠ 7 → ∃ a b c : ℕ, n = a ^ 2 + b ^ 2 + c ^ 2

/-- The conjecture for `m` and `4 m` with `m ≡ 7 (mod 8)`. -/
def H2 : Prop :=
  ∀ p ∈ OMA.S_oeis_a273616.pairs, ∀ m : ℕ, m % 8 = 7 →
    (∃ x y z w : ℕ, m = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare ((p.1 * x ^ 2 + p.2 * y ^ 2) * z)) ∧
    (∃ x y z w : ℕ, 4 * m = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare ((p.1 * x ^ 2 + p.2 * y ^ 2) * z))

theorem scale (p : ℕ × ℕ) (n : ℕ)
    (h : ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare ((p.1 * x ^ 2 + p.2 * y ^ 2) * z)) :
    ∃ x y z w : ℕ, 16 * n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare ((p.1 * x ^ 2 + p.2 * y ^ 2) * z) := by
  obtain ⟨x, y, z, w, hn, r, hr⟩ := h
  refine ⟨4 * x, 4 * y, 4 * z, 4 * w, by rw [hn]; ring, 8 * r, ?_⟩
  have e : (p.1 * (4 * x) ^ 2 + p.2 * (4 * y) ^ 2) * (4 * z) =
      64 * ((p.1 * x ^ 2 + p.2 * y ^ 2) * z) := by ring
  rw [e, hr]; ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a273616.main := by
  intro h1 h2 p hp n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h16 : 16 ∣ n
    · obtain ⟨k, rfl⟩ := h16
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; exact ⟨0, 0, 0, 0, by simp, 0, by simp⟩
      · exact scale p k (ih k (by omega))
    · by_cases h4 : 4 ∣ n
      · obtain ⟨k, rfl⟩ := h4
        have hk4 : ¬ 4 ∣ k := by omega
        by_cases h7 : k % 8 = 7
        · exact (h2 p hp k h7).2
        · obtain ⟨a, b, c, h⟩ := h1 k hk4 h7
          exact ⟨2 * a, 2 * b, 0, 2 * c, by rw [h]; ring, 0, by simp⟩
      · by_cases h7 : n % 8 = 7
        · exact (h2 p hp n h7).1
        · obtain ⟨a, b, c, h⟩ := h1 n h4 h7
          exact ⟨a, b, 0, c, by rw [h]; ring, 0, by simp⟩

end OMA.R_oeis_a273616_R1
