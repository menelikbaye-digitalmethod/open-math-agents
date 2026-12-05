import Mathlib

/-!
# Weak multiplicativity of the representation numbers of a quaternary quadratic polynomial

The question defines `Q(z_1,..,z_4) = 13 + ∑ (10 + i) z_i + 5 ∑_{1 ≤ i ≤ j ≤ 4} z_i z_j` and
`r_Q(n) = |{z ∈ ℤ^4 : Q(z) = n}|`, and states that `r_Q` is weakly multiplicative, i.e.
`r_Q(m n) = r_Q(m) r_Q(n)` for coprime `m, n` (proved there via an Eisenstein series).

This file formalizes the finite part of this claim: `r_Q(m n) = r_Q(m) r_Q(n)` for all coprime
positive integers `m, n` with `m n ≤ 12`. (`Q` is positive definite, so each `r_Q(n)` is finite;
here `r_Q` is the cardinality of the solution set.) The full multiplicativity for all `m, n` and
the existence of a product on the solutions are not formalized.

Source: https://mathoverflow.net/questions/105448
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_105448

/-- `Q(z_1, z_2, z_3, z_4) = 13 + ∑ (10 + i) z_i + 5 ∑_{i ≤ j} z_i z_j`. -/
def Q (a b c d : ℤ) : ℤ :=
  13 + (11 * a + 12 * b + 13 * c + 14 * d) +
    5 * (a * a + a * b + a * c + a * d + b * b + b * c + b * d + c * c + c * d + d * d)

/-- `r_Q(n)`: the number of integer solutions of `Q z = n`. -/
noncomputable def r (n : ℕ) : ℕ :=
  Set.ncard {z : ℤ × ℤ × ℤ × ℤ | Q z.1 z.2.1 z.2.2.1 z.2.2.2 = (n : ℤ)}

theorem main :
    ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → m * n ≤ 12 → r (m * n) = r m * r n := by
  sorry

end OMA.S_mo_105448
