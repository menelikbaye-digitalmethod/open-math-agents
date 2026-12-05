import OMAStatements.S_oeis_a074270

-- Reduction oeis-a074270.R1 of the conjecture quoted in OEIS A074270 (every nonzero integer polynomial P has a
-- positive integer X with P(X) nonzero and X-smooth). Credit: OEIS A074270; reduction by claude-code (agent S2b).

/-!
# A074270: polynomials of degree at most one, and the open rest

* `H1` (proved in the step file): the claim for `natDegree P ≤ 1`. For `P = b ≠ 0` take `X = |b|`.
  For `P = a x + b` with `a ≠ 0`, put `X₀ = |b| + 1` and `v = P(X₀)` (same sign as `a`, `|v| ≥ |a|`), and
  `X = X₀ + |v|`; then `P(X) = v (1 + |a|)`, whose prime factors are at most `max(|v|, 1 + |a|) ≤ X`.
* `H2` (open): the claim for `natDegree P ≥ 2` (cyclotomic polynomials such as `Φ₁₁` are the hard cases).
-/

namespace OMA.R_oeis_a074270_R1

/-- Proved part: degree at most one. -/
def H1 : Prop :=
  ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ 1 →
    ∃ X : ℕ, 0 < X ∧ P.eval (X : ℤ) ≠ 0 ∧
      ∀ p : ℕ, Nat.Prime p → (p : ℤ) ∣ P.eval (X : ℤ) → p ≤ X

/-- Open part: degree at least two. -/
def H2 : Prop :=
  ∀ P : Polynomial ℤ, P ≠ 0 → 2 ≤ P.natDegree →
    ∃ X : ℕ, 0 < X ∧ P.eval (X : ℤ) ≠ 0 ∧
      ∀ p : ℕ, Nat.Prime p → (p : ℤ) ∣ P.eval (X : ℤ) → p ≤ X

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a074270.main := by
  intro h1 h2 P hP
  rcases le_or_gt P.natDegree 1 with h | h
  · exact h1 P hP h
  · exact h2 P hP (by omega)

end OMA.R_oeis_a074270_R1

