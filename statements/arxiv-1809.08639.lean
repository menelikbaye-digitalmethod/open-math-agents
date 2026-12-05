import Mathlib

/-!
# Classification theorem for strong triangle blocking arrangements

Conjecture 5 of Luka Milićević.
Source: https://arxiv.org/abs/1809.08639
-/

namespace OMA.S_arxiv_1809_08639

abbrev Point := ℝ × ℝ

/-- The signed area determinant vanishes exactly when the points are collinear. -/
def aligned (p q r : Point) : Prop :=
  (q.1 - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1)

/-- Evaluate the ten monomials of total degree at most three in two variables. -/
def cubicEval (c : Fin 10 → ℝ) (p : Point) : ℝ :=
  let (x, y) := p
  c 0 + c 1 * x + c 2 * y + c 3 * x ^ 2 + c 4 * x * y + c 5 * y ^ 2 +
    c 6 * x ^ 3 + c 7 * x ^ 2 * y + c 8 * x * y ^ 2 + c 9 * y ^ 3

/-- The initial points and their blockers have the same cardinality, are disjoint,
and every line through two initial points meets a blocker. Containment in a cubic
is equivalent to vanishing of a nonzero polynomial of degree at most three. -/
theorem main :
    ∀ (n : ℕ) (P B : Fin n → Point),
      Function.Injective P →
      Function.Injective B →
      (∀ i j, P i ≠ B j) →
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k → ¬ aligned (P i) (P j) (P k)) →
      (∀ i j, i ≠ j → ∃ k, aligned (P i) (P j) (B k)) →
      ∃ c : Fin 10 → ℝ, c ≠ 0 ∧
        (∀ i, cubicEval c (P i) = 0) ∧ (∀ j, cubicEval c (B j) = 0) := by
  sorry

end OMA.S_arxiv_1809_08639
