import Mathlib

/-!
# Decoupling lemma for the Lambda(p) problem

Source: https://mathoverflow.net/questions/3901
Asker: Mark Lewko
Credit: @evnsnclr
-/

namespace OMA.S_mo_3901

open scoped BigOperators

/-- Bourgain's condition (3.2) for one real-valued function with constant C. -/
def Condition32 (φ : ℝ → ℝ) (p δ C : ℝ) : Prop :=
  ∀ u v : ℝ, |φ u - φ v| ≤ C * (1 + |u| + |v|) ^ (p - δ) * |u - v| ^ δ

/--
Mark Lewko asks how to derive the first inequality in the proof of Lemma 4
from (3.2) at https://mathoverflow.net/questions/3901. The inequality bounds
the change in φ₁ between one third of the total sum and the selected sum.
Its right side is a power of the centered selector sum times the growth
factor in the first display of the proof (Bourgain, p. 235).
Yemon Choi resolves this part at https://mathoverflow.net/a/3907.

The reference to Lemma 4 supplies the real function φ = φ₁, the exponents
p = p₁ > 0 and δ > 0, and the growth hypothesis (3.1) for φ₁. The named
estimate (3.2) is the explicit hypothesis `Condition32`. The squared
Euclidean bound on x expresses |x| ≤ 1 using the norm defined in Section 1
of the paper. The index type `Fin n` reindexes 1 through n.
The question's displayed sums over R¹ and with coefficients nᵢ use the same
selectors. Here η records their 0 or 1 values at a fixed t, and R₁ filters
the indices where η is 1. Every such pattern is possible by independence
and the means in (3.3), so the pointwise estimate ranges over these patterns.
Absolute values and powers are real. Bourgain's convention on p. 229 allows
C to vary between displays. The output constant K is uniform in φ, n, x
and η for fixed p, δ and input constant C.

Not stated here: the subsequent product estimate and (3.4) belong to the
follow-up in the question and its update. The request for alternate
expositions is bibliographic.

Numerical controls covered all 1554 pairs of selector patterns and vectors
with n from 1 through 4 and entries in {−1/2, 0, 1/2}. The selected sum less
one third of the total agreed with the centered coefficient sum. The growth
power from (3.2) was bounded by the claimed growth power times
max(1, 4^(δ − p)) at p − δ equal to 1, 0 and −1/2. Both sides of the stated
inequality were also compared for φ(u) = u and φ(u) = u², with δ = 1,
respectively p = 1 and p = 2, and C = K = 1.
-/
theorem main :
    ∀ (p δ C : ℝ), 0 < p → 0 < δ → 0 < C →
      ∃ K : ℝ, 0 < K ∧
        ∀ (φ : ℝ → ℝ), (∀ u : ℝ, |φ u| ≤ C * (1 + |u|) ^ p) →
          Condition32 φ p δ C →
          ∀ (n : ℕ), 0 < n →
          ∀ (x η : Fin n → ℝ), (∑ i, (x i) ^ 2) ≤ 1 →
            (∀ i, η i = 0 ∨ η i = 1) →
            let R₁ := Finset.univ.filter (fun i => η i = 1)
            |φ ((1 / 3 : ℝ) * (∑ i, x i)) - φ (∑ i ∈ R₁, x i)| ≤
              K * (1 + |∑ i, x i| + |∑ i, (η i - 1 / 3) * x i|) ^ (p - δ) *
                |∑ i, (η i - 1 / 3) * x i| ^ δ := by
  sorry

end OMA.S_mo_3901

