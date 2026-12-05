import Mathlib

namespace OMA.S_arxiv_2605_04214

open scoped BigOperators

/-- The signature description of a purely non-free conformal action of order
`n` on a surface of genus `g ≥ 2`. The quotient has genus `h`, with
branch generators `x` and handle generators `a`, `b`. The last two
conditions encode the fixed-point criterion and Riemann–Hurwitz formula. -/
private def admitsPurelyNonFreeAction (g n : ℕ) : Prop :=
  ∃ group : Group (Fin n),
    letI : Group (Fin n) := group
    ∃ (h r : ℕ) (a b : Fin h → Fin n) (x : Fin r → Fin n),
      (∀ i, 1 < orderOf (x i)) ∧
      Subgroup.closure (Set.range x ∪ Set.range a ∪ Set.range b) = ⊤ ∧
      (List.ofFn x).prod *
        (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod = 1 ∧
      (∀ t : Fin n, t ≠ 1 → ∃ (i : Fin r) (y : Fin n) (k : ℕ),
        t = y * x i ^ k * y⁻¹) ∧
      2 * (g : ℚ) - 2 = (n : ℚ) *
        (2 * (h : ℚ) - 2 + ∑ i : Fin r, (1 - 1 / (orderOf (x i) : ℚ)))

/-- Bagiński, Gromadzki and Hidalgo, arXiv:2605.04214, Conjecture 4.10
(https://arxiv.org/html/2605.04214).
For infinitely many odd genera `g ≥ 3`, the largest order of a purely
non-free conformal action is `4 * g`. Section 2 gives the Fuchsian
presentation and fixed-point criterion used in the encoding. -/
theorem main :
    Set.Infinite {g : ℕ | 3 ≤ g ∧ Odd g ∧
      IsGreatest {n : ℕ | admitsPurelyNonFreeAction g n} (4 * g)} := by
  sorry

end OMA.S_arxiv_2605_04214
