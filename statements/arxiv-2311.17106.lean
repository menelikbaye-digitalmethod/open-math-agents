import Mathlib

/-!
# The bijection (q_m^e, r_m^e) and the relation ea + mb = mc + ed

Source: https://arxiv.org/abs/2311.17106 (Minh-Tâm Trinh, Ting Xue, Level-Rank Dualities from
Φ-Cuspidal Pairs and Affine Springer Fibers; Section 7, Uglov's Bijections, the lemma stated right
after the remark that (q_e^m, r_e^m) ∘ (q_m^e, r_m^e) = id)

> Let (a, b) ∈ Z × Z_[0, e) and (c, d) ∈ Z × Z_[0, m).
> (1) If q_m^e(a, b) = c and r_m^e(a, b) = d, then ea + mb = mc + ed.
> (2) If e and m are coprime, then the converse of (1) holds.

with the definitions from the same subsection: x = m q_m(x) + r_m(x) with r_m(x) ∈ Z_[0, m),
q_m^e(x, y) = e q_m(x) + y and r_m^e(x, y) = r_m(x).

What is stated: both parts of the lemma, for all positive integers e, m (the paper works with
integers e, m > 0).

Conventions: Z_[0, n) = {0, ..., n − 1}, encoded by the hypotheses 0 ≤ b < e and 0 ≤ d < m on
integers b, d. For m > 0, q_m(x) = x / m and r_m(x) = x % m are Lean's Euclidean integer
division and remainder (`Int.ediv`, `Int.emod`), which are exactly the floor quotient and the
remainder in [0, m) determined by x = m q_m(x) + r_m(x). Coprime = `Nat.Coprime e m`.
-/

namespace OMA.S_arxiv_2311_17106

/-- `q_m^e(x, y) = e q_m(x) + y`, where `x = m q_m(x) + r_m(x)` with `0 ≤ r_m(x) < m`. -/
def qme (e m : ℤ) (x y : ℤ) : ℤ := e * (x / m) + y

/-- `r_m^e(x, y) = r_m(x)`. -/
def rme (m : ℤ) (x _y : ℤ) : ℤ := x % m

theorem main : ∀ e m : ℕ, 0 < e → 0 < m → ∀ a b c d : ℤ, 0 ≤ b → b < e → 0 ≤ d → d < m →
    ((qme e m a b = c ∧ rme m a b = d) → e * a + m * b = m * c + e * d) ∧
    (Nat.Coprime e m → e * a + m * b = m * c + e * d → qme e m a b = c ∧ rme m a b = d) := by
  sorry

end OMA.S_arxiv_2311_17106
