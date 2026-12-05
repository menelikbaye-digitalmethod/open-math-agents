import Mathlib

/-!
# Probability k bins are non-empty

Source: https://mathoverflow.net/questions/131324

Consider `m ≥ 1` bins and `N` balls placed independently and uniformly at random into the bins.
MathOverflow 131324 asks for a clean and rigorous analysis (avoiding the false independence
assumption) of the probability that `k` chosen query bins are all non-empty, and for the value
of `k` minimizing the resulting probability when `N = n * k`.

We formalize:
1. Exact inclusion-exclusion probability for any fixed `k`-subset `S` of `Fin m` (without
   replacement):
   `P(∀ b ∈ S, ∃ i, X i = b) = ∑ j ∈ Finset.range (k + 1), (-1)^j * (k.choose j) * (1 - j / m)^N`.
2. Rigorous negative-association upper bound on that event:
   `P(∀ b ∈ S, ∃ i, X i = b) ≤ (1 - (1 - 1 / m)^N)^k`.
3. Exact probability when the `k` query bins are chosen uniformly with replacement (`q : Fin k →
   Fin m`) independently of `X : Fin N → Fin m`, conditioned on the number `r` of non-empty bins:
   `P(∀ j, ∃ i, X i = q j) = ∑ r ∈ Finset.range (m + 1), m.choose r * (∑ j ∈ Finset.range (r + 1), (-1)^j * (r.choose j) * ((r - j) / m)^N) * (r / m)^k`.
4. Exact global minimum of the asymptotic false-positive rate `(1 - exp (-c * k)) ^ k` (`c = n / m > 0`):
   for all `k > 0`, `(1 / 2) ^ (log 2 / c) ≤ (1 - exp (-c * k)) ^ k`, with equality iff
   `k = log 2 / c` (i.e. `k = (m / n) * log 2`).
-/

namespace OMA.S_mo_131324

theorem main :
    (∀ (m N : ℕ), 0 < m → ∀ (S : Finset (Fin m)),
      ((Finset.univ.filter (fun X : Fin N → Fin m => ∀ b ∈ S, ∃ i, X i = b)).card : ℝ) /
          (m : ℝ) ^ N =
        ∑ j ∈ Finset.range (S.card + 1),
          (-1 : ℝ) ^ j * (S.card.choose j : ℝ) * (1 - (j : ℝ) / m) ^ N) ∧
    (∀ (m N : ℕ), 0 < m → ∀ (S : Finset (Fin m)),
      ((Finset.univ.filter (fun X : Fin N → Fin m => ∀ b ∈ S, ∃ i, X i = b)).card : ℝ) /
          (m : ℝ) ^ N ≤
        (1 - (1 - 1 / (m : ℝ)) ^ N) ^ S.card) ∧
    (∀ (m N k : ℕ), 0 < m →
      ((Finset.univ.filter
          (fun p : (Fin N → Fin m) × (Fin k → Fin m) => ∀ j, ∃ i, p.1 i = p.2 j)).card : ℝ) /
          (m : ℝ) ^ (N + k) =
        ∑ r ∈ Finset.range (m + 1),
          (m.choose r : ℝ) *
            (∑ j ∈ Finset.range (r + 1),
              (-1 : ℝ) ^ j * (r.choose j : ℝ) * (((r : ℝ) - j) / m) ^ N) *
            ((r : ℝ) / m) ^ k) ∧
    (∀ (c k : ℝ), 0 < c → 0 < k →
      (1 / 2 : ℝ) ^ (Real.log 2 / c) ≤ (1 - Real.exp (-c * k)) ^ k ∧
      ((1 - Real.exp (-c * k)) ^ k = (1 / 2 : ℝ) ^ (Real.log 2 / c) ↔ k = Real.log 2 / c)) := by
  sorry

end OMA.S_mo_131324
