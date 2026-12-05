import Mathlib

/-!
# A383440: a(n) = (5*n + 3)!/((8*n^2 + 10*n + 3)*(n!)^2*(3*n + 2)!)

Source: https://oeis.org/A383440

Conjecture (formula line of the entry, Peter Luschny, May 03 2025): "a(n) = A383453(2*n, n),
conjectured by Wildberger-Rubine to be the main diagonal of the Geode Bi-Tri array G[m_2, m_3]."
A383453(2n, n) is the entry (n, n) of the array given there by an explicit formula; the
conjectural part is that this diagonal is the diagonal of the Geode, which is what is stated.

Formalization notes.
* Offset 0. `a n` is the defining formula, computed in `ℚ` so that the division is exact
  division (the value is an integer, but nothing here relies on that).
* The Geode (Wildberger and Rubine, "A Hyper-Catalan Series Solution to Polynomial
  Equations, and the Geode", 2025) is the series `G` with `S = 1 + S1 * G`, where
  `S = Σ C[m2, m3, ...] t2^m2 t3^m3 ...` is the hyper-Catalan series and `S1 = t2 + t3 + ...`.
  Its Bi-Tri array `G[m2, m3]` is the coefficient of `t2^m2 t3^m3` (all other exponents zero),
  which is the coefficient in the specialization `t4 = t5 = ... = 0`. There
  `S(t2, t3) - 1 = (t2 + t3) * G(t2, t3)`, with the hyper-Catalan numbers
  `C[m2, m3] = (2*m2 + 3*m3)! / ((1 + m2 + 2*m3)! * m2! * m3!)` (`hyperCatalan`).
* Comparing the coefficient of `t2^m2 t3^m3` for `(m2, m3) ≠ (0, 0)` gives
  `C[m2, m3] = G[m2 - 1, m3] + G[m2, m3 - 1]`, where a term with a negative index is absent.
  `IsGeode g` says that the array `g` satisfies all these equations. (The coefficient at
  `(0, 0)` is `1 - 1 = 0` on both sides.)
* The conjecture is stated as: an array with `S - 1 = (t2 + t3) * G` exists, and every such
  array has main diagonal `a`. The existence part makes the statement non-vacuous; the
  uniqueness part is what makes `G` well defined.
-/

namespace OMA.S_oeis_a383440

/-- A383440(n) = (5n+3)! / ((8n^2+10n+3) * (n!)^2 * (3n+2)!). -/
def a (n : ℕ) : ℚ :=
  ((5 * n + 3).factorial : ℚ) /
    ((8 * n ^ 2 + 10 * n + 3) * (n.factorial : ℚ) ^ 2 * (3 * n + 2).factorial)

/-- The hyper-Catalan number C[m2, m3] = (2 m2 + 3 m3)! / ((1 + m2 + 2 m3)! m2! m3!). -/
def hyperCatalan (m2 m3 : ℕ) : ℚ :=
  ((2 * m2 + 3 * m3).factorial : ℚ) /
    ((1 + m2 + 2 * m3).factorial * m2.factorial * m3.factorial)

/-- `g` is the Geode Bi-Tri array: `Σ C[m2,m3] t2^m2 t3^m3 - 1 = (t2 + t3) Σ g m2 m3 t2^m2 t3^m3`,
compared coefficientwise at every `(m2, m3) ≠ (0, 0)`. -/
def IsGeode (g : ℕ → ℕ → ℚ) : Prop :=
  ∀ m2 m3 : ℕ, (m2, m3) ≠ (0, 0) →
    hyperCatalan m2 m3 =
      (if 0 < m2 then g (m2 - 1) m3 else 0) + (if 0 < m3 then g m2 (m3 - 1) else 0)

theorem main : (∃ g, IsGeode g) ∧ ∀ g, IsGeode g → ∀ n : ℕ, g n n = a n := by
  sorry

end OMA.S_oeis_a383440
