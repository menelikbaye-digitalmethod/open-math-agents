import Mathlib

/-!
# A391714: growth rate of numerators of convergents built from A072193

Source: https://oeis.org/A391714

Credit: @max-otc

Claim: with c(1), c(2), ... the terms of A072193 (rows of the continued fraction expansions of k/m after the leading 0, for m ≥ 2, 1 ≤ k < m, ordered by m then k, with fractions reduced by Euclid), a(n) is the numerator of the n-th convergent of [0; c(1), ..., c(n)]. The conjecture is that a(n)^(1/n) tends to Lévy's constant exp(π²/(12 log 2)).
Conventions: offset 1; a(n) = h_n with h_0 = 0, h_{-1} = 1, h_n = c(n) h_{n-1} + h_{n-2}, so a(1) = 1, a(2) = 3, a(3) = 4. Lévy's constant is written explicitly as exp(π²/(12 log 2)) because Mathlib has no definition of it.
-/

namespace OMA.S_oeis_a391714

/-- Continued fraction partial quotients of b/a after the leading term, by the Euclidean algorithm (used for k/m with k < m). -/
def cfList (a b : ℕ) : List ℕ :=
  if h : a = 0 then [] else (b / a) :: cfList (b % a) a
termination_by a
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

/-- A prefix of A072193, containing at least N terms (rows for denominators m < N + 2). -/
def prefixList (N : ℕ) : List ℕ :=
  (List.range (N + 2)).flatMap (fun m =>
    (List.range' 1 (m - 1)).flatMap (fun k => cfList k m))

/-- The n-th term of A072193 (offset 1). -/
def c (n : ℕ) : ℕ := (prefixList n).getD (n - 1) 0

/-- Pair (h_n, h_{n-1}) of numerators of convergents of [0; c 1, c 2, ...]. -/
def hp : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 => (c (n + 1) * (hp n).1 + (hp n).2, (hp n).1)

/-- A391714: numerators of the convergents, offset 1. -/
def a (n : ℕ) : ℕ := (hp n).1

/-- Lévy's constant exp(π² / (12 log 2)). -/
noncomputable def levy : ℝ := Real.exp (Real.pi ^ 2 / (12 * Real.log 2))

theorem main : Filter.Tendsto (fun n : ℕ => ((a n : ℝ)) ^ (1 / (n : ℝ))) Filter.atTop (nhds levy) := by
  sorry

end OMA.S_oeis_a391714
