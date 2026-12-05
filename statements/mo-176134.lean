import Mathlib

/-!
# Maximal inequalities for square of partial sums

Source: https://mathoverflow.net/questions/176134
Credit: @pankajarm

What is stated: for independent fair signs X_1, ..., X_N (the simplest bounded, mean-zero, iid
sequence, which is also a function of a two-state irreducible aperiodic Markov chain) with partial
sums S_n, the quantity M_N = E sup_{n <= N} |S_n^2 - E S_n^2| the asker wants to bound by C sqrt N
satisfies (first part) N / 5 <= M_N for every N >= 4, and hence (second part) there is NO constant C
with M_N <= C sqrt N for all N. So the bound the asker hopes for, and says follows from Doob's
inequality in the iid case, is false already for iid signs: the true order is N.
Reading choices: the probability space is the uniform measure on sign patterns `Fin N → Bool`, so
`E N f` is the average of `f` over the 2^N patterns; `X b` is +1 or -1; `S N ω n` is the sum of the
first n signs; the supremum runs over n = 0, ..., N, and the centring E S_n^2 is the literal
average `E N (fun ω' => S N ω' n ^ 2)` (its value is n).
Asks left out: the general Markov-chain setting and the search for a correct non-asymptotic
inequality (Doob gives order N, which the lower bound shows is sharp for iid signs).
How it is settled: refuted, in the proof file, by the pointwise bound
1 + cos(pi x) <= 5 |x^2 - 1| and the exact formulas E S_N^2 = N, E cos(t S_N) = (cos t)^N.
-/

namespace OMA.S_mo_176134

/-- The sign carried by a coin flip. -/
def X (b : Bool) : ℝ := if b then 1 else -1

/-- The partial sum of the first `n` signs of the pattern `ω`. -/
def S (N : ℕ) (ω : Fin N → Bool) (n : ℕ) : ℝ := ∑ i : Fin N, if i.val < n then X (ω i) else 0

/-- Expectation under the uniform measure on sign patterns of length `N`. -/
noncomputable def E (N : ℕ) (f : (Fin N → Bool) → ℝ) : ℝ := (∑ ω : Fin N → Bool, f ω) / 2 ^ N

/-- The expected maximal deviation `E sup_{n ≤ N} |S_n^2 - E S_n^2|`. -/
noncomputable def M (N : ℕ) : ℝ :=
  E N (fun ω => (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
    (fun n => |S N ω n ^ 2 - E N (fun ω' => S N ω' n ^ 2)|))

theorem main : (∀ N : ℕ, 4 ≤ N → (N : ℝ) / 5 ≤ M N) ∧
    ¬ ∃ C : ℝ, ∀ N : ℕ, M N ≤ C * Real.sqrt N := by sorry

end OMA.S_mo_176134
