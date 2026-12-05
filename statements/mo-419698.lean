import Mathlib

/-!
# Subsets S with an odd number of permutations of descent set S

Source: https://mathoverflow.net/questions/419698
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

For a permutation w = a_1 ... a_n the descent set is D(w) = {1 <= i <= n-1 : a_i > a_{i+1}},
beta_n(S) is the number of permutations of {1, ..., n} (here: of the list [0, ..., n-1],
an order-isomorphic relabelling) with D(w) = S, and f(n) is the number of subsets S of
{1, ..., n-1} with beta_n(S) odd. The question lists the values of f(n) computed by the
author; we formalize the listed values f(1), ..., f(6) = 1, 2, 2, 8, 8, 16 only
(computed here from the definition, not assumed). The remaining listed values, the
search for a formula and the sets g(n) are not formalized.
-/

namespace OMA.S_mo_419698

/-- Descent set of a list `l = [a_1, ..., a_n]` (1-indexed positions): the `i ∈ [1, n-1]`
with `a_i > a_{i+1}`. -/
def descSet (l : List ℕ) : Finset ℕ :=
  (Finset.Icc 1 (l.length - 1)).filter fun i => l.getD i 0 < l.getD (i - 1) 0

/-- Number of permutations of `{0, ..., n-1}` (as lists) with descent set `S`. -/
def beta (n : ℕ) (S : Finset ℕ) : ℕ :=
  (((List.range n).permutations').filter fun l => decide (descSet l = S)).length

/-- Number of subsets `S ⊆ {1, ..., n-1}` with `beta n S` odd. -/
def f (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (n - 1)).powerset.filter fun S => Odd (beta n S)).card

theorem main : f 1 = 1 ∧ f 2 = 2 ∧ f 3 = 2 ∧ f 4 = 8 ∧ f 5 = 8 ∧ f 6 = 16 := by
  sorry

end OMA.S_mo_419698
