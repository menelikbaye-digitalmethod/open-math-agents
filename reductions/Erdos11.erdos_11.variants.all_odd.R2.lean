import FormalConjectures.ErdosProblems.«11»

-- Reduction Erdos11.erdos_11.variants.all_odd.R2 of Erdős Problem 11 (every odd n > 1)
-- Credit: @LordMike
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Erdős 11 for every odd `n > 1`: a verified range and the open tail

The target asks that every odd `n > 1` be a squarefree number plus a power of `2`.

* `H1` (finite, kernel-checked): the claim for every odd `1 < n < 2 ^ 24`. A step proof checks it
  with a bitset sieve of the odd non-squarefree numbers below `2 ^ 24`, evaluated by the kernel.
  This extends the merged range `n < 10 ^ 7` (`finite_bound1`) to `n < 16777216`. The literature
  reports a computer check up to `2 ^ 50` (`finite_bound2`); `H1` is a smaller range, checked
  inside Lean.
* `H2` (open): the claim for every odd `n ≥ 2 ^ 24`.

`main` splits on `n < 2 ^ 24`. This is a downward split by range: `H2` is the open part of the
problem and is equivalent to it given `H1`, so the progress is only the verified range.
-/

namespace OMA.R_Erdos11_erdos_11_variants_all_odd_R2

/-- Every odd `n` with `1 < n < 2 ^ 24` is a squarefree number plus a power of `2`. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → n < 2 ^ 24 → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

/-- Every odd `n ≥ 2 ^ 24` is a squarefree number plus a power of `2`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 2 ^ 24 ≤ n → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

theorem main : H1 → H2 → type_of% @Erdos11.erdos_11.variants.all_odd := by
  intro h1 h2 n hn hn'
  by_cases h : n < 2 ^ 24
  · exact h1 n hn hn' h
  · exact h2 n hn (by omega)

end OMA.R_Erdos11_erdos_11_variants_all_odd_R2
