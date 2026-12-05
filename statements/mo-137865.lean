import Mathlib

/-!
# Estimate term in Ramanujan Lost Notebook (classic analytic number theory)

Source: https://mathoverflow.net/questions/137865

Question (quoted): "What I would like to know is the size of the right hand side in
Ramanujan's formula (381) [...] The questions are about the surprising size of the thing. For
$s = 1/2$, formula 380, as a function of $N$ it is still larger than any power of $\log N$.
Note that the construction "generalised superior highly composite numbers" always gives
something smaller than any root $N^\alpha$ for $\alpha > 0$.

Question (A): is there a subinterval of the given $1/2 < s < 1$ for which the right-hand side
of (381) has comparable growth to some $(\log N)^\beta$ for some $0 < \beta < \infty$?

Question (B): how do we get down to the really tiny growth for $s=1$, dominant term
$\log \log N$?"

Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

Model and reading choices:
* Ramanujan's (381) is his asymptotic formula for `σ_s(N) / N^s` at the generalised superior
  highly composite numbers `N`, i.e. at the record values of this ratio; its right-hand side is
  therefore (an approximation to) the maximal order of the ratio. We replace the right-hand side
  by the maximal order itself, `maxOrder s N = max_{n ≤ N} σ_s(n) / n^s`. This avoids the
  Riemann hypothesis and the zeros of `ζ` that appear in the lower-order terms of (381).
* `σ_s(n) = ∑_{d ∣ n} d^s` with real `s` (`ratio s n = σ_s(n) / n^s`; `ratio s 0 = 0`).
* "Comparable growth to `(log N)^β`" is read as `=Θ[atTop]` (big-Theta) as `N → ∞` over the
  naturals.
* "A subinterval of `1/2 < s < 1`" is an open interval `(a, b)` with `1/2 ≤ a < b ≤ 1`, and the
  comparability is asked for every `s` in it, with `β ∈ (0, ∞)` allowed to depend on `s`.
* `main` is Question (A) stated as the yes-claim. Question (B) is a "how" question (about
  methods) and is not formalized.
-/

namespace OMA.S_mo_137865

/-- `σ_s(n) / n^s = (∑_{d ∣ n} d^s) / n^s` for real `s`. -/
noncomputable def ratio (s : ℝ) (n : ℕ) : ℝ :=
  (∑ d ∈ n.divisors, (d : ℝ) ^ s) / (n : ℝ) ^ s

/-- The maximal order `max_{0 ≤ n ≤ N} σ_s(n) / n^s`, standing in for the right-hand side of
Ramanujan's (381). -/
noncomputable def maxOrder (s : ℝ) (N : ℕ) : ℝ :=
  (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ (ratio s)

/-- Question (A) as the yes-claim: on some subinterval `(a, b)` of `[1/2, 1]`, for every `s`
the maximal order of `σ_s(N)/N^s` is `Θ((log N)^β)` for some `β > 0`. -/
theorem main : ∃ a b : ℝ, 1 / 2 ≤ a ∧ a < b ∧ b ≤ 1 ∧
    ∀ s ∈ Set.Ioo a b, ∃ β : ℝ, 0 < β ∧
      maxOrder s =Θ[Filter.atTop] fun N : ℕ => Real.log N ^ β := by
  sorry

end OMA.S_mo_137865
