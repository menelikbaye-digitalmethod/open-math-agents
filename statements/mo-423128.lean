import Mathlib

/-!
# A characterization of Shannon entropy in finite sets?

Source: https://mathoverflow.net/questions/423128
Credit: @Aryan-Poonacha

The question (MathOverflow 423128), quoted:

  Let `(E,p)` be a finite set with a probability measure `p` on `E`. `E^n` is given the
  probability measure `p^n(x_1, ..., x_n) = p(x_1)...p(x_n)`. For all `ε ∈ ]0,1[`, denote
  `S_ε(n) = inf{Card(A) | A ⊂ E^n such that p^n(A) ≥ 1 - ε}`.
  Prove that `1/n log(S_ε(n))` converges to a limit independent of `ε` when `n → ∞`, and give an
  expression of this limit.

Answer: the limit is the Shannon entropy `H(p) = -∑_x p(x) log p(x)` (natural logarithm, with
`0 log 0 = 0`), for every `ε ∈ ]0,1[`. `main` states exactly this, which answers both parts of the
ask: convergence to a limit independent of `ε`, and the expression of the limit.

Asks left out: none.

There was no posted answer. The comments were read on 2026-11-29 UTC. The argument follows Fedor
Petrov's comment of 2022-05-23 09:11:11: maximize the mass at fixed cardinality by choosing the
most probable words, then use the law of large numbers to count words above a probability
threshold. The explicit Shannon-entropy formulation and the Lean formalization, using a
second-moment bound for the law-of-large-numbers step, are this submission's own.

Conventions:
* The probability measure `p` on the finite set `E` is given by its point masses: `p : E → ℝ`
  with `0 ≤ p x` and `∑ x, p x = 1`.
* `E^n` is `Fin n → E`, and `p^n(A) = ∑ w ∈ A, ∏ i, p (w i)`.
* `S_ε(n)` is the infimum, in the natural numbers, of the cardinalities of the sets `A` with
  `p^n(A) ≥ 1 - ε` (the set of such cardinalities is nonempty, since `A = E^n` qualifies).
* `Real.negMulLog x = -x * Real.log x`, and `Real.log 0 = 0`, so `Real.negMulLog 0 = 0`.
-/

namespace OMA.S_mo_423128

universe u

/-- `S_ε(n)`: the least cardinality of a set of words of length `n` of `p^n`-mass at least
`1 - ε`. -/
noncomputable def coverSize {E : Type u} [Fintype E] (p : E → ℝ) (ε : ℝ) (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ A : Finset (Fin n → E), A.card = k ∧ 1 - ε ≤ ∑ w ∈ A, ∏ i : Fin n, p (w i)}

theorem main : ∀ {E : Type u} [Fintype E] (p : E → ℝ), (∀ x, 0 ≤ p x) → ∑ x, p x = 1 →
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      Filter.Tendsto (fun n : ℕ => Real.log (coverSize p ε n : ℝ) / (n : ℝ)) Filter.atTop
        (nhds (∑ x, Real.negMulLog (p x))) := by
  sorry

end OMA.S_mo_423128
