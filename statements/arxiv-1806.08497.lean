import Mathlib

/-!
# Exponential moments and tail of the rate one pure birth process (in terms of its geometric law)

Source: https://arxiv.org/abs/1806.08497 (M. Holmes, E. Perkins, On the range of lattice models in high
dimensions, Lemma 9.1 (label pbirth) in the verification of the conditions for the voter model;
numbering may differ between versions)

> Lemma. Let M_t denote a rate one pure birth process with M_0 = 1. Then for all t, λ ≥ 0
> satisfying λ < −ln(1 − e^{−t}),
>   E[e^{λ M_t}] = (1 + e^{t−λ} − e^t)^{−1},
> and so if λ_0 = −ln(1 − e^{−2})/2, there is a C such that
>   P(M_2 ≥ N) ≤ C e^{−λ_0 N}  for all N > 0.

What is stated: a variant of this lemma in which the process is replaced by its law. It is a standard
fact (Yule process; this is the fact the paper quotes from Grimmett–Stirzaker) that M_t is geometric
with parameter e^{−t}: P(M_t = k + 1) = e^{−t} (1 − e^{−t})^k for k = 0, 1, 2, ... . This fact is NOT
proved or stated here; it is built into the definition `law`. With this law, `main` states both
conclusions of the lemma:
(1) for t, λ ≥ 0 with λ < −ln(1 − e^{−t}), the series Σ_k e^{λ(k+1)} P(M_t = k+1) converges to
    (1 + e^{t−λ} − e^t)^{−1};
(2) there is C with P(M_2 ≥ N) ≤ C e^{−λ_0 N} for every integer N ≥ 1 (N = m + 1 below), where
    P(M_2 ≥ m + 1) = Σ_k P(M_2 = m + k + 1). The source allows real N > 0; only integer N is stated.

Conventions: `law t k` is P(M_t = k + 1). At t = 0 the paper's bound −ln(1 − e^{−0}) is +∞ (no
constraint on λ), whereas `Real.log 0 = 0` in Mathlib; hence the hypothesis is written
`t = 0 ∨ λ < -Real.log (1 - Real.exp (-t))`. Convergence is expressed with `HasSum` (not `tsum`), so
that summability is part of the claim.
-/

namespace OMA.S_arxiv_1806_08497

/-- P(M_t = k + 1) for the rate one pure birth process started at 1 (geometric law, parameter e^{-t}). -/
noncomputable def law (t : ℝ) (k : ℕ) : ℝ := Real.exp (-t) * (1 - Real.exp (-t)) ^ k

theorem main :
    (∀ t l : ℝ, 0 ≤ t → 0 ≤ l → (t = 0 ∨ l < -Real.log (1 - Real.exp (-t))) →
      HasSum (fun k : ℕ => Real.exp (l * (k + 1)) * law t k)
        (1 + Real.exp (t - l) - Real.exp t)⁻¹) ∧
    (∃ C : ℝ, ∀ m : ℕ, ∃ s : ℝ, HasSum (fun k : ℕ => law 2 (m + k)) s ∧
      s ≤ C * Real.exp (-(-Real.log (1 - Real.exp (-2)) / 2) * (m + 1))) := by
  sorry

end OMA.S_arxiv_1806_08497
