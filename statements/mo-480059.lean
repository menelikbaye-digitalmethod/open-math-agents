import Mathlib

/-!
# Assumptions Wald's second equation?

Source: https://mathoverflow.net/questions/480059
Credit: @Aryan-Poonacha

The question: Let (X_n) be an i.i.d. sequence of random variables and N an ℕ_0-valued random
variable. Let X_1 ∈ L^2 and N ∈ L^1. Let S_n = X_1 + ... + X_n, σ^2 = Var(X_1), μ = E[X_1]. Wald's
second equation reads E[(S_N - Nμ)^2] = σ^2 E[N]. It holds if N is a stopping time for the natural
filtration. The first ask, stated here:

  Now I have seen that it should also hold, if one only requires that (X_k)_{k ≥ n+1} and {N = n}
  are independent for all n ∈ ℕ_0. Is this true?

Answer stated: no. The statement is the negation of the claim as asked.

How the question is encoded:
- The sequence is indexed from 0: `X 0` is the X_1 of the question, so S_N is the sum of `X k`
  over k < N, and the tail (X_k)_{k ≥ n+1} of the question is the sequence j ↦ `X (n + j)`.
- i.i.d.: `iIndepFun X P`, and every `X k` has the law of `X 0`.
- X_1 ∈ L^2 is `MemLp (X 0) 2 P`; N ∈ L^1 is integrability of N.
- The tail and the event {N = n} are independent: for every measurable set B of real sequences,
  P(N = n and tail ∈ B) = P(N = n) P(tail ∈ B). This is required for every n ≥ 0.
- μ is the integral of `X 0`, and σ^2 is the integral of (X 0 - μ)^2.

Left out: the follow-up asks, why σ(X_1, ..., X_{k-1}, {N=0}, ..., {N=k-1}) and X_k should be
independent, which are requests for an explanation.

The question had no answer, no accepted answer and no comments when read (2026-11-29 UTC). The
answer and the proof given for this statement are this submission's own, not taken from the source.
-/

namespace OMA.S_mo_480059

open MeasureTheory ProbabilityTheory

theorem main :
    ¬ (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → ℝ) (N : Ω → ℕ),
      (∀ k, Measurable (X k)) →
      Measurable N →
      iIndepFun X P →
      (∀ k, Measure.map (X k) P = Measure.map (X 0) P) →
      MemLp (X 0) 2 P →
      Integrable (fun ω => (N ω : ℝ)) P →
      (∀ (n : ℕ) (B : Set (ℕ → ℝ)), MeasurableSet B →
        P {ω | N ω = n ∧ (fun j : ℕ => X (n + j) ω) ∈ B} =
          P {ω | N ω = n} * P {ω | (fun j : ℕ => X (n + j) ω) ∈ B}) →
      let m : ℝ := ∫ ω, X 0 ω ∂P
      (∫ ω, ((∑ k ∈ Finset.range (N ω), X k ω) - (N ω : ℝ) * m) ^ 2 ∂P) =
        (∫ ω, (X 0 ω - m) ^ 2 ∂P) * (∫ ω, (N ω : ℝ) ∂P)) := by
  sorry

end OMA.S_mo_480059
