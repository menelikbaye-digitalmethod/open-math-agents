import Mathlib

/-!
# Essentially anti-Cauchy functions

Source: https://mathoverflow.net/questions/331560
Credit: @Aryan-Poonacha

The question: Call a function f : ℝ+ → ℝ essentially C^∞ if there exists a sequence
f_n (n ≥ 0) such that each f_n is differentiable a.e., f_0 = f a.e., and f_n' is
equal to f_{n+1} a.e. Two associated sequences of the same f agree a.e., so f
determines the classes of the f_n. Call an essentially C^∞ function h essentially
anti-Cauchy if for every M > 0 there exists some N > 0 such that |h'| > M a.e. on
(N, ∞]. For every subset S of the naturals, does there exist an essentially C^∞
function f such that f_n is essentially anti-Cauchy exactly when n is in S?

Answer stated: yes.

How the question is encoded:
- A function on ℝ+ is a function `ℝ → ℝ` looked at on `Set.Ioi 0`; a.e. means almost
  everywhere for Lebesgue measure on that half-line.
- `g` is an associated sequence of `f`: `g 0 = f` a.e., and for every `n`, at almost
  every `x` the function `g n` has a derivative at `x` and it equals
  `g (n + 1) x`. This gives that `f` is essentially C^∞, and so is every `g n`, with
  the shifted sequence.
- `g n` is essentially anti-Cauchy: for every `M > 0` there is `N > 0` with
  `M < |deriv (g n) x|` for almost every `x > N`. Here `deriv (g n)` is the
  derivative h' of h = f_n; it equals `g (n + 1)` almost everywhere.
- Exactly when: an equivalence, for every natural number `n`.

There are no asks left out.

The question had no posted answer when read on 2026-11-29 UTC. The comments were read
on 2026-11-29 and discuss only the definition. No comment gives the affirmative
answer or the construction formalized by the proof. The answer and the proof are
this submission's own.
-/

namespace OMA.S_mo_331560

open Filter MeasureTheory

theorem main :
    ∀ S : Set ℕ, ∃ (f : ℝ → ℝ) (g : ℕ → ℝ → ℝ),
      (∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), g 0 x = f x) ∧
      (∀ n : ℕ, ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        HasDerivAt (g n) (g (n + 1) x) x) ∧
      (∀ n : ℕ, n ∈ S ↔
        ∀ M : ℝ, 0 < M → ∃ N : ℝ, 0 < N ∧
          ∀ᵐ x ∂(volume.restrict (Set.Ioi N)), M < |deriv (g n) x|) := by
  sorry

end OMA.S_mo_331560
