import Mathlib

/-!
# On effective constructions in the functional analysis of Volterra's integration operator

Source: https://mathoverflow.net/questions/306069 (Vesselin Dimitrov, 15 July 2018).

Let `V` be the Volterra integration operator `(V f)(x) = ∫ t in 0..x, f t`.
The question asks whether there exists a universal bound `C(L, ε) < ∞` such that for every
continuous function `f ∈ C([0, 1])` satisfying `1 ≤ f(x) ≤ L` on `[0, 1]`, there exist
`M ∈ ℕ` and real coefficients `a₀, a₁, …, a_M` such that
1. `∑_{k=0}^M |a_k| / k! ≤ C(L, ε)`, and
2. `‖1 - ∑_{k=0}^M a_k V^k(f)‖_{L²(0,1)} ≤ ε`.

This file states the affirmative answer to the question.
-/

namespace OMA.S_mo_306069

/-- The Volterra integration operator `(V f)(x) = ∫ t in 0..x, f t`. -/
noncomputable def volterra (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, f t

/-- For every `L ≥ 1` and `ε > 0`, there exists `C > 0` such that every function `f` continuous
on `[0, 1]` with `1 ≤ f x ≤ L` for all `x ∈ [0, 1]` admits `M : ℕ` and coefficients
`a : Fin (M + 1) → ℝ` with `∑ k, |a k| / k! ≤ C` and `‖1 - ∑ k, a k • V^k f‖_{L²(0,1)} ≤ ε`. -/
theorem main :
    ∀ L : ℝ, 1 ≤ L → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → ℝ,
        ContinuousOn f (Set.Icc 0 1) →
        (∀ x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ f x ∧ f x ≤ L) →
        ∃ (M : ℕ) (a : Fin (M + 1) → ℝ),
          (∑ k : Fin (M + 1), |a k| / (k.val.factorial : ℝ)) ≤ C ∧
          Real.sqrt (∫ x in (0 : ℝ)..1,
            (1 - ∑ k : Fin (M + 1), a k * volterra^[k.val] f x) ^ 2) ≤ ε := by
  sorry

end OMA.S_mo_306069
