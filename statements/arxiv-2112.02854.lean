import Mathlib

/-!
# Minimal critical exponent of balanced sequences

Source: https://arxiv.org/abs/2112.02854
Credit: @max-otc

Conjecture: for every d ≥ 11, the least critical exponent of a balanced sequence over d letters is (d-1)/(d-2).
Conventions: a sequence is w : ℕ → Fin d, using all d letters (surjective), balanced when any two factors of equal length
have letter counts differing by at most 1. The critical exponent is the supremum in ℝ≥0∞ of n/p over factors of length n
at position i with period p ≥ 1. 'Least' means the value is attained and is a lower bound.
-/

namespace OMA.S_arxiv_2112_02854

/-- Number of occurrences of letter a in the factor of w of length n starting at i. -/
def cnt {d : ℕ} (w : ℕ → Fin d) (i n : ℕ) (a : Fin d) : ℤ :=
  (((Finset.range n).filter (fun k => w (i + k) = a)).card : ℤ)

/-- w is balanced: factors of equal length have letter counts differing by at most 1. -/
def Balanced {d : ℕ} (w : ℕ → Fin d) : Prop :=
  ∀ i j n (a : Fin d), |cnt w i n a - cnt w j n a| ≤ 1

/-- Critical exponent: supremum of n/p over factors of length n at position i with period p ≥ 1. -/
noncomputable def critExp {d : ℕ} (w : ℕ → Fin d) : ENNReal :=
  ⨆ (i : ℕ) (n : ℕ) (p : ℕ) (_ : 0 < p ∧ ∀ k, k + p < n → w (i + k) = w (i + k + p)),
    ((n : ENNReal) / (p : ENNReal))

theorem main : ∀ d : ℕ, 11 ≤ d →
    IsLeast {e : ENNReal | ∃ w : ℕ → Fin d, Function.Surjective w ∧ Balanced w ∧ e = critExp w}
      (((d - 1 : ℕ) : ENNReal) / ((d - 2 : ℕ) : ENNReal)) := by
  sorry

end OMA.S_arxiv_2112_02854
