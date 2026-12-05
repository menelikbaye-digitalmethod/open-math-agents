import Mathlib

/-! # Dependence can prevent sample covariance concentration
On four equally likely outcomes let X take the values 1, -1, 0, 0. Its mean
is zero and variance is 1/2. Let every sample equal the same X: the variables
are bounded, have the same distribution and are maximally dependent. For any
sample size the uncentered empirical second moment differs from the population
variance by exactly 1/2. Thus dependence assumptions are essential for general
concentration results; this does not address mixing hypotheses.
Source: https://mathoverflow.net/questions/421235
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_421235

def sample (w : Fin 4) : ℝ := if w.val = 0 then 1 else if w.val = 1 then -1 else 0

theorem main :
  ((∑ w : Fin 4, sample w) / 4 = 0) ∧
  ((∑ w : Fin 4, (sample w)^2) / 4 = 1/2) ∧
  ∀ (n : ℕ) (w : Fin 4),
    |(∑ _i : Fin (n+1), (sample w)^2) / (n+1 : ℝ) - 1/2| = 1/2 := by sorry

end OMA.S_mo_421235