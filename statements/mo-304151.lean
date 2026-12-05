import Mathlib

/-!
# Bounds for two sums of products of binomial coefficients

Source: https://mathoverflow.net/questions/304151
Question by pnr (2018). The two constants are requested separately.

We read the displayed bounds uniformly over k ≤ n. The constants are
independent of k and the threshold in n may depend on ε.
The original post does not specify whether k is fixed before the limit.
For each fixed k ≥ 1, the first sum instead has sharp shift 1 - 1/(2k).
For the second sum Max Alekseyev gives the fixed-k shift 1 in his answer
https://mathoverflow.net/a/404399. For k = 0 each bound is an equality.
The upper arguments need not be integers even in the first summand, so all
binomial coefficients are the usual falling-factorial polynomials.
-/

namespace OMA.S_mo_304151

noncomputable def firstSum (n k : ℕ) : ℝ :=
  ∑ s ∈ Finset.range (k+1),
    Ring.choose (2*(n:ℝ)-(s:ℝ)/2) s *
    Ring.choose (2*(n:ℝ)-3*(s:ℝ)/2) (k-s)

noncomputable def secondSum (n k : ℕ) : ℝ :=
  ∑ s ∈ Finset.range (k+1),
    Ring.choose (2*(n:ℝ)-(s:ℝ)) s *
    Ring.choose (2*(n:ℝ)-(s:ℝ)) (k-s)

def bounds (S : ℕ → ℕ → ℝ) (a ε : ℝ) (n k : ℕ) : Prop :=
  Ring.choose (4*(n:ℝ)-(a+ε)*(k:ℝ)) k ≤ S n k ∧
  S n k ≤ Ring.choose (4*(n:ℝ)-(a-ε)*(k:ℝ)) k

def hasUniformShift (S : ℕ → ℕ → ℝ) : Prop :=
  ∃ a : ℝ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≤ n, bounds S a ε n k

theorem main : hasUniformShift firstSum ∧ hasUniformShift secondSum := by
  sorry

end OMA.S_mo_304151
