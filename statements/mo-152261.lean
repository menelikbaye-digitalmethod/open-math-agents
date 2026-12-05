import Mathlib

/-! # On a weighted sum in a lemma for sieve methods
https://mathoverflow.net/questions/152261

Already in sieve dimension one, no implied constant works uniformly. We prove
this independently of the arithmetic coefficients `a` (in particular for
`a d = μ(d)^2 g(d)`) and for every positive singular series `S`. Fixed sieve
parameters including L can thus be absorbed into C. The test weights have
|G|+|G'| ≤ 1 on their smooth pieces, with bounded values also at the cuts.
-/
namespace OMA.S_mo_152261
open Set

theorem main : ∀ (a : ℕ → ℝ) (S C : ℝ), 0 < S → 0 ≤ C → ∀ Z : ℕ,
  ∃ z : ℕ, Z < z ∧ 1 < z ∧ ∃ (G : ℝ → ℝ) (cuts : Finset ℝ),
    (∀ x, |G x| ≤ 1) ∧ (∀ x ∉ cuts, ContDiffAt ℝ 1 G x ∧ |G x| + |deriv G x| ≤ 1) ∧
    C * S < |(∑ d ∈ (Finset.range z).erase 0, a d * G (Real.log d / Real.log z)) -
      S * Real.log z * (∫ x in (0:ℝ)..1, G x)| := by sorry
end OMA.S_mo_152261
