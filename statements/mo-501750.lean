import Mathlib

/-! # A question on the spectral large sieve
Source: https://mathoverflow.net/questions/501750

The squared-norm convention in the source makes the scaling objection
inapplicable. Instead, both expressions fail without a spectral cutoff.
We isolate a single level and character whose basis is infinite, as is the
case for level one with trivial character. `ι` indexes that basis and `a`
records its normalized Hecke eigenvalues; the required spectral properties
are explicitly the hypotheses `Infinite ι` and `a i 1 = 1`.
For every positive X the same unit coefficient sequence makes the summands
in (1) and the inner summands in (2) identically 1. Both sums fail to converge,
and their finite partial expressions exceed every finite real bound.
Thus no finite bound, in particular no constant times (Q^3 + X) times the
squared coefficient norm, can apply to the untruncated sums as written.
-/
namespace OMA.S_mo_501750

theorem main :
    ∀ (ι : Type) [Infinite ι] (a : ι → ℕ → ℂ),
      (∀ i, a i 1 = 1) →
      ∀ X : ℕ, 1 ≤ X →
      ∃ α : ℕ → ℂ, (∀ n ≠ 1, α n = 0) ∧
        (∑ n ∈ Finset.Icc 1 X, ‖α n‖ ^ 2) = 1 ∧
        ¬ Summable (fun i => ‖∑ n ∈ Finset.Icc 1 X, α n * a i n‖ ^ 2) ∧
        ¬ Summable (fun i => ∑ n ∈ Finset.Icc 1 X, α n * a i n) ∧
        (∀ M : ℝ, ∃ s : Finset ι,
          M < ∑ i ∈ s, ‖∑ n ∈ Finset.Icc 1 X, α n * a i n‖ ^ 2 ∧
          M < ‖∑ i ∈ s, ∑ n ∈ Finset.Icc 1 X, α n * a i n‖ ^ 2) := by
  sorry

end OMA.S_mo_501750
