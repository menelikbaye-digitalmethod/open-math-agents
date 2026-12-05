import Mathlib

open Filter

namespace OMA.S_mo_152929

/-- Proportion among primes at most `N` for which the order of 2 is less
than `κ * p`. The exceptional prime 2 is omitted from the numerator. -/
noncomputable def proportion (κ : ℝ) (N : ℕ) : ℝ :=
  ({p : ℕ | p ≤ N ∧ p.Prime ∧ p ≠ 2 ∧
    (orderOf (2 : ZMod p) : ℝ) < κ * (p : ℝ)}.ncard : ℝ) /
    ({p : ℕ | p ≤ N ∧ p.Prime}.ncard : ℝ)

/-- The positive and finite liminf asked for on MathOverflow, assuming the
natural densities in the question exist. The extended codomain allows
an infinite liminf to be distinguished from a finite one.
Source: https://mathoverflow.net/questions/152929/on-the-multiplicative-order-of-2-mod-primes-ii -/
theorem main :
    ∀ density : ℝ → ℝ,
      (∀ κ ∈ Set.Ioo (0 : ℝ) 1, Tendsto (proportion κ) atTop (nhds (density κ))) →
      let α := Filter.liminf (fun κ => ENNReal.ofReal (density κ / κ))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      0 < α ∧ α < ⊤ := by
  sorry

end OMA.S_mo_152929
