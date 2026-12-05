import Mathlib

/-!
# MathOverflow 453387

Source: https://mathoverflow.net/questions/453387

Find all functions `f` on the positive integers with `f (f n) = a * n` for every `n`.

For `a = 1` these are exactly the involutions. For `a ≥ 2` the answer (YCor) is that
the solutions correspond to the pairs `(M, u)` where `M` is a set of positive integers
not divisible by `a` and `u` is a bijection from `M` onto the remaining integers not
divisible by `a`; the solution attached to `(M, u)` is `f (a ^ m * x) = a ^ m * u x` and
`f (a ^ m * u x) = a ^ (m + 1) * x` for `x ∈ M`. In particular the asker's guess
(identity or 2-cycles only) is far from complete. Functions are modelled as `ℕ → ℕ`;
only their values at positive integers matter.
-/

namespace OMA.S_mo_453387

theorem main : ∀ (a : ℕ), 2 ≤ a → ∀ f : ℕ → ℕ,
    ((∀ n, 0 < n → 0 < f n ∧ f (f n) = a * n) ↔
      ∃ (M : Set ℕ) (u : ℕ → ℕ), (∀ x ∈ M, ¬ a ∣ x) ∧
        Set.BijOn u M {y | ¬ a ∣ y ∧ y ∉ M} ∧
        ∀ m : ℕ, ∀ x ∈ M, f (a ^ m * x) = a ^ m * u x ∧ f (a ^ m * u x) = a ^ (m + 1) * x) := by
  sorry

end OMA.S_mo_453387
