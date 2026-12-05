import Mathlib

/-!
# Difference set of a full interval
The question points out that A = {1,...,n} obstructs sublinear bounds for
|A-A|. For every positive n, its difference set is exactly the integer
interval from 1-n to n-1.

Source: https://mathoverflow.net/questions/121037
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

open scoped Pointwise

namespace OMA.S_mo_121037

theorem main : ∀ n : ℤ, 1 ≤ n →
    (Finset.Icc 1 n - Finset.Icc 1 n : Finset ℤ) = Finset.Icc (1-n) (n-1) := by sorry

end OMA.S_mo_121037