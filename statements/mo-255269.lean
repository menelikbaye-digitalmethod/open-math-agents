import Mathlib

/-!
# Gaps between sqrt(n-1)-smooth numbers (OEIS A063539)

Source: https://mathoverflow.net/questions/255269
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question considers the numbers `n` all of whose prime factors are at most `sqrt (n - 1)`,
i.e. `1, 8, 12, 16, 18, 24, 27, 30, 32, 36, 40, 45, ...` (OEIS A063539). For `n ≥ 1` this reads
`p * p < n` for every prime `p ∣ n` (`1` is included vacuously).
Formalized: the listed initial terms (all members up to `45`) and the question's observation that the
first 1000 members are below 4000 (at least 1000 members lie in `[1, 3999]`).
NOT formalized: the limiting density, and the question of a finite bound on the gaps.
-/

namespace OMA.S_mo_255269

/-- `n` is `sqrt (n - 1)`-smooth: every prime factor `p` of `n` satisfies `p ^ 2 < n`. -/
def Smooth (n : ℕ) : Prop := 1 ≤ n ∧ ∀ p ∈ n.primeFactors, p * p < n

instance : DecidablePred Smooth := fun n => by unfold Smooth; infer_instance

theorem main :
    (Finset.Icc 1 45).filter Smooth = {1, 8, 12, 16, 18, 24, 27, 30, 32, 36, 40, 45} ∧
    1000 ≤ ((Finset.Icc 1 3999).filter Smooth).card := by
  sorry

end OMA.S_mo_255269
