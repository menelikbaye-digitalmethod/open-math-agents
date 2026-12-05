import Mathlib
/-!
# Compressed sensing / compressive sensing: what is the lower bound on dimension of the measurement matrix?
Source: https://mathoverflow.net/questions/434929
Credit: @Aryan-Poonacha
What is the ”smallest” dimension $m$ to allow full recovery of ${\bf x}$, as related to the simple ”sparsity measure” (i.e. 90% of entries are zero) of ${\bf x}$?
No accepted answer on 2026-11-29. The answer and proof are this submission’s own.
Left out: The request for references.
Full recovery means one real matrix distinguishes every pair of signals with at most k nonzero entries.
Only measurement dimensions strictly below the ambient dimension are admitted.
-/
namespace OMA.S_mo_434929

theorem main : ∀ (n k : ℕ),
    let dims : Set ℕ := {m | m < n ∧ ∃ M : Matrix (Fin m) (Fin n) ℝ,
      Set.InjOn M.mulVec {x : Fin n → ℝ | (Function.support x).ncard ≤ k}}
    if 2 * k < n then IsLeast dims (2 * k) else dims = ∅ := by
  sorry

end OMA.S_mo_434929
