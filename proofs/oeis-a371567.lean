import OMAStatements.S_oeis_a371567
import Mathlib

open OMA.S_oeis_a371567

-- Problem: oeis-a371567, A(n,0) = A258173(n+1) for the array A(n,k) = A(n-1,k+1) + (k+1) Sum_{j<=k} A(n-1,j)
-- Upstream: formal-conjectures statements/oeis-a371567.lean:0 (declaration main)
-- Credit: @oceancheol (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- Status of the mathematics: the OEIS entry A371567 lists the statement as a conjecture
-- (M. Kurkov, 2024). With A258173 defined, as in the statement file, by the weighted Dyck path
-- recursion (walk), the claim follows from a short path decomposition; I did not find a written
-- proof in the entry (quick check only) and claim no more than this elementary argument.
--
-- Proof idea. The array is the walk function right after an up-step:
-- table n k = walk n (k + 1) true. Indeed walk (u + 1) h false, the weight after a down-step at
-- height h, is the sum over j <= h of walk u (j + 1) true (go down to height j, then up), and
-- walk (n + 1) (k + 1) true = walk n (k + 2) true + (k + 1) * walk (n + 1) k false is then the
-- recurrence of the array. Finally a (n + 1) = walk (n + 1) 0 false = walk n 1 true.

namespace OMA.A371567

theorem walk_zero_false (h : ℕ) : walk 0 h false = 1 := by
  induction h with
  | zero => rw [walk]
  | succ h ih =>
    rw [walk, ih]
    simp

theorem walk_zero_true (h : ℕ) : walk 0 (h + 1) true = h + 1 := by
  rw [walk, walk_zero_false]
  simp

/-- After a down-step the remaining weight is a sum over the height at which the next up-step
is taken. -/
theorem walk_false (u h : ℕ) :
    walk (u + 1) h false =
      ∑ j ∈ Finset.range (h + 1), walk u (j + 1) true := by
  induction h with
  | zero =>
    rw [walk]
    simp
  | succ h ih =>
    rw [walk, ih, Finset.sum_range_succ (n := h + 1)]
    simp
    ring

theorem table_eq (n : ℕ) :
    ∀ k : ℕ, table n k = walk n (k + 1) true := by
  induction n with
  | zero =>
    intro k
    rw [walk_zero_true, table]
  | succ n ih =>
    intro k
    rw [table, walk, walk_false, ih (k + 1)]
    have h : ∑ j ∈ Finset.range (k + 1), table n j =
        ∑ j ∈ Finset.range (k + 1), walk n (j + 1) true :=
      Finset.sum_congr rfl (fun j _ => ih j)
    rw [h]
    simp

end OMA.A371567

theorem OMA.solution : type_of% @OMA.S_oeis_a371567.main := by
  intro n
  rw [OMA.A371567.table_eq n 0]
  unfold a
  rw [walk]
