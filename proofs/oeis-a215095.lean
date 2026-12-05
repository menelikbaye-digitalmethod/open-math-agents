import OMAStatements.S_oeis_a215095
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.NormNum

/-!
Original proof by @jatin6.
Ratushnyak defined the greedy sequence and Scambler proposed its generating
function. The proof locates each threshold between consecutive Jacobsthal
numbers and shows that the greedy construction skips none of them.
-/

open OMA.S_oeis_a215095

namespace OMA.A215095

private theorem jacMono : Monotone jac :=
  monotone_nat_of_le_succ fun | 0 => by decide | _+1 => Nat.le_add_right _ _

/-- The two bounds identify the first permissible Jacobsthal number.
The explicit candidate also proves that the minimizing set is nonempty. -/
private theorem nextInGap (j x y : ℕ) (lo : jac j ≤ x + y) (hi : x + y < jac (j+1)) :
    y < nextTerm x y ∧ nextTerm x y + x = jac (j+1) := by
  have hmem : jac (j+1) - x ∈ {k : ℕ | y < k ∧ ∃ i : ℕ, k + x = jac i} := ⟨by omega, j+1, by omega⟩
  have upper := Nat.sInf_le hmem
  obtain ⟨hy, i, he⟩ := Nat.sInf_mem ⟨_, hmem⟩
  have hj : j < i := by
    by_contra! hir
    have := jacMono hir
    omega
  have := jacMono (show j + 1 ≤ i by omega)
  exact ⟨hy, show sInf _ + x = _ by omega⟩

private theorem greedy (n : ℕ) :
    a n ≤ a (n+1) ∧ a (n+1) ≤ jac (n+2) ∧
    a (n+1) < a (n+2) ∧ a (n+2) + a n = jac (n+3) := by
  induction n with
  | zero => exact ⟨by decide, by decide, nextInGap 2 0 1 (by decide) (by decide)⟩
  | succ n ih =>
    obtain ⟨hm, hu, hs, he⟩ := ih
    have : 1 ≤ jac (n+2) := jacMono (show 1 ≤ n+2 by omega)
    have hj : jac (n+4) = jac (n+3) + 2*jac (n+2) := rfl
    exact ⟨hs.le, show a (n+2) ≤ jac (n+3) by omega, nextInGap (n+3) (a (n+1)) (a (n+2)) (by omega) (show _ < jac (n+4) by omega)⟩

end OMA.A215095

open OMA.A215095 in
theorem OMA.solution : type_of% @OMA.S_oeis_a215095.main := by
  have h2 : a 2 = 3 := (greedy 0).2.2.2
  have h3 := (greedy 1).2.2.2
  change a 3 + 1 = 5 at h3
  intro n
  rcases n with _ | _ | _ | _ | n
  all_goals norm_num [denominatorProduct, h2, show a 3 = 4 by omega, show a 1 = 1 from rfl, show a 0 = 0 from rfl]
  have := (greedy n).2.2.2
  have : a (n+3) + a (n+1) = jac (n+4) := (greedy (n+1)).2.2.2
  have : a (n+4) + a (n+2) = jac (n+5) := (greedy (n+2)).2.2.2
  have hj : jac (n+5) = jac (n+4) + 2*jac (n+3) := rfl
  omega
