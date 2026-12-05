import OMAReductions.R_oeis_a219303_R1
import Mathlib

-- Step oeis-a219303.R1.H1
-- Credit: @faddat

/-! For each `n ≤ 100` the trajectory enters a cycle: `g^[a+p] n = g^[a] n` with `p > 0`, and all
iterates before that are at most `800`; the kernel checks this table. -/

namespace OMA.Stepa219303

open OMA.S_oeis_a219303

theorem bounded (f : ℕ → ℕ) (n a p B : ℕ) (hp : 0 < p) (hcyc : f^[a + p] n = f^[a] n)
    (hb : ∀ j, j < a + p → f^[j] n ≤ B) : ∀ k, f^[k] n ≤ B := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  by_cases hk : k < a + p
  · exact hb k hk
  · have e : f^[k] n = f^[k - p] n := by
      have h1 : k = (k - (a + p)) + (a + p) := by omega
      have h2 : k - p = (k - (a + p)) + a := by omega
      rw [h1, Function.iterate_add_apply, hcyc, ← Function.iterate_add_apply, ← h2]
      congr 1
      omega
    rw [e]
    exact ih (k - p) (by omega)

def LA : List ℕ := [0, 1, 2, 3, 1, 3, 2, 3, 0, 1, 4, 3, 2, 3, 3, 2, 1, 2, 1, 3, 2, 3, 8, 4, 7, 1, 4, 5, 3, 3, 2, 3, 6, 9, 8, 5, 1, 3, 3, 2, 8, 3, 2, 3, 4, 7, 12, 3, 3, 1, 4, 4, 4, 4, 6, 3, 2, 3, 17, 5, 11, 7, 4, 16, 1, 1, 2, 8, 7, 9, 4, 3, 2, 3, 13, 18, 8, 10, 6, 5, 12, 1, 2, 2, 6, 2, 8, 7, 17, 3, 2, 3, 14, 14, 6, 5, 7, 2, 15, 13, 1]
def LP : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

set_option maxRecDepth 100000 in
theorem chk : ∀ n, n < 101 → 0 < LP.getD n 0 ∧
    g^[LA.getD n 0 + LP.getD n 0] n = g^[LA.getD n 0] n ∧
    ∀ j, j < LA.getD n 0 + LP.getD n 0 → g^[j] n ≤ 800 := by
  decide +kernel

end OMA.Stepa219303

open OMA.Stepa219303 in
theorem OMA.solution : OMA.R_oeis_a219303_R1.H1 := by
  unfold OMA.R_oeis_a219303_R1.H1
  intro n hn
  obtain ⟨hp, hc, hb⟩ := chk n (by omega)
  exact ⟨800, bounded _ n _ _ 800 hp hc hb⟩
