import OMAReductions.R_oeis_a219960_R1
import Mathlib

-- Step oeis-a219960.R1.H1
-- Credit: @faddat

/-! For each `n ≤ 100` the trajectory enters a cycle: `g^[a+p] n = g^[a] n` with `p > 0`, and all
iterates before that are at most `800`; the kernel checks this table. -/

namespace OMA.Stepa219960

open OMA.S_oeis_a219960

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

def LA : List ℕ := [0, 1, 2, 3, 1, 3, 2, 3, 4, 1, 5, 3, 2, 3, 5, 2, 1, 7, 4, 3, 2, 3, 3, 6, 4, 1, 7, 4, 5, 3, 2, 3, 5, 5, 3, 3, 1, 8, 3, 8, 6, 3, 2, 3, 4, 6, 4, 6, 4, 1, 8, 10, 8, 6, 3, 3, 2, 3, 5, 7, 6, 5, 2, 5, 1, 2, 6, 8, 6, 5, 7, 3, 2, 3, 6, 4, 7, 2, 5, 5, 2, 1, 5, 8, 7, 4, 6, 6, 5, 3, 2, 3, 3, 8, 7, 9, 7, 3, 3, 6, 1]
def LP : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

set_option maxRecDepth 100000 in
theorem chk : ∀ n, n < 101 → 0 < LP.getD n 0 ∧
    g^[LA.getD n 0 + LP.getD n 0] n = g^[LA.getD n 0] n ∧
    ∀ j, j < LA.getD n 0 + LP.getD n 0 → g^[j] n ≤ 800 := by
  decide +kernel

end OMA.Stepa219960

open OMA.Stepa219960 in
theorem OMA.solution : OMA.R_oeis_a219960_R1.H1 := by
  unfold OMA.R_oeis_a219960_R1.H1
  intro n hn
  obtain ⟨hp, hc, hb⟩ := chk n (by omega)
  exact ⟨800, bounded _ n _ _ 800 hp hc hb⟩
