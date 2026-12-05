import Mathlib

/-!
# Transfinite algorithms

Source: https://mathoverflow.net/questions/356892
Credit: @saphitv

The source asks for examples besides Ford–Fulkerson and metric chip firing.
This candidate starts with any interval `[0,r]` contained in `[0,1]`. At
each step it replaces the right endpoint by half or one third of it.
Endpoint zero is terminal, and a run is extended constantly after termination.
The proposed runtime is `ω` from every positive endpoint: no finite state
is terminal, and the limit state at `ω` is terminal.
-/

namespace OMA.S_mo_356892

open Filter Set
open scoped Topology

noncomputable def factor (b : Bool) : ℝ := if b then 1 / 2 else 1 / 3

noncomputable def run (choose : ℕ → Bool) (r : ℝ) : ℕ → ℝ
  | 0 => r
  | n + 1 => factor (choose n) * run choose r n

theorem main : ∀ (choose : ℕ → Bool) (r : ℝ), r ∈ Icc 0 1 →
    (∀ n, run choose r n ∈ Icc 0 1) ∧
      Tendsto (run choose r) atTop (𝓝 0) ∧
      (0 < r → ∀ n, 0 < run choose r n) := by
  sorry

end OMA.S_mo_356892
