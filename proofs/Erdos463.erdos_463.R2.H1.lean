import OMAReductions.R_Erdos463_erdos_463_R2
import Mathlib

-- Step Erdos463.erdos_463.R2.H1: hypothesis H1 of reduction Erdos463.erdos_463.R2
-- Credit: @muhuuh
-- Diagonalise: with thresholds N(M) from the core and G(M) = N(0) + ... + N(M), let f(n) be the largest
-- M ≤ n with G(M) ≤ n. Then N(f n) ≤ G(f n) ≤ n (for n ≥ G 0), and f(n) ≥ K once n ≥ max (G K) K.

open Filter

theorem OMA.solution : OMA.R_Erdos463_erdos_463_R2.H1 := by
  intro h
  choose N hN using h
  let G : ℕ → ℕ := fun M => ∑ i ∈ Finset.range (M + 1), N i
  have hNG : ∀ M, N M ≤ G M := fun M =>
    Finset.single_le_sum (f := N) (fun i _ => Nat.zero_le _) (Finset.self_mem_range_succ M)
  refine ⟨fun n => Nat.findGreatest (fun M => G M ≤ n) n, ?_, ?_⟩
  · rw [Filter.tendsto_atTop_atTop]
    intro K
    refine ⟨max (G K) K, fun n hn => ?_⟩
    exact Nat.le_findGreatest (le_of_max_le_right hn) (le_of_max_le_left hn)
  · filter_upwards [eventually_ge_atTop (G 0)] with n hn
    have hspec : G (Nat.findGreatest (fun M => G M ≤ n) n) ≤ n :=
      Nat.findGreatest_spec (P := fun M => G M ≤ n) (Nat.zero_le n) hn
    exact hN _ n ((hNG _).trans hspec)
