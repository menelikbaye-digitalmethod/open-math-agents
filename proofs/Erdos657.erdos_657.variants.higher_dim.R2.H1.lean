import OMAReductions.R_Erdos657_erdos_657_variants_higher_dim_R2
import Mathlib

open Filter
open scoped EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos657_erdos_657_variants_higher_dim_R2.H1 := by
  classical
  intro h2 k hk
  choose N hN using h2 k hk
  refine ⟨fun n => ((Nat.findGreatest (fun M => ∀ M' ≤ M, N M' ≤ n) n : ℕ) : ℝ), ?_, ?_⟩
  · refine tendsto_natCast_atTop_atTop.comp ?_
    refine Filter.tendsto_atTop.2 fun M => ?_
    rw [eventually_atTop]
    refine ⟨max M (∑ j ∈ Finset.range (M + 1), N j), fun n hn => ?_⟩
    refine Nat.le_findGreatest (le_trans (le_max_left _ _) hn) fun M' hM' => ?_
    calc N M' ≤ ∑ j ∈ Finset.range (M + 1), N j :=
          Finset.single_le_sum (fun j _ => Nat.zero_le (N j))
            (Finset.mem_range.2 (Nat.lt_succ_of_le hM'))
      _ ≤ max M (∑ j ∈ Finset.range (M + 1), N j) := le_max_right _ _
      _ ≤ n := hn
  · intro n A hA hiso
    show ((Nat.findGreatest (fun M => ∀ M' ≤ M, N M' ≤ n) n : ℕ) : ℝ) * (n : ℝ) ≤ (distinctDistances A : ℝ)
    by_cases hg : Nat.findGreatest (fun M => ∀ M' ≤ M, N M' ≤ n) n = 0
    · rw [hg]
      simp
    · have hP := Nat.findGreatest_of_ne_zero rfl hg
      have hb := hN _ n (hP _ le_rfl) A hA hiso
      exact_mod_cast hb
