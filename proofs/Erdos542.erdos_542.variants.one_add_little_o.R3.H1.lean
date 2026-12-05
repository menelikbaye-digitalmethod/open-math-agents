import OMAReductions.R_Erdos542_erdos_542_variants_one_add_little_o_R3
import Mathlib

-- Step Erdos542.erdos_542.variants.one_add_little_o.R3.H1: hypothesis H1 of reduction Erdos542.erdos_542.variants.one_add_little_o.R3
-- Credit: @muhuuh
-- Diagonalise: with thresholds M(k) and G(k) = M(0) + ... + M(k), let J(n) be the largest k ≤ n with
-- G(k) ≤ n; put o(n) = 1/(J(n)+1) for n ≥ G 0 and o(n) = n otherwise (A ⊆ [1, n] gives Σ 1/a ≤ |A| ≤ n).
-- J(n) ≥ k once n ≥ max (G k) k, so o → 0.

open Filter Topology

theorem OMA.solution : OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R3.H1 := by
  intro h
  choose M hM using h
  let G : ℕ → ℕ := fun j => ∑ i ∈ Finset.range (j + 1), M i
  have hMG : ∀ j, M j ≤ G j := fun j =>
    Finset.single_le_sum (f := M) (fun i _ => Nat.zero_le _) (Finset.self_mem_range_succ j)
  let J : ℕ → ℕ := fun n => Nat.findGreatest (fun j => G j ≤ n) n
  refine ⟨fun n => if G 0 ≤ n then 1 / ((J n : ℝ) + 1) else (n : ℝ), ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    refine ⟨max (max (G j) j) (G 0), fun n hn => ?_⟩
    have hn0 : G 0 ≤ n := le_of_max_le_right hn
    have hn' : max (G j) j ≤ n := le_of_max_le_left hn
    have hjJ : j ≤ J n := Nat.le_findGreatest (le_of_max_le_right hn') (le_of_max_le_left hn')
    have hJR : (j : ℝ) ≤ (J n : ℝ) := by exact_mod_cast hjJ
    have hpos : (0 : ℝ) < 1 / ((J n : ℝ) + 1) := by positivity
    show dist (if G 0 ≤ n then 1 / ((J n : ℝ) + 1) else (n : ℝ)) 0 < ε
    rw [if_pos hn0, Real.dist_eq, sub_zero, abs_of_pos hpos]
    calc 1 / ((J n : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
      _ < ε := hj
  · intro n A hA
    by_cases h0 : G 0 ≤ n
    · show ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + (if G 0 ≤ n then 1 / ((J n : ℝ) + 1) else (n : ℝ))
      rw [if_pos h0]
      have hspec : G (J n) ≤ n :=
        Nat.findGreatest_spec (P := fun j => G j ≤ n) (Nat.zero_le n) h0
      exact hM (J n) n ((hMG _).trans hspec) A hA
    · show ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + (if G 0 ≤ n then 1 / ((J n : ℝ) + 1) else (n : ℝ))
      rw [if_neg h0]
      have hsub : A ⊆ Finset.Icc 1 n := by
        unfold Erdos542.IsLcmFree at hA
        exact hA.1
      have hterm : ∀ a ∈ A, (1 : ℝ) / a ≤ 1 := by
        intro a ha
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (hsub ha)).1
        have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha1
        rw [div_le_one (by linarith)]
        exact haR
      have hsum : ∑ a ∈ A, (1 : ℝ) / a ≤ ∑ _a ∈ A, (1 : ℝ) := Finset.sum_le_sum hterm
      rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
      have hcard : A.card ≤ n := by
        have := Finset.card_le_card hsub
        simpa using this
      have hcardR : (A.card : ℝ) ≤ n := by exact_mod_cast hcard
      linarith
