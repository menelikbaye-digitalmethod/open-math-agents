import OMAStatements.S_mo_259475
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_259475.main := by
  let f : ℝ → ℝ := fun t => t^3
  let g : ℝ → ℝ := fun t => t^2-1
  have hf (x : ℝ) : deriv f x = 3*x^2 := by
    convert ((hasDerivAt_id x).pow 3).deriv using 1 <;> simp [f] <;> ring
  have hg (x : ℝ) : deriv g x = 2*x := by
    convert (((hasDerivAt_id x).pow 2).sub_const 1).deriv using 1 <;> simp [g] <;> ring
  refine ⟨f, g, -1, 0, by dsimp [f]; fun_prop, by dsimp [g]; fun_prop, ?_, by norm_num [g], ?_, ?_⟩
  · intro y hy
    rw [hg]
    dsimp [g] at hy
    nlinarith
  · intro y hy hn
    have hprod : (y - 1) * (y + 1) = 0 := by dsimp [g] at hy; nlinarith
    rcases mul_eq_zero.mp hprod with h | h
    · have : y = 1 := by linarith
      norm_num [this, f]
    · exact (hn (by linarith)).elim
  · intro a _ p i d m
    let x : ℕ → ℝ := fun _ => 0
    let μ : ℕ → ℝ := fun n => match n with
      | 0 => m
      | k+1 => p * g (x k) + i * (∑ j ∈ Finset.range (k+1), g (x j)) +
          d * (g (x k) - (if k = 0 then 0 else g (x (k-1))))
    refine ⟨x, μ, rfl, rfl, ?_, by intro n; rfl, ?_⟩
    · intro n
      simp [x, hf, hg]
    · intro ht
      have hc : Filter.Tendsto (fun n => g (x n)) Filter.atTop (nhds (g 0)) := tendsto_const_nhds
      have h := tendsto_nhds_unique hc ht
      norm_num [g] at h
