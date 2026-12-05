import OMAStatements.S_mo_285278
import Mathlib
open Filter
 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_285278.main) := by
  intro H
  let α : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hsum : Summable (fun n => (α n)^2) := by
    have hf : Summable (fun n : ℕ => ((n : ℝ)^2)⁻¹) :=
      Real.summable_nat_pow_inv.2 (by norm_num)
    have hs := (summable_nat_add_iff 1).mpr hf
    simpa [α, Nat.cast_add, Nat.cast_one, inv_pow] using hs
  have hαnot : ¬ Summable α := by
    intro hs
    have hf : Summable (fun n : ℕ => ((n : ℝ)⁻¹)) := by
      rw [← summable_nat_add_iff 1]
      simpa [α, Nat.cast_add, Nat.cast_one] using hs
    exact Real.not_summable_natCast_inv hf
  have hdiv : Tendsto (fun n => ∑ k ∈ Finset.range n, α k) atTop atTop := by
    apply (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => by
      dsimp [α]
      positivity)).mp
    exact hαnot
  obtain ⟨z, hz, ht⟩ := H (fun x : ℝ => max x 0) α (fun n => (n : ℝ) + 1)
    ⟨1, by
      simpa using (LipschitzWith.id.max (LipschitzWith.const (0 : ℝ)))⟩
    ⟨-1, 0, by norm_num, by norm_num, by norm_num⟩
    (by intro n; dsimp [α]; positivity) hdiv hsum
    (by
      intro n
      dsimp [α]
      rw [max_eq_left (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      simp [hn])
  have hlow : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ (n : ℝ) + 1 :=
    Filter.Eventually.of_forall (by intro n; simp)
  have hz1 : (1 : ℝ) ≤ z := ge_of_tendsto ht hlow
  have hz0 : z ≤ 0 := by
    simpa [hz] using (le_max_left z 0)
  linarith
