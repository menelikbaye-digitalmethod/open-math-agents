import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1
import Mathlib

namespace A9E100


open scoped EuclideanGeometry

theorem dist_eq2 (u v : ℝ²) :
    dist u v = Real.sqrt ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

theorem ext2 (u v : ℝ²) (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i <;> simp [h0, h1]

theorem solution : OMA.R_Erdos100_erdos_100_variants_strong_R1.H1 := by
  intro h
  obtain ⟨N₀, hN⟩ := h
  rw [Filter.eventually_atTop]
  refine ⟨max N₀ 1, ?_⟩
  intro n hn A hcard hsep
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnN : N₀ ≤ n := le_of_max_le_left hn
  let p : Fin n → ℝ² := fun i => ((A.equivFin.symm (Fin.cast hcard.symm i) : A) : ℝ²)
  have hpA : ∀ i, p i ∈ A := fun i => (A.equivFin.symm (Fin.cast hcard.symm i)).2
  have hpinj : Function.Injective p := by
    intro i j hij
    have h1 : A.equivFin.symm (Fin.cast hcard.symm i) = A.equivFin.symm (Fin.cast hcard.symm j) :=
      Subtype.ext hij
    have h2 := A.equivFin.symm.injective h1
    exact Fin.cast_injective _ h2
  obtain ⟨i, j, hij⟩ := hN n hnN (fun i => p i 0) (fun i => p i 1)
    (by
      intro i j hne heq
      apply hne
      apply hpinj
      exact ext2 _ _ (Prod.mk.inj heq).1 (Prod.mk.inj heq).2)
    (by
      intro i₁ j₁ i₂ j₂ hne
      rw [← dist_eq2, ← dist_eq2] at hne ⊢
      exact hsep _ _ _ _ (hpA i₁) (hpA j₁) (hpA i₂) (hpA j₂) hne)
  have hd : ((n - 1 : ℕ) : ℝ) ≤ dist (p i) (p j) := by
    rw [dist_eq2]
    apply Real.le_sqrt_of_sq_le
    exact hij
  have hdiam : dist (p i) (p j) ≤ Metric.diam (A : Set ℝ²) :=
    Metric.dist_le_diam_of_mem A.finite_toSet.isBounded (hpA i) (hpA j)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn1, Nat.cast_one]
  rw [ge_iff_le, ← hcast]
  exact hd.trans hdiam

end A9E100

theorem OMA.solution : OMA.R_Erdos100_erdos_100_variants_strong_R1.H1 := A9E100.solution
