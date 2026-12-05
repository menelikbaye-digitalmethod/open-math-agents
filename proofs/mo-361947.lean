import OMAStatements.S_mo_361947
import Mathlib

open OMA.S_mo_361947

theorem OMA.disproof :
    ¬ (type_of% @OMA.S_mo_361947.main) := by
  intro h
  let X : Fin 2 → ℝ → ℝ := fun _ _ => 0
  let c : Fin 2 → ℝ → ℝ := fun i _ => (![0, 1] : Fin 2 → ℝ) i
  have hX : SmoothPeriodic X := by
    intro i
    exact ⟨contDiff_const, fun x => rfl⟩
  have hc : SmoothPeriodic c := by
    intro i
    exact ⟨contDiff_const, fun x => rfl⟩
  have hc_nonneg : ∀ i x, 0 ≤ c i x := by
    intro i x
    fin_cases i <;> norm_num [c]
  have hc_nonzero : ∃ i x, c i x ≠ 0 := by
    refine ⟨1, 0, ?_⟩
    norm_num [c]
  rcases h 2 X c hX hc hc_nonneg hc_nonzero with
    ⟨eigenvalue, heigenvalue, hprincipal, u, hu, hsign, hunique⟩
  have hzero : IsEigenvalue X c 0 := by
    let g : Fin 2 → ℝ → ℝ := fun i _ => (![1, 0] : Fin 2 → ℝ) i
    refine ⟨g, ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      exact ⟨contDiff_const, fun x => rfl⟩
    · intro hg
      have hg0 := congrFun (congrFun hg (0 : Fin 2)) (0 : ℝ)
      norm_num [g] at hg0
    · intro i x
      fin_cases i <;> simp [ellipticOperator, c, X, g, deriv_const]
  have hle : eigenvalue ≤ 0 := hprincipal.2 0 hzero
  linarith
