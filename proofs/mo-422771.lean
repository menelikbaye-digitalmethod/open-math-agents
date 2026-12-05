import OMAStatements.S_mo_422771
import Mathlib

open MeasureTheory ProbabilityTheory

noncomputable section

theorem OMA.solution : type_of% @OMA.S_mo_422771.main := by
  constructor
  · intro Ω m μ p N hN W hi hg hv s
    have eqn (g : ℝ) : Var[(fun ω => ∑ j, (g * W j ω) * s j); μ] =
          g ^ 2 * ((∑ j, s j ^ 2) / (N : ℝ)) := by
      classical
      let X : Fin N → Ω → ℝ := fun j ω => (g * s j) * W j ω
      have hx (j) : MemLp (X j) 2 μ := (hg j).memLp (by norm_num) |>.const_mul _
      have hind : iIndepFun X μ := hi.comp (fun j x => (g * s j) * x) (by fun_prop)
      have he : (fun ω => ∑ j, (g * W j ω) * s j) = ∑ j, X j := by
        ext ω
        simp only [Finset.sum_apply, X]
        congr 1
        ext j
        ring
      rw [he, variance_sum hx]
      have hd (i : Fin N) : (∑ j, cov[X i, X j; μ]) = (g * s i)^2 * (1 / (N : ℝ)) := by
        rw [Finset.sum_eq_single i]
        · rw [covariance_self (hx i).aemeasurable]
          dsimp only [X]
          rw [variance_const_mul, hv]
        · intro j hj hji
          exact (hind.indepFun hji.symm).covariance_eq_zero (hx i) (hx j)
        · simp
      simp_rw [hd, mul_pow, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    refine ⟨eqn, ?_⟩
    intro a b ha hab hs
    obtain ⟨j, hj⟩ := hs
    have hp : 0 < (∑ j, s j ^ 2) / (N : ℝ) := by
      apply div_pos _ (by exact_mod_cast hN)
      exact Finset.sum_pos' (fun k _ => sq_nonneg (s k)) ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero hj⟩
    rw [eqn, eqn]
    exact mul_lt_mul_of_pos_right (by nlinarith) hp
  · intro Ω m μ p N J g φ hφ
    refine ⟨fun _ _ _ => 0, ?_, ?_, ?_⟩
    · intros; rfl
    · intros; simp [hφ]
    · intros; exact variance_zero μ
