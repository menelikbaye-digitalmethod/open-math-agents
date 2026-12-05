import OMAStatements.S_mo_78188
import Mathlib

/-!
Disproof with `n = 3` and the order `(0,1), (0,2), (1,2)` (Tait–Bryan type angles). At a middle
angle `π/2` there is gimbal lock: `G₀₁(a + s) G₀₂(π/2) G₁₂(c - s) = G₀₁(a) G₀₂(π/2) G₁₂(c)` for all
`s`, so `θ = (π/4, π/2, π/4)` (no angle `0` or `π`) is locally singular.
-/

open OMA.S_mo_78188

namespace PF12_mo_78188

theorem lock (a c s : ℝ) (x : Fin 3 → ℝ) :
    givens 3 0 1 (a + s) (givens 3 0 2 (Real.pi / 2) (givens 3 1 2 (c - s) x)) =
      givens 3 0 1 a (givens 3 0 2 (Real.pi / 2) (givens 3 1 2 c x)) := by
  funext k
  fin_cases k <;>
    simp [givens, Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub] <;>
    ring_nf <;>
    simp only [Real.sin_sq] <;>
    ring

end PF12_mo_78188

open PF12_mo_78188

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_78188.main) := by
  intro H
  let w : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (0, 2), (1, 2)]
  let θ : Fin 3 → ℝ := ![Real.pi / 4, Real.pi / 2, Real.pi / 4]
  have hpi := Real.pi_pos
  refine H 3 3 (by norm_num) (by decide) w (by decide) (by decide) θ ?_ ?_
  · intro t
    fin_cases t <;> simp [θ] <;> intro h <;> linarith
  · intro U hU
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
    let φ : Fin 3 → ℝ := ![Real.pi / 4 + r / 2, Real.pi / 2, Real.pi / 4 - r / 2]
    refine ⟨φ, hball ?_, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_pi_lt_iff hr]
      intro t
      fin_cases t <;> simp [φ, θ, Real.dist_eq, abs_of_pos hr] <;> linarith
    · intro h
      have := congrFun h 0
      simp [φ, θ] at this
      linarith
    · funext x
      simp only [rotations, List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil,
        Function.comp_apply, Function.comp_id]
      exact lock (Real.pi / 4) (Real.pi / 4) (r / 2) x
