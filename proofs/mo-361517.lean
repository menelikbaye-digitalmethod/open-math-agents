import OMAStatements.S_mo_361517
import Mathlib
open MeasureTheory OMA.S_mo_361517
theorem OMA.solution : type_of% @OMA.S_mo_361517.main := by
 rintro ⟨D, hpos, heq⟩
 let M : MatField 2 2 := fun z => if z 1 = 0 then 0 else 1
 have hn : volume {z : X 2 | z 1 = 0} = 0 := by
   let s : Fin 2 → Set ℝ := fun i => if i = 1 then {0} else Set.univ
   have e : {z : X 2 | z 1 = 0} = Set.univ.pi s := by
     ext z
     simp [Set.mem_pi, s, apply_ite]
   rw [e, volume_pi_pi, Fin.prod_univ_two]
   simp [s]
 have ha : ∀ᵐ z ∂volume, (M z).PosDef := by
   have hh : ∀ᵐ z : X 2 ∂volume, z 1 ≠ 0 := by simpa [ae_iff] using hn
   filter_upwards [hh] with z hz
   simpa [M, hz] using (Matrix.PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef)
 let g : ℝ → X 2 := fun t i => if i = 0 then t else 0
 have hg : LipschitzWith 1 g := by
   apply LipschitzWith.of_dist_le_mul
   intro x y
   simp only [NNReal.coe_one, one_mul]
   apply (dist_pi_le_iff dist_nonneg).2
   intro i
   by_cases h : i = 0 <;> simp [g,h]
 have hne : g 0 ≠ g 1 := by intro h; have := congrFun h 0; simp [g] at this
 have hp := hpos 2 2 (by decide) (by decide) M ha _ _ hne
 rw [heq 2 (by decide) M ha] at hp
 apply (not_le_of_gt hp)
 apply csInf_le
 · refine ⟨0, ?_⟩
   rintro r ⟨f, _, _, _, rfl⟩
   exact intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => Real.sqrt_nonneg _)
 · refine ⟨g, hg.lipschitzOnWith.absolutelyContinuousOnInterval, rfl, rfl, ?_⟩
   simp [M,g]
