import OMAStatements.S_mo_368459
import Mathlib
open OMA.S_mo_368459
open Real

theorem OMA.solution : type_of% @OMA.S_mo_368459.main := by
  rintro j hs hc hd ⟨a, _, _, ha⟩
  refine ⟨fun _ => j, fun _ => ⟨hs,hc,hd,?_⟩, ?_⟩
  · rintro ⟨x,y,z⟩
    let w := a (x^2+y^2,z)
    let X := fun t : ℝ => x*cos (w*t)-y*sin (w*t)
    let Y := fun t : ℝ => x*sin (w*t)+y*cos (w*t)
    let c := fun t : ℝ => (X t,Y t,z)
    refine ⟨c, by simp [c,X,Y], ?_, ?_⟩
    · intro t
      have hR : X t ^ 2 + Y t ^ 2 = x^2+y^2 := by
        dsimp [X,Y]; linear_combination (x^2+y^2)*Real.sin_sq_add_cos_sq (w*t)
      have hw : HasDerivAt (fun u : ℝ => w*u) w t := by simpa using (hasDerivAt_id t).const_mul w
      have hX := (hw.cos.const_mul x).sub (hw.sin.const_mul y)
      have hY := (hw.sin.const_mul x).add (hw.cos.const_mul y)
      change HasDerivAt c (j (X t,Y t,z)) t
      rw [ha,hR]
      convert hX.prodMk (hY.prodMk (hasDerivAt_const t z)) using 1 <;> dsimp [c,X,Y,w] <;> congr 1 <;> ring_nf
    · by_cases h : w = 0
      · exact ⟨1,by norm_num,by intro t; simp [c,X,Y,h]⟩
      · have hp : Function.Periodic c (2*π/w) := by
          intro t
          have e : w*(t+2*π/w) = w*t+2*π := by field_simp <;> ring
          simp [c,X,Y,e,Real.cos_add_two_pi,Real.sin_add_two_pi]
        rcases lt_or_gt_of_ne h with hn | hn
        · exact ⟨_,neg_pos.mpr (div_neg_of_pos_of_neg (by positivity) hn),hp.neg⟩
        · exact ⟨_,div_pos (by positivity) hn,hp⟩
  · intro k hk u hu
    exact Filter.Eventually.of_forall (fun n x => refl_mem_uniformity hu)
