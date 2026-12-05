import OMAStatements.S_mo_194246
import Mathlib
open OMA.S_mo_194246
open scoped ContDiff
private noncomputable def w (p : Plane) : ℝ := 1 / p.2^2
private theorem smoothW : ContDiffOn ℝ ∞ w carrier := by
  unfold w
  apply ContDiffOn.div
  · fun_prop
  · fun_prop
  · exact fun p hp => pow_ne_zero 2 hp
private noncomputable def mixed : Metric where
  xx := w
  xy := w
  yy := fun p => 2*w p
  smoothXX := smoothW
  smoothXY := smoothW
  smoothYY := contDiffOn_const.mul smoothW
  positive := by
    intro p hp u hu
    have hw : 0 < w p := one_div_pos.mpr (sq_pos_of_ne_zero hp)
    have hsum : 0 < (u.1+u.2)^2 + u.2^2 := by
      by_cases hz : u.2 = 0
      · have hn : u.1 ≠ 0 := fun h => hu (Prod.ext h hz)
        simpa [hz] using sq_pos_of_ne_zero hn
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hz)
    calc
      0 < w p * ((u.1+u.2)^2 + u.2^2) := mul_pos hw hsum
      _ = _ := by ring
private theorem invMixed : mixed.LeftInvariant := by
  intro p hp q hq u v
  change p.2 ≠ 0 at hp
  change q.2 ≠ 0 at hq
  simp only [Metric.pair, mixed, w, compose, push]
  field_simp [hp, hq] <;> ring
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194246.main) := by
  intro hall
  obtain ⟨h,k,f,_,_,_,_,_,_,_,_,he⟩ := hall mixed invMixed
  have hh := he (0,1) (by norm_num [carrier]) (1,0) (0,1)
  norm_num [Metric.pair, mixed, w] at hh
