import OMAStatements.S_mo_303616
import Mathlib

open OMA.S_mo_303616

theorem OMA.solution : type_of% @OMA.S_mo_303616.main := by
  rintro Z a u ha hu hper hx hform ⟨c,T,m,n,hT,hc,hend⟩
  have dx (t : ℝ) : HasDerivAt (fun s => (c s).1) (Z.v (c t)).1 t := (hc t).fst
  have dy (t : ℝ) : HasDerivAt (fun s => (c s).2) (Z.v (c t)).2 t := (hc t).snd
  have du (t : ℝ) : HasDerivAt (fun s => u (c s)) _ t := (hu (c t)).hasFDerivAt.comp_hasDerivAt t (hc t)
  let f := fun t => (c t).2 - a * (c t).1 - u (c t)
  have df (t : ℝ) : HasDerivAt f 0 t := by
    have H := ((dy t).sub ((dx t).const_mul a)).sub (du t)
    aesop
  have constf := is_const_of_deriv_eq_zero (fun t => (df t).differentiableAt) (fun t => (df t).deriv) T 0
  have monoX : StrictMono (fun t => (c t).1) := strictMono_of_deriv_pos (fun t => by rw [(dx t).deriv]; exact hx _)
  have inc := monoX hT
  change (c 0).1 < (c T).1 at inc
  rw [hend] at inc
  have hm : (0:ℝ) < m := by dsimp at inc; linarith
  dsimp [f] at constf
  rw [hend,hper] at constf
  dsimp at constf
  apply (irrational_iff_ne_rational a).mp ha n m (by exact_mod_cast hm.ne')
  apply (eq_div_iff hm.ne').2
  linarith
