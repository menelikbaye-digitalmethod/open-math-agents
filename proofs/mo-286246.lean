import OMAStatements.S_mo_286246
import Mathlib

open OMA.S_mo_286246

theorem OMA.solution : type_of% @OMA.S_mo_286246.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · unfold shear
    fun_prop
  · rintro ⟨x,y⟩ ⟨u,v⟩ h
    have hx : x = u := congrArg Prod.fst h
    subst u
    have hy : y + x ^ 2 = v + x ^ 2 := congrArg Prod.snd h
    exact Prod.ext rfl (by linarith)
  · rintro ⟨x,y⟩
    refine ⟨(x,y-x^2), ?_⟩
    simp [shear]
  · intro p a b h
    exact congrArg Prod.fst h
  · intro c t
    have hd := (hasDerivAt_id t).prodMk
      (((hasDerivAt_id t).pow 2).const_add c)
    convert hd using 1 <;> simp [leaf, shear, anchor, id] <;> rfl
  · intro c t
    have h := (hasDerivAt_id t).const_mul (2 : ℝ)
    simpa [leaf,shear,anchor] using (hasDerivAt_const t (1 : ℝ)).prodMk h
  · rintro p _ ⟨a,rfl⟩
    rfl
  · intro c t f g hf hg
    have h := (hasDerivAt_id t).const_mul (2 : ℝ)
    have df := (h.mul hf.hasDerivAt).deriv
    have dg := (h.mul hg.hasDerivAt).deriv
    simp only [id_eq, mul_one] at df dg
    change deriv (fun s => 2*s*f s) t = _ at df
    change deriv (fun s => 2*s*g s) t = _ at dg
    constructor
    · apply Prod.ext
      · rfl
      · change 2*t*(f t * deriv g t - g t * deriv f t) = f t * deriv (fun s => 2*s*g s) t - g t * deriv (fun s => 2*s*f s) t
        rw [df,dg]
        ring
    · exact sub_self _
