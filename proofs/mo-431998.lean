import OMAStatements.S_mo_431998
import Mathlib
open OMA.S_mo_431998
private def aff (a b : ℝ) (z : P) : P := a • z + ((b,0) : P)
private lemma good (a b : ℝ) (ha : a ≠ 0) : Sym (aff a b) := by
  refine ⟨by unfold aff; fun_prop, ⟨aff a⁻¹ (-b/a), by unfold aff; fun_prop, ?_, ?_⟩, ?_⟩
  · intro z
    ext <;> simp [aff, div_eq_mul_inv, ha] <;> field_simp <;> ring
  · intro z
    ext <;> simp [aff, div_eq_mul_inv, ha] <;> field_simp <;> ring
  · intro z p
    refine ⟨a, ha, ?_⟩
    let v : P := (1,p)
    have h : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z)
    simpa [aff,v] using ((h.const_smul a).add_const ((b,0) : P))

theorem OMA.solution : type_of% @OMA.S_mo_431998.main := by
  have ht (b : ℝ) : Sym (shift b) := by
    convert good 1 b one_ne_zero using 1
    congr 1
    funext z
    simp [shift,aff,Prod.ext_iff]
  refine ⟨ht, ?_⟩
  rintro ⟨φ, _, hom, onto⟩
  obtain ⟨a,ha⟩ := onto _ (ht 1)
  obtain ⟨b,hb⟩ := onto _ (good 2 0 (by norm_num))
  have eq := hom a b
  rw [add_comm a b, hom b a, ha, hb] at eq
  have := congrArg (fun f : P → P => (f (0,0)).1) eq
  norm_num [shift,aff,Function.comp_def] at this
