import OMAStatements.S_mo_252331
import Mathlib
open OMA.S_mo_252331

theorem OMA.solution : type_of% @OMA.S_mo_252331.main := by
  classical
  intro K _ _ n
  let Y := young K n
  have hh (f : Cube K n) : Y (Y f) = (3 : K) • Y f := by
    funext p
    rcases p with ⟨i,j,k⟩
    simp [Y, young, Pi.smul_apply, smul_eq_mul]; ring
  have hcomp : Y.rangeRestrict.comp Y.range.subtype = (3 : K) • LinearMap.id := by
    ext x : 1
    apply Subtype.ext
    obtain ⟨f,hf⟩ := x.property
    simpa [← hf] using hh f
  have htrace : LinearMap.trace K _ Y = (3 : K) * (Module.finrank K Y.range : K) := by
    change LinearMap.trace K _ (Y.range.subtype.comp Y.rangeRestrict) = _
    rw [LinearMap.trace_comp_comm', hcomp, map_smul, LinearMap.trace_id, smul_eq_mul]
  let b := Pi.basisFun K (Fin n × Fin n × Fin n)
  have diag (i j k : Fin n) : LinearMap.toMatrix b b Y (i,j,k) (i,j,k) = (1:K) + (if j=i then 1 else 0) - (if k=i then 1 else 0) - (if k=i then (if j=i then 1 else 0) else 0) := by
    by_cases h : j=i <;> by_cases h' : k=i <;> simp [b,Y,young,Prod.ext_iff,h,h',Ne.symm]
  rw [LinearMap.trace_eq_matrix_trace K b Y] at htrace
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, diag, Finset.sum_add_distrib, Finset.sum_sub_distrib] at htrace
  have hc (i j : Fin n) : (((if j=i then (Finset.univ : Finset (Fin n)) else ∅).card : ℕ) : K) = (if j=i then (n:K) else 0) := by split_ifs <;> simp
  simp at htrace
  simp [hc] at htrace
  have hn : (n:K)^3 - n = 3 * (Module.finrank K Y.range : K) := by linear_combination htrace
  have ha : n^3 = 3 * Module.finrank K Y.range + n := by exact_mod_cast (show (n:K)^3 = 3 * (Module.finrank K Y.range : K) + n by linear_combination hn)
  change Module.finrank K Y.range = _
  cases n with
  | zero => simp_all
  | succ m =>
    simp only [Nat.succ_sub_one]
    have he : (m+1+1)*(m+1)*m = 3 * Module.finrank K Y.range := by nlinarith only [ha]
    rw [he]; omega
