import OMAStatements.S_mo_217813
import Mathlib

open OMA.S_mo_217813

namespace OMA.Aux217813

lemma least (p v : ℕ) (hp : Nat.Prime (v * primorial p + 1)) (hv : 0 < v)
    (hlt : ∀ k, 0 < k → k < v → ¬ Nat.Prime (k * primorial p + 1)) :
    sInf {k : ℕ | 0 < k ∧ Nat.Prime (k * primorial p + 1)} = v := by
  apply IsLeast.csInf_eq
  refine ⟨⟨hv, hp⟩, ?_⟩
  intro k ⟨hk, hkp⟩
  by_contra h
  exact hlt k hk (not_le.1 h) hkp

end OMA.Aux217813

theorem OMA.solution : type_of% @OMA.S_mo_217813.main := by
  intro a
  have e2 : primorial 2 = 2 := by norm_num [primorial, Finset.prod_filter, Finset.prod_range_succ]
  have e3 : primorial 3 = 6 := by norm_num [primorial, Finset.prod_filter, Finset.prod_range_succ]
  have e5 : primorial 5 = 30 := by norm_num [primorial, Finset.prod_filter, Finset.prod_range_succ]
  have e7 : primorial 7 = 210 := by norm_num [primorial, Finset.prod_filter, Finset.prod_range_succ]
  have e11 : primorial 11 = 2310 := by norm_num [primorial, Finset.prod_filter, Finset.prod_range_succ]
  have e13 : primorial 13 = 30030 := by norm_num [primorial, Finset.prod_filter, Finset.prod_range_succ]
  have e17 : primorial 17 = 510510 := by norm_num [primorial, Finset.prod_filter, Finset.prod_range_succ]
  have e19 : primorial 19 = 9699690 := by norm_num [primorial, Finset.prod_filter, Finset.prod_range_succ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [a]
  · exact OMA.Aux217813.least 2 1 (by rw [e2]; norm_num) (by norm_num) (by intro k h1 h2; omega)
  · exact OMA.Aux217813.least 3 1 (by rw [e3]; norm_num) (by norm_num) (by intro k h1 h2; omega)
  · exact OMA.Aux217813.least 5 1 (by rw [e5]; norm_num) (by norm_num) (by intro k h1 h2; omega)
  · exact OMA.Aux217813.least 7 1 (by rw [e7]; norm_num) (by norm_num) (by intro k h1 h2; omega)
  · exact OMA.Aux217813.least 11 1 (by rw [e11]; norm_num) (by norm_num) (by intro k h1 h2; omega)
  · refine OMA.Aux217813.least 13 4 (by rw [e13]; norm_num) (by norm_num) ?_
    intro k h1 h2; rw [e13]; interval_cases k <;> norm_num
  · refine OMA.Aux217813.least 17 8 (by rw [e17]; norm_num) (by norm_num) ?_
    intro k h1 h2; rw [e17]; interval_cases k <;> norm_num
  · refine OMA.Aux217813.least 19 11 (by rw [e19]; norm_num) (by norm_num) ?_
    intro k h1 h2; rw [e19]; interval_cases k <;> norm_num
