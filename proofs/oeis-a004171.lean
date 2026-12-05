import OMAStatements.S_oeis_a004171
import Mathlib

open OMA.S_oeis_a004171 in
theorem OMA.solution : type_of% @OMA.S_oeis_a004171.main := by
  rintro x n (_|t) - ht h
  · omega
  refine ⟨t,by omega,?_⟩
  unfold collatzOrbit at *
  rw [Function.iterate_succ_apply'] at h
  generalize collatzStep^[t] x = y at h ⊢
  unfold collatzStep at h
  split_ifs at h
  · exact ⟨2*n+2,by rw [pow_succ]; omega⟩
  have : 2^(2*n+1)%3 = 2 := by rw [pow_succ,pow_mul]; norm_num [Nat.mul_mod,Nat.pow_mod]
  omega
