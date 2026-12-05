import OMAStatements.S_mo_40662
import Mathlib

open Finset Matrix

theorem OMA.solution : type_of% @OMA.S_mo_40662.main := by
  intro n A B C D h
  have ds (f : Fin n → Fin n → ZMod 2) (hs : ∀ i j, f i j = f j i) : ∑ i, ∑ j, f i j = ∑ i, f i i := by
    suffices ∀ s : Finset (Fin n), ∑ i ∈ s, ∑ j ∈ s, f i j = ∑ i ∈ s, f i i from this _
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      simp only [sum_insert hi, sum_add_distrib, ih, sum_congr rfl fun j _ => hs j i]
      linear_combination CharTwo.add_self_eq_zero (∑ j ∈ s, f i j)
  obtain ⟨h1, h2, -⟩ := SymplecticGroup.fromBlocks_mem_iff.1 (fromBlocks_transpose A B C D ▸ SymplecticGroup.transpose_mem h)
  obtain ⟨-, -, h3⟩ := SymplecticGroup.fromBlocks_mem_iff.1 h
  simp only [transpose_transpose] at h1 h2
  have e : Dᵀ * A = 1 + Bᵀ * C := by
    have := congrArg transpose h3
    simp only [transpose_sub, transpose_mul, transpose_transpose, transpose_one] at this
    rw [← this]
    abel
  have s1 i j : (A * Bᵀ) i j = (A * Bᵀ) j i := by
    conv_lhs => rw [h1]
    simp [mul_apply, mul_comm]
  have s2 i j : (C * Dᵀ) i j = (C * Dᵀ) j i := by
    conv_lhs => rw [h2]
    simp [mul_apply, mul_comm]
  have sq : ∀ a : ZMod 2, a * a = a := by decide
  calc _ = ∑ i, (A * Bᵀ) i i * (C * Dᵀ) i i := by simp [mul_apply, sum_mul_sum, mul_assoc]
    _ = (A * Bᵀ * (C * Dᵀ)).trace := (ds (fun i j => (A * Bᵀ) i j * (C * Dᵀ) j i) fun i j => by rw [s1, s2]).symm
    _ = (Bᵀ * C * (Dᵀ * A)).trace := by rw [Matrix.mul_assoc, trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = 0 := by
      rw [e, mul_add, mul_one, trace_add, show (Bᵀ * C * (Bᵀ * C)).trace = (Bᵀ * C).trace from
        (ds _ fun i j => mul_comm _ _).trans (sum_congr rfl fun i _ => sq _), CharTwo.add_self_eq_zero]
