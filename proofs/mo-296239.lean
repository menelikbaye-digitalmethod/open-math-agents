import OMAStatements.S_mo_296239
import Mathlib

open Polynomial OMA.S_mo_296239 Filter
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_296239.main := by
  intro V dec G loc
  have expected (t : ℕ) (S : Finset V) (v : V) : (pgf G t S v).eval 1 = 1 ∧
      (pgf G t S v).derivative.eval 1 = visits G t S v := by
    induction t generalizing S v with
    | zero => simp [pgf,visits]
    | succ t ih =>
      have hn (u : V) := (ih (insert u S) u).1
      have he (u : V) := (ih (insert u S) u).2
      simp [pgf, visits, derivative_mul, derivative_sum, derivative_C_mul, eval_finsetSum, hn, he]
  have positive (k : ℕ) (S : Finset V) (v : V) : 0 ≤ survival G k S v := by
    induction k generalizing S v with
    | zero => exact zero_le_one
    | succ k ih => exact Finset.sum_nonneg fun u _ ↦ mul_nonneg (by positivity) (ih _ _)
  have tails (t : ℕ) (S : Finset V) (v : V) :
      visits G t S v = ∑ k ∈ Finset.range (t+1), survival G k S v := by
    induction t generalizing S v with
    | zero => simp [visits, survival]
    | succ t ih =>
      rw [Finset.sum_range_succ', visits]
      simp only [survival, ih, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm, add_comm]
  refine ⟨expected, fun v ↦ ?_, ?_⟩
  · rw [ENNReal.tsum_eq_iSup_nat' (tendsto_add_atTop_nat 1)]
    congr 1; funext t
    rw [(expected _ _ _).2, tails, ENNReal.ofReal_sum_of_nonneg fun k _ ↦ positive k _ _]
  intro fin t ht
  have stable (b c : ℕ) (S : Finset V) (v : V) (hs : Fintype.card V ≤ S.card + b) :
      visits G (b+c) S v = visits G b S v := by
    induction b generalizing S v with
    | zero =>
      have full : S = Finset.univ := Finset.eq_univ_of_card S (by
        simpa using le_antisymm (Finset.card_le_univ S) (by simpa using hs))
      subst S
      have hem : G.neighborFinset v \ Finset.univ = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _)
      cases c <;> simp [visits, hem]
    | succ b ih =>
      rw [Nat.succ_add, visits, visits]
      congr 1; apply Finset.sum_congr rfl; intro u hu
      have hu' := (Finset.mem_sdiff.mp hu).2
      rw [ih (insert u S) u (by rw [Finset.card_insert_of_notMem hu']; omega)]
  have hsingle (v : V) : (pgf G t {v} v).derivative.eval 1 = visits G (Fintype.card V) {v} v := by
    rw [(expected _ _ _).2]
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le ht
    exact stable _ c _ v (by omega)
  exact ⟨hsingle, by simp [derivative_C_mul, derivative_sum, eval_finsetSum, hsingle]⟩
