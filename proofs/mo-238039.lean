import OMAStatements.S_mo_238039
import Mathlib

namespace OMA.P_mo_238039

open Polynomial

private theorem prod_nested_monomial {ι : Type*} (s : Finset ι)
    (x y c : ι → ℕ) :
    (∏ i ∈ s, monomial (y i) (monomial (x i) (c i))) =
      monomial (∑ i ∈ s, y i) (monomial (∑ i ∈ s, x i) (∏ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi, ih, monomial_mul_monomial]

end OMA.P_mo_238039

open Polynomial OMA.S_mo_238039 OMA.P_mo_238039

theorem OMA.solution : type_of% @OMA.S_mo_238039.main := by
  classical
  intro n k
  dsimp only
  rw [Fintype.prod_sum (fun (i : Fin n) (j : Fin (k + 1)) =>
    monomial j.val (monomial ((i.val + 1) * j.val) ((i.val + 1).factorial ^ j.val)))]
  simp only [finsetSum_coeff, partitionWeight]
  apply Finset.sum_congr rfl
  intro m _
  rw [prod_nested_monomial Finset.univ (fun i : Fin n => (i.val + 1) * (m i).val)
    (fun i => (m i).val) (fun i => (i.val + 1).factorial ^ (m i).val), coeff_monomial]
  split <;> simp_all [coeff_monomial]
