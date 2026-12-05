import OMAStatements.S_mo_432471
import Mathlib
open OMA.S_mo_432471

theorem OMA.solution : type_of% @OMA.S_mo_432471.main := by
  intro n p h hp hs
  have pos : 0 < p 0 := by
    by_contra! hh
    have hz := Finset.sum_nonpos (s := Finset.univ) (f := p) (fun i _ => (h (Fin.zero_le i)).trans hh)
    linarith
  have one : Finset.univ.filter (fun i : Fin (n+1) => i.val < 1) = {0} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hi; apply Fin.ext; change i.val = 0; omega
    · rintro rfl; exact Nat.zero_lt_one
  have all : Finset.univ.filter (fun i : Fin (n+1) => i.val < n+1) = Finset.univ := Finset.filter_true_of_mem (fun i _ => i.isLt)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    apply lt_of_lt_of_le pos
    apply Finset.single_le_sum (fun i _ => hp i)
    simpa using hk
  · unfold entropy mass
    rw [one]
    simp only [Finset.sum_singleton]
    apply (div_eq_iff pos.ne').2
    ring
  · unfold entropy mass
    rw [all, hs, div_one, Finset.sum_neg_distrib]
  · intro k q he
    unfold entropy mass
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi
    · change -(p i * Real.log (p i)) = -(q i * Real.log (q i))
      rw [he i (Finset.mem_filter.mp hi).2]
    · exact he i (Finset.mem_filter.mp hi).2
