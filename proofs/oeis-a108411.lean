import OMAStatements.S_oeis_a108411
import Mathlib

open OMA.S_oeis_a108411 Finset Pointwise in
theorem OMA.solution : type_of% @OMA.S_oeis_a108411.main := by
  intro n
  classical
  rw [a, show 3 ^ ((n + 1) / 2) = (univ : Finset (Fin ((n + 1) / 2) → Fin 3)).card by simp]
  refine card_nbij' (fun f => (range (n + 1)).filter fun x => if h : x < (n + 1) / 2 then f ⟨x, h⟩ = 1 else if h' : n - x < (n + 1) / 2 then f ⟨n - x, h'⟩ = 2 else False)
    (fun S i => if (i : ℕ) ∈ S then 1 else if n - i ∈ S then 2 else 0) ?_ (by simp) ?_ ?_
  · intro f _
    simp only [mem_coe, good, mem_filter, mem_powerset, mem_add, not_exists, not_and, filter_subset, true_and, mem_range]
    intro x hx y hy hxy
    grind
  · intro f _
    funext i
    simp
    grind
  · intro S hS
    simp only [mem_coe, good, mem_filter, mem_powerset, mem_add, not_exists, not_and] at hS
    ext x
    simp
    have := @hS.1 x
    simp at this
    grind
