import OMAStatements.S_arxiv_1912_10385
import Mathlib

open OMA.S_arxiv_1912_10385 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1912_10385.main := by
  intro ι _ parent sA sP r h1 h2 h3
  rw [Fintype.card_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  congr 1
  have a1 := h1 i
  have a2 := h2 i
  have a3 := h3 i
  simp only [width, previous] at *
  cases hp : parent i with
  | none =>
    simp only [hp, Option.map_none, Option.getD_none, width] at *
    omega
  | some j =>
    have b2 := h2 j
    simp only [hp, Option.map_some, Option.getD_some, width] at *
    omega
