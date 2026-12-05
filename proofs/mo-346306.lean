import OMAStatements.S_mo_346306
import Mathlib

open OMA.S_mo_346306

theorem OMA.solution : type_of% @OMA.S_mo_346306.main := by
  intro R _ a f g n
  let J := fun i => f i * C a g i + C a f i * g i - (2*a-1)*f i*g i
  have h : (∑ i ∈ Finset.range n, f i) * (∑ i ∈ Finset.range n, g i) = ∑ i ∈ Finset.range n, J i := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      dsimp [J, C] at *
      linear_combination ih
  change C a f n * C a g n = C a J n + _
  simp only [C]
  rw [← h]
  dsimp [J,C]
  ring
