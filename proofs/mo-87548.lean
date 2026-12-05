import OMAStatements.S_mo_87548
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_87548.main := by
  intro n
  exact BinaryTree.treesOfNumNodesEq_card_eq_catalan n
