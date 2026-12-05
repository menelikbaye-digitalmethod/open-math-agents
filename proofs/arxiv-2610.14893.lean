import OMAStatements.S_arxiv_2610_14893
import Mathlib

-- Proof of the statement in #66885 (the binomial theorem over the complex numbers).
-- Credit: @SulkBash
-- It is Mathlib's add_pow with the factors of each summand reordered.

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_14893.main := by
  intro a b n
  rw [add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring
