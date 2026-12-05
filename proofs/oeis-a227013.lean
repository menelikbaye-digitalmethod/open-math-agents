import OMAStatements.S_oeis_a227013

/-!
# Counterexample to the printed closed form for A227013

Source: https://oeis.org/A227013.
This version keeps only what the disproof uses; the first solver keeps the credit.

At the published offset n = 1 the block is {1}, so a(1) = 1, whereas the
conjectured closed form gives 40. Both values are computed by the kernel.
-/

open OMA.S_oeis_a227013

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a227013.main) := by
  intro h
  have heq := h.1 1 (by decide)
  rw [show a 1 = 1 by decide +kernel, show proposed 1 = 40 by decide +kernel] at heq
  exact absurd heq (by decide)
