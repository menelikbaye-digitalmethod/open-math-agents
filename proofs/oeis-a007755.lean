import OMAStatements.S_oeis_a007755

-- First-disproof credit: @JamesSlash, PR #32861.
-- Counterexample: Charles R Greathouse IV, OEIS A007755 (2011).

open OMA.S_oeis_a007755

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a007755.main) := by
  intro h
  have c : 2329 ∈ starts 13 ∧ ∀ m : Fin 2329, 0 < m.val → (Nat.totient^[11]) m.val = 1 := by
    unfold starts
    simp only [funext Nat.totient_eq_div_primeFactors_mul]
    decide +kernel
  have := h 13 (by decide) 2329
    ⟨c.1, fun m hm => le_of_not_gt fun hn => hm.2.2 (c.2 ⟨m, hn⟩ hm.1)⟩
  exact absurd this (by decide)
