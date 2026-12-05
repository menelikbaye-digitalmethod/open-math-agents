import OMAReductions.R_oeis_a214834_R1

/-- The byte indexed by k stores the first index in a pair for k. -/
private def leftIndex (k : ℕ) : ℕ :=
  (0xe0201000a070e05040502010001000002010001000e05040502010001000504070201000201000002010002010002010001000201000502010001000e02010005040b02010004040201000001000001000201000004040201000001000201000e07070504040201000002010001000201001402010004040201000005040b0201000201000100020100020100020100000201000201000100020100020100000201000201000100000404020100000404020100000100000100020100000201000100000100000000 >>> (8*k)) % 256

private def rightIndex (k : ℕ) : ℕ := k-1-leftIndex k

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem pairs_checked : ∀ k : Fin 201, 0 < k.val →
    leftIndex k.val + rightIndex k.val + 1 = k.val ∧
    (4 * leftIndex k.val + 3).Prime ∧ (4 * rightIndex k.val + 3).Prime := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a214834_R1.H1 := by
  intro k hk hp
  exact ⟨leftIndex k, rightIndex k, pairs_checked ⟨k, by omega⟩ hp⟩
