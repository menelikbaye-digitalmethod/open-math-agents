import OMAReductions.R_OeisA250131_conjecture_2_R1
-- Credit: @LordMike
-- The proof is the merged proof of OeisA250131.conjecture_1.R1.H1 by @sprajs, word for word;
-- H1 here is that hypothesis character for character.

/-! Bound both sieve indices by finite types and check the tabulated range. -/
open OeisA250131

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem sieveTable : ∀ i : Fin 80, 1 ≤ i.val → b i ≠ 1 →
    (∀ j : Fin i.val, 1 ≤ j.val → b j ≠ 1 → ¬ b j ∣ b i) → (b i).Prime := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA250131_conjecture_2_R1.H1 := by
  rintro n hn ⟨pos, nonunit, prev⟩
  exact sieveTable ⟨n, by omega⟩ pos nonunit fun j hj hb => prev j ⟨hj, j.isLt, hb⟩
