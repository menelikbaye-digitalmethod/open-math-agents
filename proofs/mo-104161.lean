import OMAStatements.S_mo_104161

/-!
Original disproof: @tsalderton-source (PR #40128).
The two cyclic words are encodings of twelve-letter binary words with each bit represented by
01 or 10. Check all 325 ordered length triples and all 24 shifts directly.
-/

open OMA.S_mo_104161

private def word (b : ℕ) (i : Fin 24) := b.testBit i.val

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_104161.main) := by
  intro h
  have c : ∀ p q r : Fin 25, p.val + q.val + r.val = 24 →
      cyclicBlockCounts (word 5855850) p q r = cyclicBlockCounts (word 6904170) p q r := by
    intro p
    fin_cases p <;> decide +kernel
  obtain ⟨t, ht⟩ := h 24 (word 5855850) (word 6904170) fun p q r hp =>
    c ⟨p, by omega⟩ ⟨q, by omega⟩ ⟨r, by omega⟩ hp
  exact (by decide +kernel : ¬ ∃ t : Fin 24, ∀ i,
      cyclicBit (word 5855850) i t = word 6904170 i)
    ⟨⟨t % 24, by omega⟩, fun i => by simpa only [cyclicBit, Nat.add_mod_mod] using ht i⟩
