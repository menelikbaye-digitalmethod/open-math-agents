import OMAStatements.S_oeis_a016813

-- Problem oeis-a016813: an odd m has (3m+1)/2 even exactly when m = 4n + 1 for some n.
-- Upstream: statements/oeis-a016813.lean (declaration OMA.S_oeis_a016813.main)
-- Credit: @follperson, assisted by Codex (gpt-6.2-astra), for the shorter proof below.
-- Original Lean proof by Cole Lyles.
--
-- Odd m is a descender exactly when its remainder modulo 4 is 1.

theorem OMA.solution : type_of% @OMA.S_oeis_a016813.main := by
  rintro m ⟨k, hk⟩
  have residue := @Nat.mod_eq_iff m 4 1
  simp at residue
  erw [Nat.even_iff, ← residue]
  omega
