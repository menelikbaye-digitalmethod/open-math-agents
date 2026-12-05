import OMAStatements.S_oeis_a059799

/-!
Proof. The set `{n | n.Prime ∧ ∃ k, k ^ 2 = n + reverseDecimal n}` satisfies the defining
membership condition, and any two sets satisfying it have the same members, hence are equal
by set extensionality.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a059799.main := by
  refine ⟨{n | Nat.Prime n ∧ ∃ k : ℕ, k ^ 2 = n + OMA.S_oeis_a059799.reverseDecimal n},
    fun n => Iff.rfl, ?_⟩
  intro t ht
  ext n
  exact ht n
