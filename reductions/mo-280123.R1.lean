import OMAStatements.S_mo_280123

namespace OMA.R_mo_280123_R1

/-- Every represented sum satisfies the local coprimality obstruction, without a cutoff. -/
def H1 : Prop := ∀ m n k : ℕ, 0 < m → 0 < n → (∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = k ∧ (m * a ^ 2 + n * b ^ 2).Prime ∧
       2 < m * a ^ 2 + n * b ^ 2) → Nat.Coprime k (m + n)

/-- The converse, for sufficiently large sums with the obstruction absent. -/
def H2 : Prop := ∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n →
  ∃ N : ℕ, ∀ k : ℕ, N < k → Nat.Coprime k (m + n) → (∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = k ∧ (m * a ^ 2 + n * b ^ 2).Prime ∧
       2 < m * a ^ 2 + n * b ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_mo_280123.main := by
  intro h1 h2 m n hm hn hc
  obtain ⟨N, hN⟩ := h2 m n hm hn hc
  exact ⟨N, fun k hk => ⟨h1 m n k hm hn, hN k hk⟩⟩

end OMA.R_mo_280123_R1
