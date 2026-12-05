import OMAStatements.S_oeis_a223893

/-!
Finite-range reduction of oeis-a223893 at N = 200.
-/
-- Credit: @gblacher2

namespace OMA.R_oeis_a223893_R1

def H1 : Prop := ∀ n : ℕ, n ≤ 200 → 6 < n → ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = n

def H2 : Prop := ∀ n : ℕ, 200 < n → 6 < n → ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a223893.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 200 n with h | h
  · exact h2 n h hn
  · exact h1 n h hn

end OMA.R_oeis_a223893_R1
