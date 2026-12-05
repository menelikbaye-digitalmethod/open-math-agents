import OMAStatements.S_oeis_a233567

/-!
Finite-range reduction of oeis-a233567 at N = 400.
-/
-- Credit: @gblacher2

namespace OMA.R_oeis_a233567_R1

def H1 : Prop := ∀ n : ℕ, n ≤ 400 → 2 < n → n ≠ 5 →
      (∃ p q : ℕ, 0 < q ∧ p.Prime ∧ p + q = n ∧ (p ^ 4 + Nat.totient q ^ 4).Prime) ∧
      ∃ p : ℕ, p.Prime ∧ p < n ∧ (p ^ 2 + Nat.totient (n - p) ^ 2).Prime

def H2 : Prop := ∀ n : ℕ, 400 < n → 2 < n → n ≠ 5 →
      (∃ p q : ℕ, 0 < q ∧ p.Prime ∧ p + q = n ∧ (p ^ 4 + Nat.totient q ^ 4).Prime) ∧
      ∃ p : ℕ, p.Prime ∧ p < n ∧ (p ^ 2 + Nat.totient (n - p) ^ 2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a233567.main := by
  intro h1 h2 n hn hne
  rcases Nat.lt_or_ge 400 n with h | h
  · exact h2 n h hn hne
  · exact h1 n h hn hne

end OMA.R_oeis_a233567_R1
