import OMAStatements.S_oeis_a218867

/-!
Reduction `oeis-a218867.R1`: split Zhi-Wei Sun's conjecture into `n ≤ 50150` and `50150 < n`.
-- Credit: @gblacher2
-/

namespace OMA.R_oeis_a218867_R1

open OMA.S_oeis_a218867

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 50150 → 50000 < n → n ∉ ({50627, 61127, 66503} : Finset ℕ) →
    ∃ p q : ℕ, Counted n p q

def H2 : Prop :=
  ∀ n : ℕ, 50150 < n → 50000 < n → n ∉ ({50627, 61127, 66503} : Finset ℕ) →
    ∃ p q : ℕ, Counted n p q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a218867.main := by
  intro h1 h2 n hgt hne
  rcases Nat.lt_or_ge 50150 n with h | h
  · exact h2 n h hgt hne
  · exact h1 n h hgt hne

end OMA.R_oeis_a218867_R1
