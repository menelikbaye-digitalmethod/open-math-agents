import OMAReductions.R_oeis_a320574_R1

/-!
# Reduction oeis-a320574.R1.H1.R1: even vs odd board sizes

The parent says that no optimum placement of size `n > 3` is a transposition
(`σ⁻¹ = σ`). That family splits into even `n` (H1) and odd `n` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a320574_R1_H1_R1

open OMA.S_oeis_a320574

def H1 : Prop :=
  ∀ n : ℕ, Even n → 3 < n → ∀ σ ∈ opt n, σ⁻¹ ≠ σ

def H2 : Prop :=
  ∀ n : ℕ, Odd n → 3 < n → ∀ σ ∈ opt n, σ⁻¹ ≠ σ

theorem main : H1 → H2 → OMA.R_oeis_a320574_R1.H1 := by
  intro heven hodd n hn σ hσ
  rcases Nat.even_or_odd n with h | h
  · exact heven n h hn σ hσ
  · exact hodd n h hn σ hσ

end OMA.R_oeis_a320574_R1_H1_R1
