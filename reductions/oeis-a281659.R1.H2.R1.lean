import OMAReductions.R_oeis_a281659_R1

namespace OMA.R_oeis_a281659_R1_H2_R1

open OMA.S_oeis_a281659

def H1 : Prop :=
  ∀ n : ℕ, Odd n → ¬ IsSquare n → n ≠ 71 → n ≠ 85 → 0 < a n

def H2 : Prop :=
  ∀ n : ℕ, 0 < a n ↔ ∃ x y z w : ℕ, P n x y z w

theorem main : H1 → H2 → OMA.R_oeis_a281659_R1.H2 := by
  intro hcore hbridge n hodd hnsq h71 h85
  exact (hbridge n).mp (hcore n hodd hnsq h71 h85)

end OMA.R_oeis_a281659_R1_H2_R1
