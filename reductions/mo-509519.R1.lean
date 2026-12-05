import OMAStatements.S_mo_509519

namespace OMA.R_mo_509519_R1
open OMA.S_mo_509519

def H1 : Prop := ∀ i < 10000, 3 < Nat.nth Nat.Prime i → ¬ (IsRecord i ∧ IsRecord (i+1))

def H2 : Prop := ∀ i ≥ 10000, IsRecord i → gap (i+1) ≤ gap i ∨ ∃ j < i, gap (i+1) ≤ gap j

theorem main : H1 → H2 → type_of% @OMA.S_mo_509519.main := by
  intro small tail i hp
  by_cases hi : i < 10000
  · exact small i hi hp
  · rintro ⟨a,b⟩
    rcases tail i (by omega) a with h | ⟨j,hj,h⟩
    · exact (Nat.not_lt_of_ge h) (b i (by omega))
    · exact (Nat.not_lt_of_ge h) (b j (by omega))

end OMA.R_mo_509519_R1
