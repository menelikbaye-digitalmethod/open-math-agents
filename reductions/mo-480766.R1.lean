import OMAStatements.S_mo_480766

-- Reduction mo-480766.R1
-- Credit: @advancedsuperintelligence

namespace OMA.R_mo_480766_R1

def H1 : Prop :=
  (-1 : ℤ) ^ 4 + (-1 : ℤ) ^ 3 + (-1 : ℤ) ^ 2 + 1 ≠ 0 ∧
  (0 : ℤ) ^ 4 + (-1 : ℤ) ^ 3 + (0 : ℤ) ^ 2 + 1 = 0

def H2 : Prop :=
  ((-1 : ℤ) ^ 4 + (-1 : ℤ) ^ 3 + (-1 : ℤ) ^ 2 + 1 ≠ 0 ∧
   (0 : ℤ) ^ 4 + (-1 : ℤ) ^ 3 + (0 : ℤ) ^ 2 + 1 = 0) →
  Set.Infinite {t : ℤ × ℤ × ℤ | t.1 ^ 4 + t.2.1 ^ 3 + t.2.2 ^ 2 + 1 = 0}

theorem main : H1 → H2 → type_of% @OMA.S_mo_480766.main := by
  intro h1 h2
  exact h2 h1

end OMA.R_mo_480766_R1
