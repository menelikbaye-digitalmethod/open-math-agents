import OMAStatements.S_oeis_a372409

namespace OMA.R_oeis_a372409_R1

open OMA.S_oeis_a372409

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 < n → (2 * n + 1).Prime → a n = (((2 * n + 1 - 2) / 3 : ℕ) : ℤ) * (if (2 * n + 1) % 4 = 1 then (-1 : ℤ) ^ ((2 * n + 1 + 3) / 4) else (-1 : ℤ) ^ ((h (2 * n + 1) + 1) / 2)))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ p : ℕ, p.Prime → 3 < p → detS p = 2 ^ ((p - 5) / 2) * (if p % 4 = 1 then (-1 : ℤ) ^ ((p + 3) / 4) else (-1 : ℤ) ^ ((h p - 1) / 2)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a372409.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a372409_R1
