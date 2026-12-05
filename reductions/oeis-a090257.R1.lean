import OMAStatements.S_oeis_a090257

-- Reduction oeis-a090257.R1 of OEIS A090257 (least square such that every initial concatenation is prime).
-- Credit: OEIS A090257; reduction by claude-code (agent S2c).

/-!
# A090257: the terms are multiples of 9; the existence of the next square is open

* `H1` (proved in the step file): `9 ∣ a n` for every `n > 1`. The concatenation starts at `11 ≡ 2 (mod 3)`.
  Appending `m` multiplies by a power of 10 (`≡ 1 mod 3`) and adds `m`, so a square `m ≡ 1 (mod 3)` would
  give a multiple of 3 that is at least 21, not a prime. Hence the chosen square is `≡ 0 (mod 3)`, so it is a
  multiple of 9, and the concatenation stays `≡ 2 (mod 3)`. If no square is admissible the term is
  `sInf ∅ = 0` and the concatenation is unchanged.
* `H2` (open): at every step some square extends the concatenation to a prime.
-/

namespace OMA.R_oeis_a090257_R1

open OMA.S_oeis_a090257

/-- Proved part: every term after the first two is a multiple of 9. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → 9 ∣ a n

/-- Open part: a next square always exists. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 0 < m ∧ IsSquare m ∧
    ((s n).1 * 10 ^ (Nat.digits 10 m).length + m).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a090257.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a090257_R1

