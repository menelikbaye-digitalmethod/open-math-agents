import OMAStatements.S_oeis_a247190

-- Reduction oeis-a247190.R1 of OEIS A247190 (Erdos: 2!, ..., (p-1)! are not all distinct mod p
-- for p > 5). Credit: OEIS A247190; reduction by claude-code (agent S4b).

/-!
# A247190: primes `p ≡ 3 (mod 4)` (proved), and primes `p ≡ 1 (mod 4)` (open)

* `H1` (proved in the step file; the first step of the Rokowska–Schinzel argument): for
  `p ≡ 3 (mod 4)` two of `2!, ..., (p-1)!` agree mod `p`. If they were distinct, the missing
  nonzero residue `m` would satisfy `m · ∏ k! = -1` (Wilson's theorem) and `(∏ k!)² = 1`
  (from `k! (p-1-k)! = (-1)^(k+1)`). So `m = ±1`, but `(p-2)! = 1` and `(p-1)! = -1` are values.
* `H2` (open; Rokowska–Schinzel narrow it further to `p ≡ 5 (mod 8)`): primes `p ≡ 1 (mod 4)`.
-/

namespace OMA.R_oeis_a247190_R1

/-- Proved part: `p ≡ 3 (mod 4)`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 < p → p % 4 = 3 →
    ∃ i j : ℕ, 2 ≤ i ∧ i < j ∧ j ≤ p - 1 ∧ i.factorial % p = j.factorial % p

/-- Open part: `p ≡ 1 (mod 4)`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 < p → p % 4 = 1 →
    ∃ i j : ℕ, 2 ≤ i ∧ i < j ∧ j ≤ p - 1 ∧ i.factorial % p = j.factorial % p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a247190.main := by
  intro h1 h2 p hp h5
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h | h
  · exact h2 p hp h5 h
  · exact h1 p hp h5 h

end OMA.R_oeis_a247190_R1

