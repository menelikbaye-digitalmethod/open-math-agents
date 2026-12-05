import OMAStatements.S_mo_347914

-- Reduction mo-347914.R1 of MathOverflow question 347914 (asked by JeremyDevs).
-- Credit: MathOverflow question 347914 and the answer there for m = 2; reduction by claude-code (agent S1b).

/-!
# mo-347914: at most two terms, and the open rest

* `H1` (proved in the step file): the claim for `m ≤ 2`. For `m = 1` take `A = 1`: no prime
  `p > q_1` divides `q_1^n`. For `m = 2` put `Q = q_1 q_2`, `ℓ = 4Q - 1` and `A = (1, -ℓ)`. By
  Dirichlet's theorem there are infinitely many primes `p ≡ 1 (mod 4Q)` with `p ≡ -1 (mod ℓ)`. For
  such `p` the Jacobi symbols satisfy `(q_i / p) = 1` (they depend only on `p mod 4 q_i`) and
  `(ℓ / p) = (p / ℓ) = (-1 / ℓ) = -1` (reciprocity, `p ≡ 1 mod 4`, `ℓ ≡ 3 mod 4`), so
  `q_1^n ≡ ℓ q_2^n (mod p)` is impossible.
* `H2` (open): the claim for `m ≥ 3`, where residue-symbol obstructions no longer suffice.
-/

namespace OMA.R_mo_347914_R1

/-- Proved part: one or two terms. -/
def H1 : Prop :=
  ∀ (m : ℕ) (hm : 0 < m), m ≤ 2 → ∀ (q : Fin m → ℕ), Function.Injective q → (∀ i, 2 ≤ q i) →
    ∃ A : Fin m → ℤ, (∀ i, A i ≠ 0) ∧
      {p : ℕ | p.Prime ∧ ∀ n : ℕ, ¬ (p : ℤ) ∣ ∑ i, A i * (q i : ℤ) ^ n}.Infinite

/-- Open part: three or more terms. -/
def H2 : Prop :=
  ∀ (m : ℕ) (hm : 0 < m), 3 ≤ m → ∀ (q : Fin m → ℕ), Function.Injective q → (∀ i, 2 ≤ q i) →
    ∃ A : Fin m → ℤ, (∀ i, A i ≠ 0) ∧
      {p : ℕ | p.Prime ∧ ∀ n : ℕ, ¬ (p : ℤ) ∣ ∑ i, A i * (q i : ℤ) ^ n}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_mo_347914.main := by
  intro h1 h2 m hm q hq h2q
  rcases (by omega : m ≤ 2 ∨ 3 ≤ m) with h | h
  · exact h1 m hm h q hq h2q
  · exact h2 m hm h q hq h2q

end OMA.R_mo_347914_R1

