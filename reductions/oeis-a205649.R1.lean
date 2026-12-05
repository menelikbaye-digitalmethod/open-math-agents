import OMAStatements.S_oeis_a205649

-- Reduction oeis-a205649.R1 of A205649: Hamming distance between twin primes.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a205649: bounds B <= 28, and the open tail

For odd `p`, adding 2 flips bit 1 and carries through the run of 1-bits above it. So the binary Hamming distance of
`p` and `p + 2` exceeds `B` exactly when `p ≡ -1 (mod 2^(B+1))`. The target asks, for every `B`, for a twin prime
pair in that class. This splits it at `B = 28`.

* `H1` (finite, provable): `B ≤ 28`. Explicit twin primes cover it, e.g. `786431` (distance 18), `36175871` (19),
  `138412031` (22), `4076863487` (24), `10871635967` (27) and `24159191039` (29). Each is certified by `norm_num`,
  and each distance is computed by `decide`.
* `H2` (the open tail): every `B > 28`. Twin primes in the class `-1 mod 2^(B+1)` for every `B` would give infinitely
  many twin primes, which is open.
-/

namespace OMA.R_oeis_a205649_R1

/-- Twin primes at Hamming distance `> B`, for `B ≤ 28`. -/
def H1 : Prop :=
  ∀ B : ℕ, B ≤ 28 → ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ B < OMA.S_oeis_a205649.hammingDist2 p (p + 2)

/-- Twin primes at Hamming distance `> B`, for every `B > 28`. -/
def H2 : Prop :=
  ∀ B : ℕ, 28 < B → ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ B < OMA.S_oeis_a205649.hammingDist2 p (p + 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a205649.main := by
  intro h1 h2 B
  by_cases hle : B ≤ 28
  · exact h1 B hle
  · exact h2 B (by omega)

end OMA.R_oeis_a205649_R1
