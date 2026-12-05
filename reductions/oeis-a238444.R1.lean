import OMAStatements.S_oeis_a238444

-- Reduction oeis-a238444.R1 of A238444: a(n) is the number of (not necessarily distinct) integers i!+(prime(n)-1)!/i!, i=1,2,...,prime(n)-2, which are divisible by prime(
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Translate the divisibility count into a statement about factorials modulo `p`.

* `H1` (Wilson bridge): for a prime `p ≥ 5`, `count p = 2 + #{2 ≤ i ≤ p-3 : i! ≡ ±1 (mod p)}`.
  By Wilson, `(p-1)!/i! ≡ -(i!)⁻¹`, so `p ∣ i! + (p-1)!/i!` iff `(i!)^2 ≡ 1`, i.e. `i! ≡ ±1`; the
  indices `i = 1` and `i = p - 2` (where `(p-2)! ≡ 1`) always count.
* `H2` is the open core: infinitely many primes `p ≥ 5` have no factorial `i!` with
  `2 ≤ i ≤ p-3` congruent to `±1` modulo `p`.
-/

namespace OMA.R_oeis_a238444_R1

open OMA.S_oeis_a238444

/-- Wilson bridge: the count is 2 plus the number of middle factorials that are `±1` mod `p`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    count p = 2 + ((Finset.Icc 2 (p - 3)).filter
      (fun i => (i.factorial : ZMod p) = 1 ∨ (i.factorial : ZMod p) = -1)).card

/-- The open core: infinitely many primes have no middle factorial congruent to `±1`. -/
def H2 : Prop :=
  {p : ℕ | p.Prime ∧ 5 ≤ p ∧ ∀ i ∈ Finset.Icc 2 (p - 3),
    (i.factorial : ZMod p) ≠ 1 ∧ (i.factorial : ZMod p) ≠ -1}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a238444.main := by
  intro h1 h2
  refine h2.mono ?_
  rintro p ⟨hp, h5, hnone⟩
  refine ⟨hp, ?_⟩
  rw [h1 p hp h5, Finset.card_eq_zero.mpr]
  rw [Finset.filter_eq_empty_iff]
  intro i hi hpm
  rcases hpm with h | h
  · exact (hnone i hi).1 h
  · exact (hnone i hi).2 h

end OMA.R_oeis_a238444_R1
