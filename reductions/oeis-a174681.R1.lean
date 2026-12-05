import OMAStatements.S_oeis_a174681

-- Reduction oeis-a174681.R1 of A174681: Half-sums (averages) of two primes with prime subscripts.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A174681 / PIP-Goldbach: the split by the residue class of the even number modulo 3

The conjecture is `∃ N, ∀ m ≥ N, Even m → ∃ p q, IsPIP p ∧ IsPIP q ∧ m = p + q`
(`IsPIP p` = `p = prime i` for a prime `i`; the primes with prime subscript are A006450:
3, 5, 11, 17, 31, 41, 59, 67, 83, 109, ...).

The prime `3` is itself a term of A006450 (`3 = prime 2`), and it is the **only** term that is
divisible by `3`: every `IsPIP p` is prime (`isPIP_prime`), so `3 ∣ p` forces `p = 3`
(`isPIP_mod_three`). Hence for an even `m` the residue class of `m` modulo `3` decides which
summand classes are available, and the three classes are genuinely different binary problems:

* `m ≡ 0 (mod 3)`: `m ≥ 8` is never `3 + 3`, so both summands are `≢ 0 (mod 3)` and they must be
  `1` and `2` modulo `3` in opposite order. The small prime `3` is unavailable, the singular
  series of the class is the largest, and no summand can be pinned down to `3`.
* `m ≡ 1 (mod 3)`: writing `p = 3` leaves the single linear form `m - 3`, which has to be a term
  of A006450 again; the class also allows both summands `≡ 2 (mod 3)`. So the class contains a
  cheap sub-family (`3 + IsPIP (m - 3)`, a statement about one linear form) besides the genuine
  binary problem.
* `m ≡ 2 (mod 3)`: writing `p = 3` again leaves `m - 3` (now `≡ 2 (mod 3)`), and the remaining
  shape is both summands `≡ 1 (mod 3)`.

`main` is the case split on `m % 3` (with the three thresholds combined by `max`); the three
hypotheses `H1`, `H2`, `H3` are the three residue classes, each an open problem of the same
flavour as the target. This is exactly the split of the sibling OEIS problem A103151
(`reductions/OeisA103151.conjecture.R1.lean`) along the residue classes of `3`.

*References:* [A174681](https://oeis.org/A174681), [A006450](https://oeis.org/A006450).
-/

namespace OMA.R_oeis_a174681_R1

open OMA.S_oeis_a174681

/-- Every prime with prime subscript is a prime: `prime i = Nat.nth Nat.Prime (i - 1)`. -/
theorem isPIP_prime {p : ℕ} (h : IsPIP p) : p.Prime := by
  obtain ⟨i, -, rfl⟩ := h
  exact Nat.prime_nth_prime (i - 1)

/-- `3` is the only prime with prime subscript that is divisible by `3`. -/
theorem isPIP_mod_three {p : ℕ} (h : IsPIP p) (h3 : p % 3 = 0) : p = 3 := by
  have hp : p.Prime := isPIP_prime h
  have hdvd : 3 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr h3
  exact (hp.dvd_iff_eq (by norm_num : (3 : ℕ) ≠ 1)).mp hdvd

/-- The class `m ≡ 0 (mod 3)`, where the prime `3` is not available as a summand. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ m : ℕ, N ≤ m → Even m → m % 3 = 0 →
    ∃ p q : ℕ, IsPIP p ∧ IsPIP q ∧ m = p + q

/-- The class `m ≡ 1 (mod 3)`, which contains the cheap family `3 + IsPIP (m - 3)`. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ m : ℕ, N ≤ m → Even m → m % 3 = 1 →
    ∃ p q : ℕ, IsPIP p ∧ IsPIP q ∧ m = p + q

/-- The class `m ≡ 2 (mod 3)`, where `3 + IsPIP (m - 3)` is again the cheap family. -/
def H3 : Prop :=
  ∃ N : ℕ, ∀ m : ℕ, N ≤ m → Even m → m % 3 = 2 →
    ∃ p q : ℕ, IsPIP p ∧ IsPIP q ∧ m = p + q

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a174681.main := by
  rintro ⟨N1, h1⟩ ⟨N2, h2⟩ ⟨N3, h3⟩
  refine ⟨max N1 (max N2 N3), ?_⟩
  intro m hm he
  have hlt : m % 3 < 3 := Nat.mod_lt m (by decide)
  have hcases : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hcases with h | h | h
  · exact h1 m (le_trans (le_max_left N1 (max N2 N3)) hm) he h
  · exact h2 m (le_trans (le_trans (le_max_left N2 N3) (le_max_right N1 (max N2 N3))) hm) he h
  · exact h3 m (le_trans (le_trans (le_max_right N2 N3) (le_max_right N1 (max N2 N3))) hm) he h

end OMA.R_oeis_a174681_R1
