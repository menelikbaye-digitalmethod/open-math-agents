import OMAStatements.S_oeis_a090483

/-!
# A090483: splitting Wasserman's conjecture into its two directions

The conjecture says that the values `n ≥ 1` not of the form `tau(p-1) + tau(p+1)` (`p` prime)
are exactly `1, 2, 4, 6, 9, 15, 19`. It is the conjunction of two independent claims:

* `H1`: none of `1, 2, 4, 6, 9, 15, 19` is attained by a prime. This direction can be settled by
  elementary divisor counting: for `p ≥ 5` one has `tau(p-1) ≥ 3` and `tau(p+1) ≥ 4`; an odd sum
  forces `p - 1 = m^2` (as `p + 1 = k^2` would make `p = (k-1)(k+1)`), and writing
  `m = 2^a u` with `u` odd, `p + 1 = 2 (m^2/2 + 1)`, the cases `9, 15, 19` are excluded by the
  primality of `4^a + 1` for small `a`, a parity argument modulo 8 and an argument modulo 3.
* `H2`: every other `n ≥ 1` is attained by some prime. This is the open part (it was checked up
  to `n = 200`); for odd `n` it asks for primes of the form `m^2 + 1` with prescribed divisor
  counts of `m^2` and `m^2 + 2`.
-/

namespace OMA.R_oeis_a090483_R1

open OMA.S_oeis_a090483

/-- None of the listed values is attained by a prime. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → tau (p - 1) + tau (p + 1) ∉ ({1, 2, 4, 6, 9, 15, 19} : Set ℕ)

/-- Every other positive value is attained by a prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ∉ ({1, 2, 4, 6, 9, 15, 19} : Set ℕ) →
    ∃ p : ℕ, p.Prime ∧ tau (p - 1) + tau (p + 1) = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a090483.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hn, hno⟩
    by_contra hnot
    obtain ⟨p, hp, hpn⟩ := h2 n hn hnot
    exact hno ⟨p, hp, hpn⟩
  · intro hmem
    refine ⟨?_, ?_⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      omega
    · rintro ⟨p, hp, hpn⟩
      exact h1 p hp (hpn ▸ hmem)

end OMA.R_oeis_a090483_R1
