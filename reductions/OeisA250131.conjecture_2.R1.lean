import FormalConjectures.OEIS.«250131»
-- Credit: @LordMike
-- H1 and H2 are copied word for word from the merged reduction OeisA250131.conjecture_1.R1 by @eltociear;
-- H1 has a merged proof (OeisA250131.conjecture_1.R1.H1, by @sprajs).

/-!
# The strong form of Shevelev's sieve conjecture for A250131

`conjecture_2` says that the image of the sieved indices under `b` is exactly the set of primes.
It is `conjecture_1` (every sieve survivor is prime) together with the reverse inclusion. The reverse
inclusion needs only that every prime occurs as some `b k` with `k ≥ 1`: the least such `k` survives
the sieve, since the only divisors of a prime `p` are `1` (removed by the sieve) and `p` (which does
not occur earlier, by minimality).

So the hypotheses are those of the merged `OeisA250131.conjecture_1.R1`, word for word, plus one:
* `H1` (merged proof): every sieved `n ≤ 79` has `b n` prime (the tabulated range).
* `H2` (open, from R1): every sieved `n > 79` has `b n` prime.
* `H3` (open, new): every prime occurs as a term `b k`, `k ≥ 1`. This is the surjectivity half of
  the strong form. The values `b k` are normalised digit sums of `3 ^ (k - 2)`, of size at most
  about `k / 2`; the first eight primes occur by index `76`, and nothing is known in general.
-/

namespace OMA.R_OeisA250131_conjecture_2_R1

/-- The tabulated range: the sieved indices `1, 2, 16, 27, 36, 50, 64, 76` (all `≤ 79`) have
`b n = 2, 3, 5, 7, 11, 13, 17, 19` (table of `a n` for `n = 1..77` in OEIS A250131). -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 79 → n ∈ OeisA250131.sievedIndices → (OeisA250131.b n).Prime

/-- The open tail: every sieved `n > 79` has `b n` prime; the first eight surviving values are
`2, 3, 5, 7, 11, 13, 17, 19`, and beyond that nothing is known. -/
def H2 : Prop :=
  ∀ n : ℕ, 79 < n → n ∈ OeisA250131.sievedIndices → (OeisA250131.b n).Prime

/-- Every prime occurs as a term `b k` with `k ≥ 1`. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ k : ℕ, 1 ≤ k ∧ OeisA250131.b k = p

theorem least_mem (p : ℕ) (hp : p.Prime) (h : ∃ k : ℕ, 1 ≤ k ∧ OeisA250131.b k = p) :
    ∃ k ∈ OeisA250131.sievedIndices, OeisA250131.b k = p := by
  classical
  have hk := Nat.find_spec h
  refine ⟨Nat.find h, ⟨hk.1, by rw [hk.2]; exact hp.ne_one, ?_⟩, hk.2⟩
  rintro j ⟨hj1, hjk, hjne⟩ hdvd
  rw [hk.2] at hdvd
  rcases (Nat.dvd_prime hp).1 hdvd with h1 | h1
  · exact hjne h1
  · exact Nat.find_min h hjk ⟨hj1, h1⟩

theorem main : H1 → H2 → H3 → type_of% @OeisA250131.conjecture_2 := by
  intro h1 h2 h3
  ext p
  constructor
  · rintro ⟨n, hn, rfl⟩
    by_cases h : n ≤ 79
    · exact h1 n h hn
    · exact h2 n (Nat.lt_of_not_le h) hn
  · intro hp
    exact least_mem p hp (h3 p hp)

end OMA.R_OeisA250131_conjecture_2_R1
