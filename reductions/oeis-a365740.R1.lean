import OMAStatements.S_oeis_a365740

-- Reduction oeis-a365740.R1 of A365740: Length of the longest subsequence of {m: 1<=m<=n, m not prime} on which the Euler totient function phi A000010 is nondecreasing.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a365740: an upper bound for composite chains, and the prime chain

The target says the longest φ-nondecreasing subsequence of the non-primes up to `n` (`a n`) is shorter by more
than `2` than the longest one of `1, …, n` (`b n`), for every `n ≥ 31957`. The prime counting function
`π n` sits between the two:

* `H2` (lower bound for `b`): `π n + 64 ≤ b n`. This is a real lemma with a finite proof: one explicit
  φ-nondecreasing chain `C ⊆ [1, 31957]` with `π 31957 + 64 = 3492` elements, followed by all primes in
  `(31957, n]` (each has `φ p = p - 1 ≥ 31957 ≥ φ c` for `c ∈ C`). The constant is sharp: `b n = π n + 64` for
  every `n` in `[31951, 2·10^6]` (computed; Pollack–Pomerance–Treviño checked it up to `10^7`).
* `H1` (the open core): `a n ≤ π n + 61`. This is an explicit form of the statement that φ-monotone sets of
  composites are eventually shorter than the primes. Equality holds at `n = 31957` (`a = 3489`, `π = 3428`).
  For `31957 ≤ n ≤ 2·10^6` the maximum of `a n - π n` is `61`, attained only at `31957`, and `a n - π n` falls
  to `-1908` at `2·10^6`.

`main` combines them: `a n + 2 ≤ π n + 63 < π n + 64 ≤ b n`.
-/

namespace OMA.R_oeis_a365740_R1

/-- The open core: φ-nondecreasing sets of non-primes up to `n` have at most `π n + 61` elements. -/
def H1 : Prop := ∀ n : ℕ, 31957 ≤ n → OMA.S_oeis_a365740.a n ≤ Nat.primeCounting n + 61

/-- The prime chain: `1, …, n` contains a φ-nondecreasing subsequence of length `π n + 64`. -/
def H2 : Prop := ∀ n : ℕ, 31957 ≤ n → Nat.primeCounting n + 64 ≤ OMA.S_oeis_a365740.b n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a365740.main := by
  intro h1 h2 n hn
  have ha := h1 n hn
  have hb := h2 n hn
  omega

end OMA.R_oeis_a365740_R1
