import Mathlib

/-!
# OEIS A399880: the Artin density factor of `n`

Source: https://oeis.org/A399880
A399880 (offset 1, terms 0, 1, 1, 0, 20, 1, 1, 3, 0, ...) is the numerator and A399881 the
denominator of `Artin(n)`, where `Artin(n) * C` is the relative density of the primes with
primitive root `n` among the primes, and `C = ∏_{p prime} (1 - 1/(p^2 - p))` is Artin's constant
(A005596); A399882/A399883 are the numerator and denominator of `Artin(-n)`. The entry
(Jianing Song, Sep 14 2026) says: "For |n|>1, write n = (b^2*c)^k where b^2*c is not a prime
power and c is squarefree. Artin's conjecture gives:
(i) If c == 2, 3 (mod 4), then Artin(n) = Product_{q|k prime} q*(q-2)/(q^2-q-1);
(ii) If c == 1 (mod 4), set S := {p prime : p divides c, p does not divide k},
T := {q prime: q divides c, q divides k}, U := {q prime : q does not divide c, q divides k}, then
Artin(n) = (((Product_{p in S} p^2-p-1)*(Product_{q in T} q*(q-2)) - (Product_{p in S} -1)*
(Product_{q in T} -q)) / ((Product_{p in S} p^2-p-1)*(Product_{q in T} q^2-q-1))) *
(Product_{q in U} q*(q-2)/(q^2-q-1))." The formula is the one of Klurman, Shparlinski and
Teräväinen (Bull. London Math. Soc. 57 (2025)). It is Artin's primitive root conjecture (1927) in
its corrected form, which Hooley (1967) proved under the Riemann hypothesis for the Kummer fields
`ℚ(ζ_m, n^(1/m))`; it is unconditionally open for every nonsquare `n ≠ -1`. We state that for
every integer `n` with `|n| > 1` the relative density exists and equals `Artin(n) * C`, with
`Artin(n)` given by (i), (ii).

Conventions. `n` ranges over the integers with `|n| > 1`, as in the formula line of the entry
(A399880/A399881 tabulate `n > 0`, A399882/A399883 tabulate `n < 0`). "b^2*c is not a prime
power" must mean "not a perfect power": otherwise no decomposition exists for prime powers such
as `n = 8 = 2^3`, while `a(8)/A399881(8) = 3/5` is case (i) with `b = 1`, `c = 2`, `k = 3`; this
also matches the entry's comment "and so n is not a perfect power". Perfect powers are taken in
`ℤ` (`b^2 * c ≠ u^v` for all integers `u` and all `v ≥ 2`), so `-8 = (-2)^3` has `b = 1`,
`c = -2`, `k = 3`. We take `b ≥ 0` (only `b^2` occurs) and `c` a signed squarefree integer, and
the base `b^2 * c` has the sign of `n`: for `n < 0` this is forced (and `k` is odd), for `n > 0`
it is the hypothesis `0 < c`. (The decompositions of a positive `n` with a negative base that
this hypothesis excludes have even `k`, so `n` is a square, and the formula gives `0` for them
too.) So `main` takes `n : ℤ`, `b k : ℕ`, `c : ℤ` with `|n| > 1`, `k ≥ 1`, `c` squarefree,
`0 < n → 0 < c`, `b^2 * c` not a perfect power and `n = (b^2 * c)^k`. These conditions force
`|b^2 * c| ≥ 2` (since `0 = 0^2`, `1 = 1^2`, `-1 = (-1)^3`), and every `n` with `|n| > 1` has
exactly one such decomposition (`k` is the largest exponent with `n` a perfect `k`-th power
of an integer of the sign of `n`, and `c` is the signed squarefree part of that base). The
residue `c (mod 4)` is that of the signed integer `c`, computed with `Int.emod` (so `c = -3`
is `1 (mod 4)` and `c = -1` is `3 (mod 4)`), and "p divides c" means `p` divides `|c|`, so
`c.natAbs.primeFactors` is used. Case (i) is the `else` branch of `artinFactor`, since a
squarefree `c` is never `0 (mod 4)`. The prime products in (ii) are over
`S = primeFactors |c| \ primeFactors k`, `T = primeFactors |c| ∩ primeFactors k`,
`U = primeFactors k \ primeFactors |c|`; all denominators are nonzero because `q^2 - q - 1 ≥ 1`
for primes `q`. `n` is a primitive root modulo the prime `p` when
`orderOf (n : ZMod p) = p - 1`; so primes dividing `n` never count, and `p = 2` counts for odd
`n` (finitely many primes do not change the density). Relative density among the primes means
that `#{p ≤ N prime : n is a primitive root mod p} / π(N)` tends to the given value as
`N → ∞`, with `π(N) = Nat.primeCounting N`. Artin's constant is the infinite product `∏'` over
`Nat.Primes` (the product converges absolutely, all factors are in `[1/2, 1)`). For squares `n`
(even `k`) the formula gives `0` and the statement is easy; the content is the case of odd `k`.
`FormalConjectures/Wikipedia/ArtinPrimitiveRootsConjecture.lean` states the case `k = 1` with
`c ≢ 1 (mod 4)` (for integers) and the case of odd `k > 1` for positive `n` only, but not the
case `k = 1`, `c ≡ 1 (mod 4)` (for example `n = 5, 13, 21, -3, -7`) nor negative perfect powers
(for example `n = -8, -27`), which this statement includes. Check: `artinFactor c k` reproduces
`A399880(n)/A399881(n)` and `A399882(n)/A399883(n)` for `n = 2..75` (all listed terms, so the
integers `2 ≤ |n| ≤ 75`) and the eight examples `Artin(21^k)`, `k = 1, 3, 7, 21`, and
`Artin((-15)^k)`, `k = 1, 3, 5, 15`, of the two entries.

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a399880

/-- Artin's constant `C = ∏_{p prime} (1 - 1/(p * (p - 1)))` (A005596). -/
noncomputable def artinConstant : ℝ :=
  ∏' p : Nat.Primes, (1 - 1 / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1)))

/-- The entry's factor `Artin(n)` for `n = (b^2 * c)^k`, as a function of the signed squarefree
`c` and of `k`: formula (i) if `c ≢ 1 (mod 4)`, formula (ii) if `c ≡ 1 (mod 4)`; the primes
dividing `c` are those dividing `|c|`. -/
def artinFactor (c : ℤ) (k : ℕ) : ℚ :=
  if c % 4 = 1 then
    ((∏ p ∈ c.natAbs.primeFactors \ k.primeFactors, ((p : ℚ) ^ 2 - p - 1)) *
          (∏ q ∈ c.natAbs.primeFactors ∩ k.primeFactors, (q : ℚ) * (q - 2)) -
        (∏ _p ∈ c.natAbs.primeFactors \ k.primeFactors, (-1 : ℚ)) *
          (∏ q ∈ c.natAbs.primeFactors ∩ k.primeFactors, -(q : ℚ))) /
      ((∏ p ∈ c.natAbs.primeFactors \ k.primeFactors, ((p : ℚ) ^ 2 - p - 1)) *
        (∏ q ∈ c.natAbs.primeFactors ∩ k.primeFactors, ((q : ℚ) ^ 2 - q - 1))) *
      ∏ q ∈ k.primeFactors \ c.natAbs.primeFactors, (q : ℚ) * (q - 2) / (q ^ 2 - q - 1)
  else
    ∏ q ∈ k.primeFactors, (q : ℚ) * (q - 2) / (q ^ 2 - q - 1)

/-- The number of primes `p ≤ N` such that the integer `n` is a primitive root modulo `p`. -/
noncomputable def primRootCount (n : ℤ) (N : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter fun p => p.Prime ∧ orderOf (n : ZMod p) = p - 1).card

theorem main :
    ∀ (n : ℤ) (b : ℕ) (c : ℤ) (k : ℕ), 1 < n.natAbs → 0 < k → Squarefree c → (0 < n → 0 < c) →
      (∀ (u : ℤ) (v : ℕ), 2 ≤ v → (b : ℤ) ^ 2 * c ≠ u ^ v) →
      n = ((b : ℤ) ^ 2 * c) ^ k →
        Filter.Tendsto (fun N : ℕ => (primRootCount n N : ℝ) / (Nat.primeCounting N : ℝ))
          Filter.atTop (nhds ((artinFactor c k : ℝ) * artinConstant)) := by
  sorry

end OMA.S_oeis_a399880
