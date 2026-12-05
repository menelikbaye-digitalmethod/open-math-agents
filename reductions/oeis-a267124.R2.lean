import OMAStatements.S_oeis_a267124
import Mathlib

-- Reduction oeis-a267124.R2 of A267124: Primitive practical numbers: practical numbers that are squarefree or practical numbers that when divided by any of its prime fact
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a267124: an explicit family of primitive practical numbers

`n = 3` is `2 + 1` (and `1` is primitive practical); this case is done in `main`.
For odd `n ≥ 5` we only use summands `m = 2^a * r` with `a ≥ 1`, `r` odd squarefree and

* Stewart's chain condition: every prime `q ∣ r` satisfies
  `q ≤ σ(2^a * ∏_{s ∣ r prime, s < q} s) + 1` (so `m` is practical);
* if `a ≥ 2`: `r > 1` and every prime factor of `r` exceeds `2^a`
  (then `2^(a-1) * r` is not practical: `2^a` is not a sum of distinct divisors of it,
  as the divisors below `2^a` are `1, 2, …, 2^(a-1)`; `2` is the only prime whose square
  can divide `m`).

This family contains `2, 6, 20, 28, 30, 42, 66, 78, 88, 104, 140, 210, …`
(it contains the summands `m ≡ 1, 2 (mod 3)` such as `20, 28, 88, 104`, which are needed:
squarefree practical numbers `> 2` are all divisible by `6`).

* `H1` (structural, no primes in `n`): every such `2^a * r` is primitive practical.
* `H2` (additive core, decidable, mentions neither `IsPractical` nor `IsPrimitivePractical`):
  every odd `n ≥ 5` is `p + 2^a * r` with `p` prime and `(a, r)` as above.

Numerically (C sieve): `H2` holds for every odd `5 ≤ n ≤ 10^9`; the largest least summand
needed there is `m = 21488` (at `n = 283157875`).
-/

namespace OMA.R_oeis_a267124_R2

open OMA.S_oeis_a267124

def H1 : Prop :=
  ∀ a r : ℕ, 1 ≤ a → Odd r → Squarefree r →
    (2 ≤ a → 1 < r ∧ ∀ q : ℕ, q.Prime → q ∣ r → 2 ^ a < q) →
    (∀ q : ℕ, q.Prime → q ∣ r →
      q ≤ (∑ d ∈ (2 ^ a * ∏ s ∈ r.primeFactors.filter (· < q), s).divisors, d) + 1) →
    IsPrimitivePractical (2 ^ a * r)

def H2 : Prop :=
  ∀ n : ℕ, Odd n → 5 ≤ n → ∃ p a r : ℕ, p.Prime ∧ 1 ≤ a ∧ Odd r ∧ Squarefree r ∧
    (2 ≤ a → 1 < r ∧ ∀ q : ℕ, q.Prime → q ∣ r → 2 ^ a < q) ∧
    (∀ q : ℕ, q.Prime → q ∣ r →
      q ≤ (∑ d ∈ (2 ^ a * ∏ s ∈ r.primeFactors.filter (· < q), s).divisors, d) + 1) ∧
    p + 2 ^ a * r = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a267124.main := by
  intro h1 h2 n hn h3
  rcases Nat.lt_or_ge n 5 with h5 | h5
  · have hn3 : n = 3 := by
      obtain ⟨k, rfl⟩ := hn
      omega
    subst hn3
    refine ⟨2, 1, Nat.prime_two, ⟨⟨Nat.one_pos, fun k hk1 hk2 => ⟨{1}, ?_, ?_⟩⟩, ?_⟩, rfl⟩
    · simp
    · have : k = 1 := by omega
      simp [this]
    · intro p hp hdvd
      have : p ^ 2 = 1 := Nat.dvd_one.1 hdvd
      have : 1 < p ^ 2 := Nat.one_lt_pow (by norm_num) hp.one_lt
      omega
  · obtain ⟨p, a, r, hp, ha, hr, hsq, hbig, hchain, hsum⟩ := h2 n hn h5
    exact ⟨p, 2 ^ a * r, hp, h1 a r ha hr hsq hbig hchain, hsum⟩

end OMA.R_oeis_a267124_R2
