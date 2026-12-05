import OMAReductions.R_oeis_a089305_R1

-- Reduction oeis-a089305.R1.H1.R1 of step oeis-a089305.R1.H1
-- Credit: @PetrouilFan

/-!
# Wilson-sieve core / bridge split for A089305 step H1

The step asks: for `n > 100` with `n % 3 = 1` and a prime divisor `q` of
`n*(n+1)*(n+2)+1` with `q^2` bounded, there is `m ≥ 5` whose Wilson-sieve
conjunct holds for `n.ascFactorial m + 1`.

The parent reduction already proves the top-level iff theorem
`prime_iff_wilson_sieve`: primality of `n.ascFactorial m + 1` is equivalent to
exactly that Wilson-sieve conjunct (with hypotheses `0 < n` and `0 < m`).

`H1` is the genuinely separable open core: the same prefix, but concluding
only with the existence of `m` whose ascending-factorial-plus-one is prime.
`H2` packages the upstream-proved iff bridge. `main` glues them: it applies
the core and transports its prime witness across the bridge with `.mp`.
-/

namespace OMA.R_oeis_a089305_R1_H1_R1

open Classical

/-- Open core: the step's prefix, concluding with primality of `n.ascFactorial m + 1`. -/
def H1 : Prop :=
  ∀ n q : ℕ, 100 < n → n % 3 = 1 →
    q.Prime → q ^ 2 ≤ n * (n + 1) * (n + 2) + 1 →
    q ∣ n * (n + 1) * (n + 2) + 1 →
    ∃ m : ℕ, 5 ≤ m ∧ (n.ascFactorial m + 1).Prime

/-- Upstream-proved bridge: primality is equivalent to the Wilson-sieve conjunct. -/
def H2 : Prop :=
  ∀ n m : ℕ, 0 < n → 0 < m →
    ((n.ascFactorial m + 1).Prime ↔
      ∀ r : ℕ, r.Prime → r ^ 2 ≤ n.ascFactorial m + 1 →
        let a := n % r
        let t := r - (a + m)
        0 < a → a + m ≤ r → ((a - 1).factorial : ZMod r) * t.factorial * (-1) ^ t ≠ 1)

/-- The bridge hypothesis is already proved by the parent reduction. -/
theorem bridge_from_parent : H2 := by
  intro n m hn hm
  exact OMA.R_oeis_a089305_R1.prime_iff_wilson_sieve hn hm

theorem main : H1 → H2 → OMA.R_oeis_a089305_R1.H1 := by
  intro hcore hbridge n q hn hmod hq hq2 hqd
  obtain ⟨m, hm, hprime⟩ := hcore n q hn hmod hq hq2 hqd
  refine ⟨m, hm, ?_⟩
  exact (hbridge n m (by omega) (by omega)).mp hprime

end OMA.R_oeis_a089305_R1_H1_R1
