import OMAReductions.R_Erdos1052_erdos_1052_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R5 of step Erdos1052.erdos_1052.R1.H2
-- Credit: @Hankyone

/-!
# Erdős 1052, non-squarefree odd part: the smallest odd prime is a Mersenne prime or is repeated

The step asks for a bound on the exponent `a` of `2` over the unitary perfect numbers `n` whose
odd part is not squarefree. Recall `∏ (1 + q) = 2 n` over the prime powers `q` exactly dividing
`n`, so every odd prime dividing some `1 + q` divides `n`.

* `H1` (a lemma, the terminal primes of Graham's 1989 analysis): let `p` be the smallest odd
  prime factor of `n`. If `p` divides `n` exactly once, then `p + 1` is a power of `2`, that is
  `p` is a Mersenne prime. Indeed `p + 1` divides `2 n`, and an odd prime `r` dividing `p + 1`
  would be a prime factor of `n` with `r ≤ (p + 1) / 2 < p`.
* `H2` (core, Mersenne bottom): `a` is bounded when the smallest odd prime factor is a Mersenne
  prime dividing `n` exactly once (and some larger prime is repeated). Wall's number
  `2 ^ 18 * 3 * 5 ^ 4 * 7 * ...` is of this kind, with bottom prime `3`.
* `H3` (core, repeated bottom): `a` is bounded when the smallest odd prime factor itself is
  repeated. The number `90 = 2 * 3 ^ 2 * 5` is of this kind.

The gain: in `H2` the bottom of `n` is as in Graham's squarefree case, a Mersenne prime
`2 ^ c - 1` that uses `c` of the `a + 1` available factors `2`, and every repeated prime is
larger. In `H3` the repeated prime is located: it is the smallest odd prime, so all its
suppliers are larger. Both cores follow from the step itself.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5

/-- The smallest odd prime factor of a unitary perfect number, when it divides it exactly once,
is a Mersenne prime. -/
def H1 : Prop :=
  ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors → p ≠ 2 →
    (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) → n.factorization p = 1 → ∃ c : ℕ, p + 1 = 2 ^ c

/-- Core, Mersenne bottom: the smallest odd prime factor is `2 ^ c - 1` and divides `n` once. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n p c : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → p ∈ n.primeFactors → p ≠ 2 →
    (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) → n.factorization p = 1 → p + 1 = 2 ^ c →
    padicValNat 2 n ≤ A

/-- Core, repeated bottom: the smallest odd prime factor divides `n` at least twice. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors → p ≠ 2 →
    (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) → 2 ≤ n.factorization p → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1.H2 := by
  intro h1 h2 h3
  obtain ⟨A₂, hA₂⟩ := h2
  obtain ⟨A₃, hA₃⟩ := h3
  refine ⟨max A₂ A₃, fun n hn hsq => ?_⟩
  by_cases hne : (n.primeFactors.filter (fun q => q ≠ 2)).Nonempty
  · have hmem := Finset.min'_mem _ hne
    obtain ⟨hp, hp2⟩ := Finset.mem_filter.mp hmem
    have hmin : ∀ q ∈ n.primeFactors, q ≠ 2 →
        (n.primeFactors.filter (fun q => q ≠ 2)).min' hne ≤ q :=
      fun q hq hq2 => Finset.min'_le _ q (Finset.mem_filter.mpr ⟨hq, hq2⟩)
    have hpos : 0 < n.factorization ((n.primeFactors.filter (fun q => q ≠ 2)).min' hne) :=
      (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.2.ne'
        (Nat.dvd_of_mem_primeFactors hp)
    by_cases he : n.factorization ((n.primeFactors.filter (fun q => q ≠ 2)).min' hne) = 1
    · obtain ⟨c, hc⟩ := h1 n _ hn hp hp2 hmin he
      exact (hA₂ n _ c hn hsq hp hp2 hmin he hc).trans (le_max_left _ _)
    · exact (hA₃ n _ hn hp hp2 hmin (by omega)).trans (le_max_right _ _)
  · exfalso
    apply hsq
    have hall : ∀ q ∈ n.primeFactors, q = 2 := by
      intro q hq
      by_contra hq2
      exact hne ⟨q, Finset.mem_filter.mpr ⟨hq, hq2⟩⟩
    have hn0 : n ≠ 0 := hn.2.ne'
    have hodd1 : n / 2 ^ padicValNat 2 n = 1 := by
      by_contra hne1
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne1
      have hqn : q ∣ n := hqd.trans (Nat.div_dvd_of_dvd pow_padicValNat_dvd)
      have hq2 : q = 2 := hall q (Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩)
      subst hq2
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hdiv : 2 ^ (padicValNat 2 n + 1) ∣ n := by
        obtain ⟨k, hk⟩ := hqd
        refine ⟨k, ?_⟩
        have hmul : n = 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) :=
          (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
        rw [hk] at hmul
        rw [pow_succ, mul_assoc]
        exact hmul
      have := (padicValNat_dvd_iff_le hn0).mp hdiv
      omega
    rw [hodd1]
    exact squarefree_one

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5

