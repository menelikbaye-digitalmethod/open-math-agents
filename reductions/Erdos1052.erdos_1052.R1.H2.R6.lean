import OMAReductions.R_Erdos1052_erdos_1052_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R6 of step Erdos1052.erdos_1052.R1.H2
-- Credit: @Hankyone

/-!
# Erdős 1052, non-squarefree odd part: the repeated primes forced by the exponent of 2

The step asks for a bound on the exponent `a` of `2` over the unitary perfect numbers `n` whose
odd part is not squarefree. By Subbarao and Warren, `2 ^ a + 1` divides `n`, so every square
dividing `2 ^ a + 1` produces a repeated prime of `n` that is read off from `a` alone.

* `H1` (a lemma, lifting the exponent): if an odd prime `q` divides both `a` and `2 ^ a + 1`,
  then `q ^ 2` divides `2 ^ a + 1`. Indeed with `a = q b` one has `2 ^ a ≡ 2 ^ b (mod q)`, so
  `q ∣ 2 ^ b + 1`, and `(2 ^ b) ^ q + 1` gains one more factor `q`. Examples: `9 ∣ 2 ^ a + 1`
  for `a ≡ 3 (mod 6)`, `25 ∣ 2 ^ a + 1` for `a ≡ 10 (mod 20)`.
* `H2` (core, coprime case): `a` is bounded when `a` is prime to `2 ^ a + 1`. This removes whole
  residue classes of `a` (`3 mod 6`, `10 mod 20`, `55 mod 110`, ...), the same classes that the
  squarefree case of Graham excludes because there `2 ^ a + 1` must be squarefree.
* `H3` (core, forced case): `a` is bounded when some odd prime `q` divides `a` and `q ^ 2`
  divides `2 ^ a + 1`. Here `n` has a repeated prime known in advance, a prime factor of `a`
  itself, with at least two of its copies supplied by `2 ^ a + 1`.

The gain: the non-squarefree hypothesis, which says nothing about where the repeated prime is,
is replaced in `H3` by a located repeated prime tied to `a`, and in `H2` by an arithmetic
condition on `a` alone. Both cores follow from the step (in `H3` the odd part is not squarefree
because `q ^ 2 ∣ 2 ^ a + 1 ∣ n`; this is checked in `main`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6

/-- Lifting the exponent for `2 ^ a + 1`: an odd prime dividing `a` and `2 ^ a + 1` divides
`2 ^ a + 1` twice. -/
def H1 : Prop :=
  ∀ a q : ℕ, q.Prime → q ≠ 2 → q ∣ a → q ∣ 2 ^ a + 1 → q ^ 2 ∣ 2 ^ a + 1

/-- Core, coprime case: `a` is prime to `2 ^ a + 1`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Nat.Coprime (padicValNat 2 n) (2 ^ padicValNat 2 n + 1) → padicValNat 2 n ≤ A

/-- Core, forced case: an odd prime `q` divides `a` and `q ^ 2` divides `2 ^ a + 1`. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → q.Prime → q ≠ 2 →
    q ∣ padicValNat 2 n → q ^ 2 ∣ 2 ^ padicValNat 2 n + 1 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1.H2 := by
  intro h1 h2 h3
  obtain ⟨A₂, hA₂⟩ := h2
  obtain ⟨A₃, hA₃⟩ := h3
  refine ⟨max A₂ A₃, fun n hn hsq => ?_⟩
  by_cases ha0 : padicValNat 2 n = 0
  · rw [ha0]
    exact Nat.zero_le _
  by_cases hcop : Nat.Coprime (padicValNat 2 n) (2 ^ padicValNat 2 n + 1)
  · exact (hA₂ n hn hsq hcop).trans (le_max_left _ _)
  · obtain ⟨q, hq, hqa, hqs⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
    have hq2 : q ≠ 2 := by
      rintro rfl
      obtain ⟨k, hk⟩ := dvd_pow_self 2 ha0
      obtain ⟨j, hj⟩ := hqs
      omega
    exact (hA₃ n q hn hq hq2 hqa (h1 _ q hq hq2 hqa hqs)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6

