import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3

/-!
The unitary divisor identity reduces the case to a finite set of simple odd primes
with six forced members. Two of them already get their only occurrence from
source factors, so they cannot divide any simple prime successor. The proof
also excludes two entire residue classes by square and duplicate-source
obstructions. Including 5 uses one of the seven available factors of 3, and
including 7 introduces a new possible odd divisor of an unknown successor.
The last two cases split according to whether 13 already supplies that 7.

Credit: CelestiaDominance. The mod 48 obstruction also appears in the work
of AllInStride. The forced prime 257 and its chain come from the parent reduction.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one one_add_pow_dvd_of_odd_mul prime_dvd_prime_pow)

def H1 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ),
    64 ≤ a → a % 16 = 8 → a % 48 ≠ 24 → a % 112 ≠ 56 →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
    ({11, 23, 43, 137, 257, 547} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, ¬ 257 ∣ p + 1 ∧ ¬ 547 ∣ p + 1) →
    (2 ^ a + 1) * 2188 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 2187 * (∏ p ∈ P, p) →
    5 ∉ P → False

def H2 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ),
    64 ≤ a → a % 16 = 8 → a % 48 ≠ 24 → a % 112 ≠ 56 →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
    ({11, 23, 43, 137, 257, 547} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, ¬ 257 ∣ p + 1 ∧ ¬ 547 ∣ p + 1) →
    (2 ^ a + 1) * 2188 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 2187 * (∏ p ∈ P, p) →
    5 ∈ P → 7 ∉ P → False

def H3 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ),
    64 ≤ a → a % 16 = 8 → a % 48 ≠ 24 → a % 112 ≠ 56 →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
    ({11, 23, 43, 137, 257, 547} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, ¬ 257 ∣ p + 1 ∧ ¬ 547 ∣ p + 1) →
    (2 ^ a + 1) * 2188 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 2187 * (∏ p ∈ P, p) →
    5 ∈ P → 7 ∈ P → 13 ∉ P → False

def H4 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ),
    64 ≤ a → a % 16 = 8 → a % 48 ≠ 24 → a % 112 ≠ 56 →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
    ({11, 23, 43, 137, 257, 547} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, ¬ 257 ∣ p + 1 ∧ ¬ 547 ∣ p + 1) →
    (2 ^ a + 1) * 2188 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 2187 * (∏ p ∈ P, p) →
    5 ∈ P → 7 ∈ P → 13 ∈ P →
    (∀ q ∈ P, q ≠ 13 → ¬ 7 ∣ q + 1) → False

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3.H3 := by
  intro noFive fiveNoSeven fiveSevenNoThirteen fiveSevenThirteen
  refine ⟨63, ?_⟩
  intro n perfect onlyThree exponentThree residue
  by_contra hlt
  let a := padicValNat 2 n
  have large : 64 ≤ a := by dsimp [a]; omega
  have nonzero : n ≠ 0 := perfect.2.ne'
  have threeDvd : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have threeMem : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, threeDvd, nonzero⟩
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have prime := Nat.prime_of_mem_primeFactors hr
    have positive := prime.factorization_pos_of_dvd nonzero (Nat.dvd_of_mem_primeFactors hr)
    have notRepeated : ¬ 2 ≤ n.factorization r := fun h =>
      hr3 ((onlyThree r).mp ⟨prime, hr2, (prime.pow_dvd_iff_le_factorization nonzero).mpr h⟩)
    omega
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  obtain ⟨primeOdd, balance⟩ := kernel_balance_one perfect threeMem (by decide) simple
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at primeOdd
  have eqn : (2 ^ a + 1) * (1 + 3 ^ 7) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 3 ^ 7 * (∏ p ∈ P, p) := by
    rw [exponentThree, Nat.factorization_def n Nat.prime_two] at balance
    exact balance
  obtain ⟨next, seed, uniqueSource, consumedSeed, _, squarefreeNext, fixedSeed, consumedFixed⟩ :=
    facts primeOdd (prime_dvd_prime_pow (z := 3) (e := 7) Nat.prime_three) eqn
  have lift257 : 257 ∣ 2 ^ a + 1 := by
    have lift := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8) (e := a) residue
    have divisor : 257 ∣ 1 + 2 ^ 8 := by decide
    simpa only [Nat.add_comm 1] using divisor.trans lift
  have p257 := seed 257 (by norm_num) (by decide) (by decide) lift257
  have p43 := next 43 (by decide) (by decide) (by decide) 257 p257 (by decide)
  have p11 := next 11 (by decide) (by decide) (by decide) 43 p43 (by decide)
  have d547 : 547 ∣ 1 + 3 ^ 7 := by decide
  have p547 := fixedSeed 547 (by norm_num) (by decide) (by decide) d547
  have p137 := next 137 (by norm_num) (by decide) (by decide) 547 p547 (by decide)
  have p23 := next 23 (by decide) (by decide) (by decide) 137 p137 (by decide)
  have forced : ({11, 23, 43, 137, 257, 547} : Finset ℕ) ⊆ P := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have consumed : ∀ p ∈ P, ¬ 257 ∣ p + 1 ∧ ¬ 547 ∣ p + 1 :=
    fun p hp => ⟨consumedSeed 257 (by norm_num) (by decide) (by decide) lift257 p hp,
      consumedFixed 547 (by norm_num) (by decide) (by decide) d547 p hp⟩
  have mod48 : a % 48 ≠ 24 := by
    intro r
    have lift := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 24) (e := a) r
    have p97 := seed 97 (by decide) (by decide) (by decide)
      (by simpa only [Nat.add_comm 1] using (show 97 ∣ 1 + 2 ^ 24 from by decide).trans lift)
    exact squarefreeNext 7 (by decide) (by decide) (by decide) 97 p97 (by decide)
  have mod112 : a % 112 ≠ 56 := by
    intro r
    have lift := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 56) (e := a) r
    have p5153 := seed 5153 (by norm_num) (by decide) (by decide)
      (by simpa only [Nat.add_comm 1] using (show 5153 ∣ 1 + 2 ^ 56 from by decide).trans lift)
    have p859 := next 859 (by norm_num) (by decide) (by decide) 5153 p5153 (by decide)
    exact (by decide : (257 : ℕ) ≠ 859)
      (uniqueSource 43 (by decide) (by decide) (by decide) 257 p257 859 p859 (by decide) (by decide))
  have primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := by
    intro p hp
    exact ⟨(primeOdd p hp).1, (primeOdd p hp).2,
      fun h => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton.mpr h)⟩
  have normalized : (2 ^ a + 1) * 2188 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 2187 * (∏ p ∈ P, p) := eqn
  by_cases hf : 5 ∈ P
  · by_cases hs : 7 ∈ P
    · by_cases ht : 13 ∈ P
      · apply fiveSevenThirteen a P large residue mod48 mod112 primes forced consumed normalized hf hs ht
        intro q hq hne hd
        exact hne
          (uniqueSource 7 (by decide) (by decide) (by decide) q hq 13 ht hd (by decide))
      · exact fiveSevenNoThirteen a P large residue mod48 mod112 primes forced consumed normalized hf hs ht
    · exact fiveNoSeven a P large residue mod48 mod112 primes forced consumed normalized hf hs
  · exact noFive a P large residue mod48 mod112 primes forced consumed normalized hf

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1

