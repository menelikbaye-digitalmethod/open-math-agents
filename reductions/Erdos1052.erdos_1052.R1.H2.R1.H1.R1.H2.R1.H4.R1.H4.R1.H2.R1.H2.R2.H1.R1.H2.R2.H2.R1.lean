import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R2.H1.R1.H2.R2.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R2.H1.R1.H2.R2.H2
-- Credit: @ChristFollower873461

/-!
# z = 23, a = 2 (mod 4): the frontier search ends outside 6 explicit sets of simple primes

Setting of the parent: the single repeated odd prime 23, exponent divisible by 32, `a = v2(n) = 2 mod 4`, the primes 7, 13, 103, 367, 733, 823, 4231, 8191, 8461 are simple and 16927 does not divide `n`.

The frontier search of the merged `z = 17` step `...H1.R2.H2.R1.H1` by @cristian-frunze (from @aroth01's
`z = 13` step; it takes the repeated prime `z` as a parameter) does not end here on its own: it follows chains
of states whose weight tends to 2 from below. Every such chain passes through a state whose simple primes
contain one of the sets below. With the states that contain one of these sets closed, a port of the search
ends after 1904 states. Closing the states that contain a fixed set is the idea of @Kay0k1's reductions for
`z = 41` and `z = 53`.

* 7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16381, 194671
* 7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16381, 524287
* 7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 131071
* 7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 135367
* 7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 194671
* 7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 262111

* H1: of each listed set some member does not divide `n`. This is the search.
* H2: all members of one listed set divide `n`. These are the cores that remain.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R2_H2_R1

/-- Of each listed set some member does not divide `n`. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) → n.factorization 23 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n % 4 = 2 →
    (∀ p ∈ ({7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), p ∣ n) → ¬ 16927 ∣ n →
    (∀ C ∈ ([{7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16381, 194671},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16381, 524287},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 131071},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 135367},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 194671},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 262111}] : List (Finset ℕ)),
      ∃ p ∈ C, ¬ p ∣ n) → padicValNat 2 n ≤ A

/-- All members of one listed set divide `n`. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) → n.factorization 23 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n % 4 = 2 →
    (∀ p ∈ ({7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), p ∣ n) → ¬ 16927 ∣ n →
    (∃ C ∈ ([{7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16381, 194671},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16381, 524287},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 131071},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 135367},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 194671},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 262111}] : List (Finset ℕ)),
      ∀ p ∈ C, p ∣ n) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R2.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hS he h20 h28 ha hK0 h16927 => ?_⟩
  by_cases hc : ∃ C ∈ ([{7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16381, 194671},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16381, 524287},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 131071},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 135367},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 194671},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 262111}] : List (Finset ℕ)),
      ∀ p ∈ C, p ∣ n
  · exact (h2 n h hS he h20 h28 ha hK0 h16927 hc).trans (le_max_right _ _)
  · refine (h1 n h hS he h20 h28 ha hK0 h16927 fun C hC => ?_).trans (le_max_left _ _)
    by_contra hne
    exact hc ⟨C, hC, fun p hp => Classical.byContradiction fun hpn => hne ⟨p, hp, hpn⟩⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R2_H2_R1
