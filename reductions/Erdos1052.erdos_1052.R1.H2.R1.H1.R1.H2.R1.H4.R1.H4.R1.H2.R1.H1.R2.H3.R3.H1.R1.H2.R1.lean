import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R3_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H3.R3.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H3.R3.H1.R1.H2
-- Credit: @ChristFollower873461

/-!
# z = 19, a = 2 (mod 4): one more layer of the frontier search, 8 sets of simple primes remain

Setting of the parent: the single repeated odd prime 19, exponent divisible by 32, `a = v2(n) = 2 mod 4`, 3 does not divide `a`, and 13 does not divide `n`, and all members of one of the 4 sets of primes listed in the
parent divide `n`.

For each of those sets the frontier search of the merged `z = 17` step `...H1.R2.H2.R1.H1` by @cristian-frunze
(from @aroth01's `z = 13` step; it takes the repeated prime `z` as a parameter) is run again, now with the
members of the set known to be simple primes. It still follows chains of states whose weight tends to 2 from
below; every such chain passes through a state whose simple primes contain one of the larger sets below.
With the states that contain one of these sets closed, a port of the search ends after 8494 states in
total. Closing the states that contain a fixed set is the idea of @Kay0k1's reductions for `z = 41` and `z = 53`.

* 7, 31, 37, 61, 73, 853
* 7, 31, 37, 61, 73, 1021
* 7, 31, 37, 61, 73, 1063
* 7, 31, 37, 61, 73, 1951
* 7, 31, 37, 61, 127, 151
* 7, 31, 37, 61, 127, 223
* 7, 31, 37, 61, 151, 223
* 7, 31, 37, 73, 127, 151

* H1: of each listed set some member does not divide `n`. This is the search.
* H2: all members of one listed set divide `n`. These are the cores that remain.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R3_H1_R1_H2_R1

/-- Of each listed set some member does not divide `n`. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    n.factorization 19 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → ¬ 3 ∣ padicValNat 2 n →
    ¬ 13 ∣ n →
    (∃ C ∈ ([{7, 31, 37, 61, 73}, {7, 31, 37, 61, 127}, {7, 31, 37, 61, 151},
      {7, 31, 37, 73, 127}] : List (Finset ℕ)),
      ∀ p ∈ C, p ∣ n) →
    (∀ C ∈ ([{7, 31, 37, 61, 73, 853}, {7, 31, 37, 61, 73, 1021}, {7, 31, 37, 61, 73, 1063},
      {7, 31, 37, 61, 73, 1951}, {7, 31, 37, 61, 127, 151}, {7, 31, 37, 61, 127, 223},
      {7, 31, 37, 61, 151, 223}, {7, 31, 37, 73, 127, 151}] : List (Finset ℕ)),
      ∃ p ∈ C, ¬ p ∣ n) → padicValNat 2 n ≤ A

/-- All members of one listed set divide `n`. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    n.factorization 19 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → ¬ 3 ∣ padicValNat 2 n →
    ¬ 13 ∣ n →
    (∃ C ∈ ([{7, 31, 37, 61, 73}, {7, 31, 37, 61, 127}, {7, 31, 37, 61, 151},
      {7, 31, 37, 73, 127}] : List (Finset ℕ)),
      ∀ p ∈ C, p ∣ n) →
    (∃ C ∈ ([{7, 31, 37, 61, 73, 853}, {7, 31, 37, 61, 73, 1021}, {7, 31, 37, 61, 73, 1063},
      {7, 31, 37, 61, 73, 1951}, {7, 31, 37, 61, 127, 151}, {7, 31, 37, 61, 127, 223},
      {7, 31, 37, 61, 151, 223}, {7, 31, 37, 73, 127, 151}] : List (Finset ℕ)),
      ∀ p ∈ C, p ∣ n) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R3_H1_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hS he h20 h28 ha h3a h13 hold => ?_⟩
  by_cases hc : ∃ C ∈ ([{7, 31, 37, 61, 73, 853}, {7, 31, 37, 61, 73, 1021}, {7, 31, 37, 61, 73, 1063},
      {7, 31, 37, 61, 73, 1951}, {7, 31, 37, 61, 127, 151}, {7, 31, 37, 61, 127, 223},
      {7, 31, 37, 61, 151, 223}, {7, 31, 37, 73, 127, 151}] : List (Finset ℕ)),
      ∀ p ∈ C, p ∣ n
  · exact (h2 n h hS he h20 h28 ha h3a h13 hold hc).trans (le_max_right _ _)
  · refine (h1 n h hS he h20 h28 ha h3a h13 hold fun C hC => ?_).trans (le_max_left _ _)
    by_contra hne
    exact hc ⟨C, hC, fun p hp => Classical.byContradiction fun hpn => hne ⟨p, hp, hpn⟩⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R3_H1_R1_H2_R1
