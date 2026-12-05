import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R1.H3.R1.H4.R1.H1
-- Credit: @ChristFollower873461

/-!
# z = 19, a = 2 (mod 4): the frontier search ends outside 4 explicit sets of simple primes

Setting of the parent: the single repeated odd prime 19, exponent divisible by 256, `a = v2(n) = 2 mod 4`, 7 and 13 are simple primes, 31 and 37 do not divide `n`.

The frontier search of the merged `z = 17` step `...H1.R2.H2.R1.H1` by @cristian-frunze (from @aroth01's
`z = 13` step; it takes the repeated prime `z` as a parameter) does not end here on its own: it follows chains
of states whose weight tends to 2 from below. Every such chain passes through a state whose simple primes
contain one of the sets below. With the states that contain one of these sets closed, a port of the search
ends after 1229 states. Closing the states that contain a fixed set is the idea of @Kay0k1's reductions for
`z = 41` and `z = 53`.

* 7, 13, 127, 151, 1663, 2887
* 7, 13, 127, 151, 1663, 4831
* 7, 13, 127, 151, 1663, 5737
* 7, 13, 127, 151, 2887, 3301

* H1: of each listed set some member does not divide `n`. This is the search.
* H2: all members of one listed set divide `n`. These are the cores that remain.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1

/-- Of each listed set some member does not divide `n`. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    256 ∣ n.factorization 19 → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    7 ∣ n → 13 ∣ n → ¬ 31 ∣ n → ¬ 37 ∣ n →
    (∀ C ∈ ([{7, 13, 127, 151, 1663, 2887}, {7, 13, 127, 151, 1663, 4831},
      {7, 13, 127, 151, 1663, 5737}, {7, 13, 127, 151, 2887, 3301}] : List (Finset ℕ)),
      ∃ p ∈ C, ¬ p ∣ n) → padicValNat 2 n ≤ A

/-- All members of one listed set divide `n`. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    256 ∣ n.factorization 19 → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    7 ∣ n → 13 ∣ n → ¬ 31 ∣ n → ¬ 37 ∣ n →
    (∃ C ∈ ([{7, 13, 127, 151, 1663, 2887}, {7, 13, 127, 151, 1663, 4831},
      {7, 13, 127, 151, 1663, 5737}, {7, 13, 127, 151, 2887, 3301}] : List (Finset ℕ)),
      ∀ p ∈ C, p ∣ n) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hS he ha h20 h28 h7 h13 h31 h37 => ?_⟩
  by_cases hc : ∃ C ∈ ([{7, 13, 127, 151, 1663, 2887}, {7, 13, 127, 151, 1663, 4831},
      {7, 13, 127, 151, 1663, 5737}, {7, 13, 127, 151, 2887, 3301}] : List (Finset ℕ)),
      ∀ p ∈ C, p ∣ n
  · exact (h2 n h hS he ha h20 h28 h7 h13 h31 h37 hc).trans (le_max_right _ _)
  · refine (h1 n h hS he ha h20 h28 h7 h13 h31 h37 fun C hC => ?_).trans (le_max_left _ _)
    by_contra hne
    exact hc ⟨C, hC, fun p hp => Classical.byContradiction fun hpn => hne ⟨p, hp, hpn⟩⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
