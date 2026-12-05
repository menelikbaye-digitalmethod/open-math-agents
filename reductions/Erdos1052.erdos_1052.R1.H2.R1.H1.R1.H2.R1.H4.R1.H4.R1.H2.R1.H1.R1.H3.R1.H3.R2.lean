import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R1.H3.R1.H3.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R1.H3.R1.H3
-- Credit: @ChristFollower873461

/-!
# z = 17, 256 ∣ e, a = 2 (mod 4): the frontier search ends outside 8 explicit sets of simple primes

Setting of the parent: the single repeated odd prime 17, exponent divisible by 256, `a = v2(n) = 2 mod 4`.

Without 13 the frontier search of the merged step `...H1.R2.H2.R1.H1` by @cristian-frunze (from @aroth01's
`z = 13` step) ends (7332 states; that step has the exponent condition `e % 32 = 0`, here it is `256 ∣ e`).
With 13 a simple prime the search does not end on its own: it follows chains of states whose weight tends
to 2 from below. Every such chain passes through a state whose simple primes contain one of the sets below.
With the states that contain one of these sets closed, a port of the search ends after 5929 states.
Closing the states that contain a fixed set is the idea of @Kay0k1's reductions for `z = 41` and `z = 53`.

* 7, 13, 67, 1663, 18223
* 7, 13, 67, 2143, 8191
* 7, 13, 67, 2311, 4621
* 7, 13, 67, 2311, 8191
* 7, 13, 103, 271, 541
* 7, 13, 103, 271, 823
* 7, 13, 127, 271, 541
* 7, 13, 127, 271, 577

* H1: 13 does not divide `n`. This is the search of the merged step.
* H2: 13 divides `n` and of each listed set some member does not divide `n`. This is the search with the
  listed sets closed.
* H3: 13 and all members of one listed set divide `n`. These are the cores that remain.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R2

/-- 13 does not divide `n`. -/
def H1 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    256 ∣ n.factorization 17 → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    ¬ 13 ∣ n → padicValNat 2 n ≤ B

/-- 13 divides `n`, and of each listed set some member does not divide `n`. -/
def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    256 ∣ n.factorization 17 → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    13 ∣ n → (∀ C ∈ ([{7, 13, 67, 1663, 18223}, {7, 13, 67, 2143, 8191}, {7, 13, 67, 2311, 4621},
      {7, 13, 67, 2311, 8191}, {7, 13, 103, 271, 541}, {7, 13, 103, 271, 823},
      {7, 13, 127, 271, 541}, {7, 13, 127, 271, 577}] : List (Finset ℕ)),
      ∃ p ∈ C, ¬ p ∣ n) → padicValNat 2 n ≤ B

/-- 13 divides `n`, and all members of one listed set divide `n`. -/
def H3 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    256 ∣ n.factorization 17 → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    13 ∣ n → (∃ C ∈ ([{7, 13, 67, 1663, 18223}, {7, 13, 67, 2143, 8191}, {7, 13, 67, 2311, 4621},
      {7, 13, 67, 2311, 8191}, {7, 13, 103, 271, 541}, {7, 13, 103, 271, 823},
      {7, 13, 127, 271, 541}, {7, 13, 127, 271, 577}] : List (Finset ℕ)),
      ∀ p ∈ C, p ∣ n) → padicValNat 2 n ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨max A1 (max A2 A3), fun n h hS he ha h20 h28 => ?_⟩
  by_cases h13 : 13 ∣ n
  swap
  · exact (h1 n h hS he ha h20 h28 h13).trans (le_max_left _ _)
  by_cases hc : ∃ C ∈ ([{7, 13, 67, 1663, 18223}, {7, 13, 67, 2143, 8191}, {7, 13, 67, 2311, 4621},
      {7, 13, 67, 2311, 8191}, {7, 13, 103, 271, 541}, {7, 13, 103, 271, 823},
      {7, 13, 127, 271, 541}, {7, 13, 127, 271, 577}] : List (Finset ℕ)),
      ∀ p ∈ C, p ∣ n
  · exact (h3 n h hS he ha h20 h28 h13 hc).trans ((le_max_right _ _).trans (le_max_right _ _))
  · refine (h2 n h hS he ha h20 h28 h13 fun C hC => ?_).trans ((le_max_left _ _).trans (le_max_right _ _))
    by_contra hne
    exact hc ⟨C, hC, fun p hp => Classical.byContradiction fun hpn => hne ⟨p, hp, hpn⟩⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R2
