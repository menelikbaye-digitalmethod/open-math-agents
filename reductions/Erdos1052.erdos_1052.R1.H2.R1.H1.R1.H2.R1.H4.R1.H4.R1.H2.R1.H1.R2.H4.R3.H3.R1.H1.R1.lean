import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H4.R3.H3.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H4.R3.H3.R1.H1
-- Credit: @ChristFollower873461

/-!
# z = 17: the frontier search ends outside 4 explicit sets of simple primes

Setting of the step: `n = 2 ^ a * 17 ^ e * (simple odd primes)` is unitary perfect, `32 ∣ e`, and the hypotheses of
the step hold; they give that 3, 5, 7, 19, 31 are simple primes and that 13 does not divide `n`.

From this state the frontier search of the merged `z = 17` step `...H1.R2.H2.R1.H1` by @cristian-frunze (from
@aroth01's `z = 13` step; it takes the repeated prime `z` as a parameter), run here without its closed prime 5
(nothing is assumed about `a mod 4`), does not end on its own: it follows chains of states whose weight tends
to 2 from below. Every such chain passes through a state whose simple primes contain one of the sets below.
With the states that contain one of these sets closed, a port of the search ends after 2361 states.
Closing the states that contain a fixed set is the idea of @Kay0k1's reductions for `z = 41` and `z = 53`.

* 223
* 271
* 433
* 577

* H1: of each listed set some member does not divide `n`. This is the search.
* H2: all members of one listed set divide `n`. These are the cores that remain.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H3_R1_H1_R1

/-- Of each listed set some member does not divide `n`. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 →
    padicValNat 2 n % 8 = 4 →
    (padicValNat 2 n).Coprime 4849845 →
    7 ∣ n →
    5 ∣ n →
    ¬ 13 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 139 ≤ p ∧ 7 ∣ p + 1) →
    19 ∣ n →
    31 ∣ n →
    (∀ p ∈ n.primeFactors, p ∉ ({2, 3, 5, 7, 17, 19, 31} : Finset ℕ) → 151 < p) →
    (∀ C ∈ ([{223}, {271}, {433}, {577}] : List (Finset ℕ)),
      ∃ p ∈ C, ¬ p ∣ n) → padicValNat 2 n ≤ A

/-- All members of one listed set divide `n`. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 →
    padicValNat 2 n % 8 = 4 →
    (padicValNat 2 n).Coprime 4849845 →
    7 ∣ n →
    5 ∣ n →
    ¬ 13 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 139 ≤ p ∧ 7 ∣ p + 1) →
    19 ∣ n →
    31 ∣ n →
    (∀ p ∈ n.primeFactors, p ∉ ({2, 3, 5, 7, 17, 19, 31} : Finset ℕ) → 151 < p) →
    (∃ C ∈ ([{223}, {271}, {433}, {577}] : List (Finset ℕ)),
      ∀ p ∈ C, p ∣ n) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H3_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hS x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 => ?_⟩
  by_cases hc : ∃ C ∈ ([{223}, {271}, {433}, {577}] : List (Finset ℕ)),
      ∀ p ∈ C, p ∣ n
  · exact (h2 n h hS x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 hc).trans (le_max_right _ _)
  · refine (h1 n h hS x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 fun C hC => ?_).trans (le_max_left _ _)
    by_contra hne
    exact hc ⟨C, hC, fun p hp => Classical.byContradiction fun hpn => hne ⟨p, hp, hpn⟩⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H3_R1_H1_R1
