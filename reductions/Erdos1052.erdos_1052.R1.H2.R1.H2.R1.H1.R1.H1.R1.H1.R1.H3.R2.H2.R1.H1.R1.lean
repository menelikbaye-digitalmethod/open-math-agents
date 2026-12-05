import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H2_R1

/- The shell for the binary exponent forces both factors of the seventh
   Fermat number into the repeated-prime set. Their successors give two
   dyadic exponent restrictions and remove four further residue classes. -/

open scoped BigOperators

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ),
    let e := n.factorization 59649589127497217
    let f := n.factorization 5704689200685129054721
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p) →
    (∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - S.card))) ≤ 2101 / 2097 →
    5 ∣ n → 19 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    3 ≤ S.card → padicValNat 2 n % 256 = 128 →
    59649589127497217 ∈ S ∧ 5704689200685129054721 ∈ S ∧
      e % 16 = 0 ∧ f % 8 = 0 ∧
      e % 128 ≠ 64 ∧ e % 256 ≠ 128 ∧ f % 128 ≠ 64 ∧ f % 256 ≠ 128

def H2 : Prop :=
  ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    let a := padicValNat 2 n
    let e := n.factorization 59649589127497217
    let f := n.factorization 5704689200685129054721
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2^a) →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p) →
    (∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - S.card))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ N : Finset ℕ, S ⊆ N → (∀ p ∈ N, p.Prime ∧ 128 ≤ p ∧ N.card + 3 ≤ p) →
      (∏ p ∈ N, (((p : ℚ) + 1) / ((p : ℚ) - 2 - N.card))) ≤ 2101 / 2097 →
      (∃ p ∈ N, p ∣ 2^a + 1 ∧ p % 3 = 2) ∧ ∀ p ∈ N, p % 3 = 2 → Even (n.factorization p)) →
    48 ≤ a → 5001 / 5000 < ∏ p ∈ S, (1 + 5 / (p : ℚ)) →
    128 ∣ a → 3 ≤ S.card → (a % 4096 = 2048 → 4 ≤ S.card) → (a % 8192 = 4096 → 6 ≤ S.card) →
    a % 256 = 128 →
    (∀ t ∈ ({105,665,765,855,1035,1071,1197,1305,1449,1485,1665,1755,2793,2907,
          3135,3195,3375,3705,3735,4389,4845,4851,6435,6555,6705,6783,7125,7155,
          7965,8265,9009,9045,9177,9387,10545,12015,12375,12789,13635,14445,16317,16815,
          18765,20097,20235,20385,21195,23541,23655,23751,25365,25641,26019,26865,27675,28329,
          28485,28785,29205,30105,30915,31311,31455,33117,33165,33885,35505,35511,39249,39615,
          40299,40887,41445,42255,42465,44055,44541,44745,46431,47187} : Finset ℕ), a % (256*t) ≠ 128*t) →
    (∀ T : Finset ℕ, (∀ p∈T, p.Prime ∧ 607<p ∧ p<1100221 ∧ p∣2^a+1 ∧ ∃ q, q.Prime ∧ q≠2 ∧ q<2100 ∧ q≠31 ∧ q≠223 ∧ q≠607 ∧ q∣p+1) → (∏ p∈T, (((p:ℚ)+1)/((p:ℚ)-2-(T.card+2 : ℕ)))) ≤ 2101/2097) →
    (59649589127497217 ∈ S ∧ 5704689200685129054721 ∈ S ∧
      e % 16 = 0 ∧ f % 8 = 0 ∧
      e % 128 ≠ 64 ∧ e % 256 ≠ 128 ∧ f % 128 ≠ 64 ∧ f % 256 ≠ 128) → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H2_R1.H1 := by
  intro hFermat hBound
  obtain ⟨A, hA⟩ := hBound
  refine ⟨A, ?_⟩
  intro n S
  dsimp only
  intro hn hsquare hs hsize hweight h3 h5 h7 h19 h31 h223 h607 hsmall hN
    h48 hlower h128 hcard h4096 h8192 hphase hclasses hT
  exact hA n S hn hsquare hs hsize hweight h3 h5 h7 h19 h31 h223 h607 hsmall hN
    h48 hlower h128 hcard h4096 h8192 hphase hclasses hT
    (hFermat n S hn hs hsize hweight h5 h19 h223 h607
      hsmall hcard hphase)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H2_R1_H1_R1
