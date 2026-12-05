import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2_H1_R1

/-!
# Reduction of step H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R2.H1.R1

The target is a uniform bound K on the number of ternary terminal primes
(simple odd primes dividing the ternary seed `1 + 3^e`, e = v_3(n)) of a
unitary perfect number with the repeated-prime and residue conditions.

H1 is the target with one substantive extra premise, `7 ≤ n.primeFactors.card`;
deleting that single premise recovers the target verbatim. H2 is the proved
complementary bridge: below support size 7 the counted set is a subset of
`n.primeFactors`, so its cardinal is at most the support size and the constant
7 bounds it uniformly. `main` splits on support size and combines the two
bounds pointwise by `max`.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R2.H1.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R2.H1.R1.H2
-- Credit: @PetrouilFan
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2
def H1 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    800 < n.factorization 3 →
    n.factorization 3 % 4 = 2 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({31, 40, 41, 43, 44, 47, 49, 53, 58, 61, 71, 73, 79, 88, 89, 92, 93, 101, 103, 104, 107, 109,
        113, 127, 128, 129, 136, 137, 139, 148, 151, 159, 161, 163, 164, 166, 167, 172, 173,
        174, 176, 178, 179, 181, 183, 184, 187, 188, 191, 193, 194, 197, 199, 200} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({2, 6, 9, 11, 13, 21, 23, 158, 169, 219, 272, 302, 332, 356, 373} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    7 ≤ n.primeFactors.card →
    let S := (n.primeFactors.erase 2).erase 3
    (S.filter fun l => (∀ q ∈ S, ¬ (q < l ∧ q ∣ l+1)) ∧ l ∣ 1 + 3 ^ n.factorization 3).card ≤ K

def H2 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    800 < n.factorization 3 →
    n.factorization 3 % 4 = 2 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({31, 40, 41, 43, 44, 47, 49, 53, 58, 61, 71, 73, 79, 88, 89, 92, 93, 101, 103, 104, 107, 109,
        113, 127, 128, 129, 136, 137, 139, 148, 151, 159, 161, 163, 164, 166, 167, 172, 173,
        174, 176, 178, 179, 181, 183, 184, 187, 188, 191, 193, 194, 197, 199, 200} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({2, 6, 9, 11, 13, 21, 23, 158, 169, 219, 272, 302, 332, 356, 373} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    ¬ 7 ≤ n.primeFactors.card →
    let S := (n.primeFactors.erase 2).erase 3
    (S.filter fun l => (∀ q ∈ S, ¬ (q < l ∧ q ∣ l+1)) ∧ l ∣ 1 + 3 ^ n.factorization 3).card ≤ K

set_option maxRecDepth 100000 in
lemma small_support_bound : H2 := by
  classical
  refine ⟨7, ?_⟩
  intro n hn hsq he1 he2 hd1 hd2 hd3 hd4 hsmall
  dsimp only
  let S : Finset ℕ := (n.primeFactors.erase 2).erase 3
  change (S.filter (fun l => (∀ q ∈ S, ¬ (q < l ∧ q ∣ l + 1)) ∧ l ∣ 1 + 3 ^ n.factorization 3)).card ≤ 7
  calc
    (S.filter (fun l => (∀ q ∈ S, ¬ (q < l ∧ q ∣ l + 1)) ∧ l ∣ 1 + 3 ^ n.factorization 3)).card
        ≤ S.card := Finset.card_filter_le _ _
    _ ≤ (n.primeFactors.erase 2).card := Finset.card_erase_le
    _ ≤ n.primeFactors.card := Finset.card_erase_le
    _ ≤ 7 := by omega

set_option maxRecDepth 100000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2_H1_R1.H2 := by
  intro h1 h2
  rcases h1 with ⟨K1, hf1⟩
  rcases h2 with ⟨K2, hf2⟩
  refine ⟨max K1 K2, ?_⟩
  intro n hn hsq he1 he2 hd1 hd2 hd3 hd4
  dsimp only
  by_cases hbig : 7 ≤ n.primeFactors.card
  · have a := hf1 n hn hsq he1 he2 hd1 hd2 hd3 hd4 hbig
    dsimp only at a
    exact a.trans (Nat.le_max_left K1 K2)
  · have a := hf2 n hn hsq he1 he2 hd1 hd2 hd3 hd4 hbig
    dsimp only at a
    exact a.trans (Nat.le_max_right K1 K2)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2
