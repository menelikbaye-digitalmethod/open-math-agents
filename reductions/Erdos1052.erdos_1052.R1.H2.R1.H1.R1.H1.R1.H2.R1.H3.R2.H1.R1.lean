import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R2.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R2.H1
-- Credit: @stoyanov-x

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R2_H1_R1

def H1 : Prop := ∀ a : ℕ, (∃ j : ℕ, j ≤ 2 ∧ a = 2 ^ j) → a ≤ 4

def H2 : Prop :=
  ∃ A : ℕ, ∀ a : ℕ, (∃ j : ℕ, 3 ≤ j ∧ a = 2 ^ j) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    (∀ d ∈ ({2, 8, 16} : Finset ℕ), a % (2 * d) ≠ d) →
    (∀ d ∈ ({5, 7, 9, 11, 13, 17, 19, 41, 44, 73, 89, 107, 113, 129, 137, 159, 173, 181, 193, 211,
        213, 227, 233, 236, 237, 239, 244, 251, 263, 268, 271, 283, 284, 293, 309, 311, 316, 327,
        331, 332, 337, 367, 373, 381, 397} : Finset ℕ),
      a % (2 * d) ≠ d) →
    let u := (2 ^ a + 1) * (1 + 3 ^ 19)
    let b := 2 ^ a * 3 ^ 19
    let seed := u.primeFactors.filter (fun p => ¬ p ∣ 2 * b)
    let next := fun T : Finset ℕ => T ∪ T.biUnion (fun q =>
      (1 + q).primeFactors.filter (fun p => ¬ p ∣ 2 * b ∧ p < q))
    let C := next^[Nat.log 2 u + 1] seed
    u * (∏ p ∈ C, (1 + p)) = (2 * b) * (∏ p ∈ C, p) → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R2.H1 := by
  rintro hsmall ⟨B, hB⟩
  refine ⟨max 4 B, fun a ha hd1 hd2 hd3 hb => ?_⟩
  obtain ⟨j, haj⟩ := ha
  by_cases hj : j ≤ 2
  · exact (hsmall a ⟨j, hj, haj⟩).trans (le_max_left 4 B)
  · exact (hB a ⟨j, by omega, haj⟩ hd1 hd2 hd3 hb).trans (le_max_right 4 B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R2_H1_R1
