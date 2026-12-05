import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1

-- Credit: @jonathanbertholet

/-!
Split the exponent-seven balance with 13 present after accounting for the
nine specified primes. Its remaining ternary valuation budget is two.
The numerical replays with equal positive valuations identify 19 and 31
as the important prefix. The two harder branches separate out 37.

The parent normalization is from PR #50969. This split is based on the
finite-horizon approach of kaleidoKurt and the earlier window replay in
parent desk note #264539 by 7fff-zip.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1_H4_R1

open Finset

/-- A remaining successor supplies both factors of three. -/
def H1 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ),
    64 ≤ a → a % 16 = 8 → a % 48 ≠ 24 → a % 112 ≠ 56 →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
    ({11, 23, 43, 137, 257, 547} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, ¬ 257 ∣ p + 1 ∧ ¬ 547 ∣ p + 1) →
    (2 ^ a + 1) * 2188 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 2187 * (∏ p ∈ P, p) →
    5 ∈ P → 7 ∈ P → 13 ∈ P →
    (∀ q ∈ P, q ≠ 13 → ¬ 7 ∣ q + 1) →
    (∃ q ∈ P, q ∉ ({5,7,11,13,23,43,137,257,547} : Finset ℕ) ∧ 9 ∣ q + 1) → False

/-- The two factors of three come from separate successors and one of 19 and 31 is absent. -/
def H2 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ),
    64 ≤ a → a % 16 = 8 → a % 48 ≠ 24 → a % 112 ≠ 56 →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
    ({11, 23, 43, 137, 257, 547} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, ¬ 257 ∣ p + 1 ∧ ¬ 547 ∣ p + 1) →
    (2 ^ a + 1) * 2188 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 2187 * (∏ p ∈ P, p) →
    5 ∈ P → 7 ∈ P → 13 ∈ P →
    (∀ q ∈ P, q ≠ 13 → ¬ 7 ∣ q + 1) →
    (∀ q ∈ P, q ∉ ({5,7,11,13,23,43,137,257,547} : Finset ℕ) → ¬ 9 ∣ q + 1) →
    (19 ∉ P ∨ 31 ∉ P) → False

/-- Both 19 and 31 are present, and 37 is present. -/
def H3 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ),
    64 ≤ a → a % 16 = 8 → a % 48 ≠ 24 → a % 112 ≠ 56 →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
    ({11, 23, 43, 137, 257, 547} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, ¬ 257 ∣ p + 1 ∧ ¬ 547 ∣ p + 1) →
    (2 ^ a + 1) * 2188 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 2187 * (∏ p ∈ P, p) →
    5 ∈ P → 7 ∈ P → 13 ∈ P →
    (∀ q ∈ P, q ≠ 13 → ¬ 7 ∣ q + 1) →
    (∀ q ∈ P, q ∉ ({5,7,11,13,23,43,137,257,547} : Finset ℕ) → ¬ 9 ∣ q + 1) →
    19 ∈ P → 31 ∈ P → 37 ∈ P → False

/-- Both 19 and 31 are present, and 37 is absent. -/
def H4 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ),
    64 ≤ a → a % 16 = 8 → a % 48 ≠ 24 → a % 112 ≠ 56 →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
    ({11, 23, 43, 137, 257, 547} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, ¬ 257 ∣ p + 1 ∧ ¬ 547 ∣ p + 1) →
    (2 ^ a + 1) * 2188 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 2187 * (∏ p ∈ P, p) →
    5 ∈ P → 7 ∈ P → 13 ∈ P →
    (∀ q ∈ P, q ≠ 13 → ¬ 7 ∣ q + 1) →
    (∀ q ∈ P, q ∉ ({5,7,11,13,23,43,137,257,547} : Finset ℕ) → ¬ 9 ∣ q + 1) →
    19 ∈ P → 31 ∈ P → 37 ∉ P → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1.H4 := by
  intro h1 h2 h3 h4 a P ha ha16 ha48 ha112 hP hsub havoids hbal h5 h7 h13 hone7
  classical
  by_cases has : ∃ q ∈ P, q ∉ ({5,7,11,13,23,43,137,257,547} : Finset ℕ) ∧ 9 ∣ q + 1
  · exact h1 a P ha ha16 ha48 ha112 hP hsub havoids hbal h5 h7 h13 hone7 has
  · have no9 (q : ℕ) (hq : q ∈ P)
        (fresh : q ∉ ({5,7,11,13,23,43,137,257,547} : Finset ℕ)) : ¬ 9 ∣ q + 1 :=
      fun hd => has ⟨q,hq,fresh,hd⟩
    by_cases h19 : 19 ∈ P
    · by_cases h31 : 31 ∈ P
      · by_cases h37 : 37 ∈ P
        · exact h3 a P ha ha16 ha48 ha112 hP hsub havoids hbal h5 h7 h13 hone7 no9 h19 h31 h37
        · exact h4 a P ha ha16 ha48 ha112 hP hsub havoids hbal h5 h7 h13 hone7 no9 h19 h31 h37
      · exact h2 a P ha ha16 ha48 ha112 hP hsub havoids hbal h5 h7 h13 hone7 no9 (Or.inr h31)
    · exact h2 a P ha ha16 ha48 ha112 hP hsub havoids hbal h5 h7 h13 hone7 no9 (Or.inl h19)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1_H4_R1
