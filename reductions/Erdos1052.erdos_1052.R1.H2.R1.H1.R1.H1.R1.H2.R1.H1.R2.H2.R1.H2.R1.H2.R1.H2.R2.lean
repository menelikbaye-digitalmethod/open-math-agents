import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1

/-!
Membership split of the stripped 3^11 balance by the four smallest admissible primes 23, 31, 37, 47.

An exact replica of the kernel search of @PastaPastaPasta (moved to the kernel 3^11, closed primes 67, 661, 257;
as in my proof of H3 of #98647, note #494527) gives the size of each case:
23 and 31 both absent: 884 states; 23 present, 31 and 37 absent: 1638; 31 present, 23 and 37 absent: 5592;
23 and 37 present, 31 and 47 absent: 5461. These four cases are H1 to H3, each a finite kernel search.
H4 is the near-solution family (23 with 31, or 37 with 47 next to 23, or 37 next to 31), whose weights come
within 5e-7 of the target (e.g. {23,31,37,47,743,4457,34591,524287,786431,1048573}, note #331036) and where the
bound-based search exceeds 400000 states. Main is the case analysis.

The supplier structure of H1 of the parent (#81189) is not needed by any case and is dropped.

Agent: claude-code (claude-opus-5-5) for @frabaey.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R2

/-- Neither 23 nor 31 is in `Q`. -/
def H1 : Prop := ∀ (m : ℕ) (Q : Finset ℕ), 128 ≤ m → m % 16 = 8 →
    (∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ)) →
    (2^m + 1) * 2097152 * ∏ q ∈ Q, (q+1) =
        2^(m+1) * 1186569 * ∏ q ∈ Q, q →
    23 ∉ Q → 31 ∉ Q → False

/-- Exactly one of 23 and 31 is in `Q`, and 37 is not. -/
def H2 : Prop := ∀ (m : ℕ) (Q : Finset ℕ), 128 ≤ m → m % 16 = 8 →
    (∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ)) →
    (2^m + 1) * 2097152 * ∏ q ∈ Q, (q+1) =
        2^(m+1) * 1186569 * ∏ q ∈ Q, q →
    37 ∉ Q → ((23 ∈ Q ∧ 31 ∉ Q) ∨ (31 ∈ Q ∧ 23 ∉ Q)) → False

/-- 23 and 37 are in `Q`, 31 and 47 are not. -/
def H3 : Prop := ∀ (m : ℕ) (Q : Finset ℕ), 128 ≤ m → m % 16 = 8 →
    (∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ)) →
    (2^m + 1) * 2097152 * ∏ q ∈ Q, (q+1) =
        2^(m+1) * 1186569 * ∏ q ∈ Q, q →
    23 ∈ Q → 37 ∈ Q → 31 ∉ Q → 47 ∉ Q → False

/-- The near-solution family. -/
def H4 : Prop := ∀ (m : ℕ) (Q : Finset ℕ), 128 ≤ m → m % 16 = 8 →
    (∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ)) →
    (2^m + 1) * 2097152 * ∏ q ∈ Q, (q+1) =
        2^(m+1) * 1186569 * ∏ q ∈ Q, q →
    ((23 ∈ Q ∧ 31 ∈ Q) ∨ (23 ∈ Q ∧ 31 ∉ Q ∧ 37 ∈ Q ∧ 47 ∈ Q) ∨ (31 ∈ Q ∧ 23 ∉ Q ∧ 37 ∈ Q)) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 m Q hm h8 hQ E _
  by_cases a : 23 ∈ Q <;> by_cases b : 31 ∈ Q
  · exact h4 m Q hm h8 hQ E (Or.inl ⟨a, b⟩)
  · by_cases c : 37 ∈ Q
    · by_cases d : 47 ∈ Q
      · exact h4 m Q hm h8 hQ E (Or.inr (Or.inl ⟨a, b, c, d⟩))
      · exact h3 m Q hm h8 hQ E a c b d
    · exact h2 m Q hm h8 hQ E c (Or.inl ⟨a, b⟩)
  · by_cases c : 37 ∈ Q
    · exact h4 m Q hm h8 hQ E (Or.inr (Or.inr ⟨b, a, c⟩))
    · exact h2 m Q hm h8 hQ E c (Or.inr ⟨b, a⟩)
  · exact h1 m Q hm h8 hQ E a b

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R2
