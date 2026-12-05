import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R1

/-!
# Reduction R1 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R3.H1.R1.H1.R1.H3.R1.H1

Splits the open terminal gap by the least prime of the preceding set. An exact search outside Lean over the
successor forest closes all four values 71, 73, 103 and 127 together with fewer than a thousand nodes
(H1). The values 61, 47 and 43 need about one, two and eight million nodes, so each is a separate hypothesis.
The split was prompted by a partial answer from Gemini asking for a case split on this least prime.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R1_H1_R1

open Finset

/-- The least prime is 71, 73, 103 or 127. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (D : ℕ),
    (∀ p ∈ S, p.Prime ∧ 3 < p ∧ p ∉ ({5,7,11,13,19,23,31,37,137,547} : Finset ℕ) ∧ p ≠ 17) →
    (∃ p ∈ S, (∀ r ∈ S, p ≤ r) ∧ p ∈ ({71,73,103,127} : Finset ℕ)) →
    ordCompl[2] (∏ p ∈ S, (p+1)) * D = 1476189 * (∏ p ∈ S, p) →
    let B := 2 ^ (22 + (∏ p ∈ S, (p+1)).factorization 2)
    let d := 3*D - B
    let q := B/d + 1
    B < 2^256*d → 48838100 < q → q < 2^128 → (∀ r ∈ S, r < q) →
    q.Prime → ordCompl[2] (q+1) ∣ D →
    (3 ∣ D / ordCompl[2] (q+1) → 309066418 < q) →
    (9 ∣ D / ordCompl[2] (q+1) → 2147483647 < q) →
    B*(q+1) < 2^256*(d - B%d)

/-- The least prime is 61. -/
def H2 : Prop :=
  ∀ (S : Finset ℕ) (D : ℕ),
    (∀ p ∈ S, p.Prime ∧ 3 < p ∧ p ∉ ({5,7,11,13,19,23,31,37,137,547} : Finset ℕ) ∧ p ≠ 17) →
    (∃ p ∈ S, (∀ r ∈ S, p ≤ r) ∧ p ∈ ({61} : Finset ℕ)) →
    ordCompl[2] (∏ p ∈ S, (p+1)) * D = 1476189 * (∏ p ∈ S, p) →
    let B := 2 ^ (22 + (∏ p ∈ S, (p+1)).factorization 2)
    let d := 3*D - B
    let q := B/d + 1
    B < 2^256*d → 48838100 < q → q < 2^128 → (∀ r ∈ S, r < q) →
    q.Prime → ordCompl[2] (q+1) ∣ D →
    (3 ∣ D / ordCompl[2] (q+1) → 309066418 < q) →
    (9 ∣ D / ordCompl[2] (q+1) → 2147483647 < q) →
    B*(q+1) < 2^256*(d - B%d)

/-- The least prime is 47. -/
def H3 : Prop :=
  ∀ (S : Finset ℕ) (D : ℕ),
    (∀ p ∈ S, p.Prime ∧ 3 < p ∧ p ∉ ({5,7,11,13,19,23,31,37,137,547} : Finset ℕ) ∧ p ≠ 17) →
    (∃ p ∈ S, (∀ r ∈ S, p ≤ r) ∧ p ∈ ({47} : Finset ℕ)) →
    ordCompl[2] (∏ p ∈ S, (p+1)) * D = 1476189 * (∏ p ∈ S, p) →
    let B := 2 ^ (22 + (∏ p ∈ S, (p+1)).factorization 2)
    let d := 3*D - B
    let q := B/d + 1
    B < 2^256*d → 48838100 < q → q < 2^128 → (∀ r ∈ S, r < q) →
    q.Prime → ordCompl[2] (q+1) ∣ D →
    (3 ∣ D / ordCompl[2] (q+1) → 309066418 < q) →
    (9 ∣ D / ordCompl[2] (q+1) → 2147483647 < q) →
    B*(q+1) < 2^256*(d - B%d)

/-- The least prime is 43. -/
def H4 : Prop :=
  ∀ (S : Finset ℕ) (D : ℕ),
    (∀ p ∈ S, p.Prime ∧ 3 < p ∧ p ∉ ({5,7,11,13,19,23,31,37,137,547} : Finset ℕ) ∧ p ≠ 17) →
    (∃ p ∈ S, (∀ r ∈ S, p ≤ r) ∧ p ∈ ({43} : Finset ℕ)) →
    ordCompl[2] (∏ p ∈ S, (p+1)) * D = 1476189 * (∏ p ∈ S, p) →
    let B := 2 ^ (22 + (∏ p ∈ S, (p+1)).factorization 2)
    let d := 3*D - B
    let q := B/d + 1
    B < 2^256*d → 48838100 < q → q < 2^128 → (∀ r ∈ S, r < q) →
    q.Prime → ordCompl[2] (q+1) ∣ D →
    (3 ∣ D / ordCompl[2] (q+1) → 309066418 < q) →
    (9 ∣ D / ordCompl[2] (q+1) → 2147483647 < q) →
    B*(q+1) < 2^256*(d - B%d)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R1.H1 := by
  intro high one two three S D members least
  have found := least
  obtain ⟨p, pS, below, value⟩ := found
  simp only [Finset.mem_insert, Finset.mem_singleton] at value
  have pick : ∀ L : Finset ℕ, p ∈ L → ∃ p ∈ S, (∀ r ∈ S, p ≤ r) ∧ p ∈ L :=
    fun L m => ⟨p, pS, below, m⟩
  rcases value with h | h | h | h | h | h | h
  · exact three S D members (pick _ (by simp [h]))
  · exact two S D members (pick _ (by simp [h]))
  · exact one S D members (pick _ (by simp [h]))
  · exact high S D members (pick _ (by simp [h]))
  · exact high S D members (pick _ (by simp [h]))
  · exact high S D members (pick _ (by simp [h]))
  · exact high S D members (pick _ (by simp [h]))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R1_H1_R1
