import OMAReductions.R_oeis_a379603_R1

/-!
# Odd-length complementary squares
Sort a hypothetical larger odd-length example by the quotient of its squared
complement by 10^(2n+1). The leading digits restrict this quotient to five
values. The upper endpoint case has an additional gap obstruction.
-/
namespace OMA.R_oeis_a379603_R1_H3_R1
open OMA.S_oeis_a379603

/-- The leading-digit obstruction restricts the quotient to five values. -/
def H1 : Prop := ∀ n k : ℕ, 5 ≤ n → 1 ≤ k → k < 10 ^ (2 * n + 1) - (10 * evenValue n + 6) →
    (∀ i : ℕ, i < 2 * n + 1 → 6 ≤ k ^ 2 % 10 ^ (2 * n + 1) / 10 ^ i % 10) →
    (∀ i : ℕ, (2 * k - k ^ 2 / 10 ^ (2 * n + 1) - 1) / 10 ^ i % 10 ≤ 3) →
  k ^ 2 / 10 ^ (2 * n + 1) ∈ ({2, 3, 22, 25, 27} : Finset ℕ)

/-- Exclude the endpoint quotient. -/
def H2 : Prop := ∀ n k : ℕ, 5 ≤ n → 1 ≤ k → k < 10 ^ (2 * n + 1) - (10 * evenValue n + 6) →
    (∀ i : ℕ, i < 2 * n + 1 → 6 ≤ k ^ 2 % 10 ^ (2 * n + 1) / 10 ^ i % 10) →
    (∀ i : ℕ, (2 * k - k ^ 2 / 10 ^ (2 * n + 1) - 1) / 10 ^ i % 10 ≤ 3) →
  k ^ 2 / 10 ^ (2 * n + 1) = 27 → False

/-- The four remaining interior quotients. -/
def H3 : Prop := ∀ n k : ℕ, 5 ≤ n → 1 ≤ k → k < 10 ^ (2 * n + 1) - (10 * evenValue n + 6) →
    (∀ i : ℕ, i < 2 * n + 1 → 6 ≤ k ^ 2 % 10 ^ (2 * n + 1) / 10 ^ i % 10) →
    (∀ i : ℕ, (2 * k - k ^ 2 / 10 ^ (2 * n + 1) - 1) / 10 ^ i % 10 ≤ 3) →
  k ^ 2 / 10 ^ (2 * n + 1) ∈ ({2, 3, 22, 25} : Finset ℕ) → False

theorem main : H1 → H2 → H3 → OMA.R_oeis_a379603_R1.H3 := by
  intro menu endpoint interior n k hn hk hb low high
  have h := menu n k hn hk hb low high
  by_cases eq : k ^ 2 / 10 ^ (2 * n + 1) = 27
  · exact endpoint n k hn hk hb low high eq
  · apply interior n k hn hk hb low high
    simp only [Finset.mem_insert,Finset.mem_singleton] at h ⊢
    tauto
end OMA.R_oeis_a379603_R1_H3_R1
