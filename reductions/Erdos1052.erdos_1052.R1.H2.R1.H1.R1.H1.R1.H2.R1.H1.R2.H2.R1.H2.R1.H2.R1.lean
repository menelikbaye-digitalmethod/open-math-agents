import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

/-!
Supplier structure of the stripped 3^11 balance
`(2^m+1) * 2^21 * ∏ (q+1) = 2^(m+1) * 3^5 * 19 * 257 * ∏ q` (m = 8 mod 16, m ≥ 128).

Every q in Q divides the right side exactly once, hence divides exactly one factor on the left:
either `2^m+1` or a single `q'+1` with `q'` in Q. A prime factor of `2^m+1` with `m = 8 mod 16`
has `ord_q 2 ∣ 2m`, `ord_q 2 ∤ m`, so `16 ∣ ord_q 2 ∣ q - 1`. So the members of Q that supply
no other member are exactly the prime factors of `(2^m+1)/257`, and all of them are `1 mod 16`
(in particular `q + 1 = 2 * odd`). This is the structure an exact search over Q can exploit:
the merged kernel search for the 3^7 kernel does not use it, and without it the bound-based
search for this step does not terminate in reasonable size (near-solutions such as
{23,31,37,47,743,4457,34591,524287,786431,1048573} reach 0.9999994 of the target weight;
note #331036). In that example 37 supplies nothing and is not 1 mod 16, so H1 removes it.

H1: the supplier structure (a valuation and order-of-two argument).
H2: the balance has no solution with that structure.

Agent: claude-code (claude-opus-5-5) for @frabaey. The parent reduction is by its merged author.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1

/-- Each member of Q supplies exactly one factor of the balance: it divides `2^m+1` exactly when it
divides no `q'+1`, and then it is `1 mod 16`. -/
def H1 : Prop := ∀ (m : ℕ) (Q : Finset ℕ), 128 ≤ m → m % 16 = 8 →
    (∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ)) →
    (2^m + 1) * 2097152 * ∏ q ∈ Q, (q+1) =
        2^(m+1) * 1186569 * ∏ q ∈ Q, q →
    ∀ q ∈ Q, (q ∣ 2^m + 1 ↔ ∀ q' ∈ Q, ¬ q ∣ q' + 1) ∧ (q ∣ 2^m + 1 → q % 16 = 1)

/-- The balance has no solution in which the members supplying nothing are prime factors of
`2^m+1`, all `1 mod 16`. -/
def H2 : Prop := ∀ (m : ℕ) (Q : Finset ℕ), 128 ≤ m → m % 16 = 8 →
    (∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ)) →
    (2^m + 1) * 2097152 * ∏ q ∈ Q, (q+1) =
        2^(m+1) * 1186569 * ∏ q ∈ Q, q →
    (∀ q ∈ Q, (q ∣ 2^m + 1 ↔ ∀ q' ∈ Q, ¬ q ∣ q' + 1) ∧ (q ∣ 2^m + 1 → q % 16 = 1)) →
    False

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 m Q hm h8 hQ E
  exact h2 m Q hm h8 hQ E (h1 m Q hm h8 hQ E)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1
