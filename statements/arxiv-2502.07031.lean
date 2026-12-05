import Mathlib

/-!
# Sylvester weights in the large-index Calabi-Yau construction

Source: https://arxiv.org/abs/2502.07031, Section 3 (the check that K_P is Cartier for the weighted
projective spaces P_1^(n), P_2^(n), and the identity used in the proof of Lemma 3.9) and the index
values of Theorem 0.1 (Jas Singh, "Smooth Calabi-Yau varieties with large index and Betti numbers")

Let s_0 = 2, s_{j+1} = s_j (s_j - 1) + 1 be Sylvester's sequence (2, 3, 7, 43, ...). For n ≥ 1 the
paper puts d_1 = 2 s_{n-1} - 2 and d_2 = s_n - 1, and uses the weighted projective spaces
P(d_1/s_0, ..., d_1/s_{n-2}, 1, 1) and P(d_2/s_0, ..., d_2/s_{n-1}, 1). The arithmetic facts stated
here are:

* s_i divides d_2 for i < n, and the sum over i < n of d_2 / s_i is d_2 - 1 (used in Lemma 3.9);
* the weights of each of the two systems sum to d_1, respectively d_2, and each weight divides its
  sum (the weights of P_1 are indexed 0, ..., n, those of P_2 likewise), which is the criterion for
  K_P to be Cartier in Section 3;
* the index (s_{n-1} - 1)(2 s_{n-1} - 3) of Theorem 0.1 takes the values 1, 6, 66, 3486 for
  n = 1, 2, 3, 4 (the table in Theorem 0.1).

Modelling notes. Only these numerical statements are formalized. The geometry (the polytopes,
Lemma 3.9 itself, the Calabi-Yau varieties V^(n) and the claim that their index is the stated
number) is NOT formalized. The weights are natural numbers defined with truncating division;
the divisibility clauses say that nothing is truncated.
-/

namespace OMA.S_arxiv_2502_07031

/-- Sylvester's sequence: s_0 = 2 and s_{j+1} = s_j (s_j - 1) + 1. -/
def sylvester : ℕ → ℕ
  | 0 => 2
  | j + 1 => sylvester j * (sylvester j - 1) + 1

/-- The degree d_1 = 2 s_{n-1} - 2 of the first weight system. -/
def d1 (n : ℕ) : ℕ := 2 * sylvester (n - 1) - 2

/-- The degree d_2 = s_n - 1 of the second weight system. -/
def d2 (n : ℕ) : ℕ := sylvester n - 1

/-- The weights (d_1/s_0, ..., d_1/s_{n-2}, 1, 1), at indices 0, ..., n. -/
def w1 (n i : ℕ) : ℕ := if i + 2 ≤ n then d1 n / sylvester i else 1

/-- The weights (d_2/s_0, ..., d_2/s_{n-1}, 1), at indices 0, ..., n. -/
def w2 (n i : ℕ) : ℕ := if i < n then d2 n / sylvester i else 1

/-- The index (s_{n-1} - 1)(2 s_{n-1} - 3) of Theorem 0.1. -/
def index (n : ℕ) : ℕ := (sylvester (n - 1) - 1) * (2 * sylvester (n - 1) - 3)

theorem main :
    (∀ n : ℕ, 1 ≤ n →
      (∀ i < n, sylvester i ∣ d2 n) ∧
      (∑ i ∈ Finset.range n, d2 n / sylvester i = d2 n - 1) ∧
      (∑ i ∈ Finset.range (n + 1), w1 n i = d1 n) ∧
      (∀ i ≤ n, w1 n i ∣ d1 n) ∧
      (∑ i ∈ Finset.range (n + 1), w2 n i = d2 n) ∧
      (∀ i ≤ n, w2 n i ∣ d2 n)) ∧
    index 1 = 1 ∧ index 2 = 6 ∧ index 3 = 66 ∧ index 4 = 3486 := by
  sorry

end OMA.S_arxiv_2502_07031
