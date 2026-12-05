import Mathlib

/-!
# Weights from Sylvester's sequence for the large Fano index examples

Source: https://arxiv.org/abs/2308.06563, Theorem 3.9 and Theorem 3.2, with the facts on Sylvester's
sequence of Section 2 (Chengxi Wang, Fano varieties with conjecturally largest Fano index)

Let s_0 = 2, s_{j+1} = s_j (s_j - 1) + 1 be Sylvester's sequence (2, 3, 7, 43, 1807, ...).

* Section 2: s_n = s_0 ... s_{n-1} + 1 (so the s_i are pairwise coprime), and
  1/s_0 + ... + 1/s_{n-1} = 1 - 1/(s_n - 1).
* Theorem 3.9 (n ≥ 1): h = s_n - 1 and the weights are h/s_0, ..., h/s_{n-1}, 1. Here s_i divides h
  for i < n, every weight divides h, the weights sum to h, and the weight system is well-formed in
  the paper's sense: for each index the gcd of all the other weights is 1.
* Theorem 3.2 (n ≥ 2): with s = s_{n-1}, h = (s - 1)(2 s - 3) and the n + 1 weights
  h/s_0, ..., h/s_{n-2}, s - 1, s - 2: s_i divides h for i ≤ n - 2, the weights sum to h, the weights
  of the first n - 1 indices sum to (2 s - 3)(s - 2) (the step used for the canonical check), the
  first n weights divide h, and the weight system is well-formed. For n = 2, 3, 4 the weights are
  (3, 2, 1), (33, 22, 6, 5), (1743, 1162, 498, 42, 41).

Modelling notes. Only these arithmetic statements are formalized. That the weighted projective space
has only canonical (Gorenstein canonical) singularities, that it is a Fano variety with Fano index h,
and Propositions 3.3, 3.5-3.7, Conjectures 3.6 and 3.10 are NOT formalized; the singularities and the
Fano index are not formalized at all. The weights are natural numbers defined with truncating division
and subtraction; the divisibility clauses say that nothing is truncated. A weight function
`w n i` is used only for i ≤ n, and the weights are indexed from 0 in the order listed above (the
paper indexes them in the reverse order a_n, ..., a_0).
-/

namespace OMA.S_arxiv_2308_06563

/-- Sylvester's sequence: s_0 = 2 and s_{j+1} = s_j (s_j - 1) + 1. -/
def sylvester : ℕ → ℕ
  | 0 => 2
  | j + 1 => sylvester j * (sylvester j - 1) + 1

/-- Theorem 3.9: h = s_n - 1. -/
def h39 (n : ℕ) : ℕ := sylvester n - 1

/-- Theorem 3.9: the weights h/s_0, ..., h/s_{n-1}, 1 at the indices 0, ..., n. -/
def w39 (n i : ℕ) : ℕ := if i < n then h39 n / sylvester i else 1

/-- Theorem 3.2: h = (s_{n-1} - 1)(2 s_{n-1} - 3). -/
def h32 (n : ℕ) : ℕ := (sylvester (n - 1) - 1) * (2 * sylvester (n - 1) - 3)

/-- Theorem 3.2: the weights h/s_0, ..., h/s_{n-2}, s_{n-1} - 1, s_{n-1} - 2 at the indices 0, ..., n. -/
def w32 (n i : ℕ) : ℕ :=
  if i + 2 ≤ n then h32 n / sylvester i
  else if i + 1 = n then sylvester (n - 1) - 1
  else sylvester (n - 1) - 2

theorem main :
    (∀ n : ℕ, sylvester n = (∏ i ∈ Finset.range n, sylvester i) + 1) ∧
    (∀ n : ℕ, (∑ i ∈ Finset.range n, (1 : ℚ) / sylvester i) = 1 - 1 / ((sylvester n : ℚ) - 1)) ∧
    (∀ n : ℕ, 1 ≤ n →
      (∀ i < n, sylvester i ∣ h39 n) ∧
      (∀ i ≤ n, w39 n i ∣ h39 n) ∧
      (∑ i ∈ Finset.range (n + 1), w39 n i = h39 n) ∧
      (∀ j ≤ n, ((Finset.range (n + 1)).erase j).gcd (w39 n) = 1)) ∧
    (∀ n : ℕ, 2 ≤ n →
      (∀ i, i + 2 ≤ n → sylvester i ∣ h32 n) ∧
      (∀ i < n, w32 n i ∣ h32 n) ∧
      (∑ i ∈ Finset.range (n + 1), w32 n i = h32 n) ∧
      (∑ i ∈ Finset.range (n - 1), w32 n i =
        (2 * sylvester (n - 1) - 3) * (sylvester (n - 1) - 2)) ∧
      (∀ j ≤ n, ((Finset.range (n + 1)).erase j).gcd (w32 n) = 1)) ∧
    (List.map (w32 2) (List.range 3) = [3, 2, 1]) ∧
    (List.map (w32 3) (List.range 4) = [33, 22, 6, 5]) ∧
    (List.map (w32 4) (List.range 5) = [1743, 1162, 498, 42, 41]) := by
  sorry

end OMA.S_arxiv_2308_06563
