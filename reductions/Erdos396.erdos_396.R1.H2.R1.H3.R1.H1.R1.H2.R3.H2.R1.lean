import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3
import Mathlib

/-!
# Legendre terms as carry indicators (`R1.H2.R1.H3.R1.H1.R1.H2.R3.H2.R1`)

The step asks for `a` such that every entry `a + j` has, at the primes `p > k + 2`, valuation at most the
number of base-`p` carry positions `r ∈ [1, 2 (a + j)]` of `(a + j) + (a + j)`.

`H1` evaluates each Legendre term: `⌊2 n / p ^ j⌋ - 2 ⌊n / p ^ j⌋` is `1` when there is a carry
at position `j` (that is, `p ^ j ≤ 2 (n % p ^ j)`) and `0` otherwise.

`H2` is the step with each Legendre sum replaced by the number of carry positions in the same
range. By `H1` the two quantities are equal.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3_H2_R1



/-- Each Legendre term of the central binomial coefficient is the carry indicator at position `j`. -/
def H1 : Prop :=
  ∀ p n j : ℕ, 0 < p →
    (2 * n) / p ^ j - 2 * (n / p ^ j) = if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0

/-- The step with the Legendre sums replaced by counts of carry positions. -/
def H2 : Prop :=
  ∀ k : ℕ, 17 ≤ k →
    (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ a : ℕ, (k + 2).factorial ^ 2 ∣ a + (k + 2) + 1 ∧
      ∀ j : ℕ, 0 < j → j ≤ k + 2 → ∀ p : ℕ, p.Prime → k + 2 < p →
        (a + j).factorization p ≤
          ∑ r ∈ Finset.Ico 1 (2 * (a + j) + 1), ((2 * (a + j)) / p ^ r - 2 * ((a + j) / p ^ r))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3.H2 := by
  intro h1 h2 k hk hw
  have e : ∀ p X : ℕ, 0 < p →
      ∑ j ∈ Finset.Ico 1 (2 * X + 1), ((2 * X) / p ^ j - 2 * (X / p ^ j)) =
      ((Finset.Ico 1 (2 * X + 1)).filter (fun j => p ^ j ≤ 2 * (X % p ^ j))).card := by
    intro p X hp
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl (fun j _ => h1 p X j hp)
  obtain ⟨a, ha, h⟩ := h2 k hk hw
  exact ⟨a, ha, fun j hj0 hjk p hp hkp => (h j hj0 hjk p hp hkp).trans (le_of_eq (e p _ hp.pos))⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3_H2_R1
