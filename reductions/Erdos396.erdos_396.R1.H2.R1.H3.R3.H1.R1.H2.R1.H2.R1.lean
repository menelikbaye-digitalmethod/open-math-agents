import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R1
import Mathlib

/-!
# Legendre terms as carry indicators (`R1.H2.R1.H3.R3.H1.R1.H2.R1.H2.R1`)

The step asks for windows whose entries `m` have, at every prime `p ∣ m`, `v_p(m)` at most the number of
base-`p` carry positions `j ∈ [1, 2 m]` of `m + m`.

`H1` evaluates each Legendre term: `⌊2 n / p ^ j⌋ - 2 ⌊n / p ^ j⌋` is `1` when there is a carry
at position `j` (that is, `p ^ j ≤ 2 (n % p ^ j)`) and `0` otherwise.

`H2` is the step with each Legendre sum replaced by the number of carry positions in the same
range. By `H1` the two quantities are equal.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R1_H2_R1

open scoped Classical

/-- Each Legendre term of the central binomial coefficient is the carry indicator at position `j`. -/
def H1 : Prop :=
  ∀ p n j : ℕ, 0 < p →
    (2 * n) / p ^ j - 2 * (n / p ^ j) = if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0

/-- The step with the Legendre sums replaced by counts of carry positions. -/
def H2 : Prop :=
  ∀ k : ℕ, 17 ≤ k →
    (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ d : ℕ, 0 < d ∧ ∀ M : ℕ, ∃ N ≥ M, N ≤ d *
      ((Finset.range N).filter fun a => ∀ i ∈ Finset.range (k + 2),
        ∀ p : ℕ, p.Prime → p ∣ a + i + 1 →
          (a + i + 1).factorization p ≤
            ∑ j ∈ Finset.Ico 1 (2 * (a + i + 1) + 1), ((2 * (a + i + 1)) / p ^ j - 2 * ((a + i + 1) / p ^ j))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hk hw
  have e : ∀ p X : ℕ, 0 < p →
      ∑ j ∈ Finset.Ico 1 (2 * X + 1), ((2 * X) / p ^ j - 2 * (X / p ^ j)) =
      ((Finset.Ico 1 (2 * X + 1)).filter (fun j => p ^ j ≤ 2 * (X % p ^ j))).card := by
    intro p X hp
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl (fun j _ => h1 p X j hp)
  obtain ⟨d, hd, hfreq⟩ := h2 k hk hw
  refine ⟨d, hd, fun M => ?_⟩
  obtain ⟨N, hN, hcard⟩ := hfreq M
  refine ⟨N, hN, hcard.trans (Nat.mul_le_mul_left d (Finset.card_le_card ?_))⟩
  intro a ha
  rw [Finset.mem_filter] at ha ⊢
  exact ⟨ha.1, fun i hi p hp hpd => (ha.2 i hi p hp hpd).trans (le_of_eq (e p _ hp.pos))⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R1_H2_R1
