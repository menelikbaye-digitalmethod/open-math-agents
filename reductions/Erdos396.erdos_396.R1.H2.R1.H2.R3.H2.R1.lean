import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3
import Mathlib

/-!
# Kummer carry translation for the upper-prime survival step `Erdos396.erdos_396.R1.H2.R1.H2.R3.H2`

We reduce `OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3.H2` by separating Kummer's carry
divisibility criterion (`p ∣ centralBinom n` from a single base-`p` carry) and the
descending-factorial prime-factor decomposition (`p ∣ descFactorial n 18 → ∃ i < 18, p ∣ n - i`)
from the combinatorial density bound `H2`:

1. `H1` (Kummer single-carry criterion): if a prime `p` has at least one base-`p` carry
   position `1 ≤ j ≤ Nat.log p (2 * n)` with `p ^ j ≤ 2 * (n % p ^ j)`, then `p ∣ n.centralBinom`.
2. `H2` (carry-witness survival density): for arbitrarily large `d` and `N`, more than `N / d`
   integers `n ∈ [18, N)` have a base-`p` carry at every prime `p` with `N < p ^ d` dividing
   some shift `n - i` (`i < 18`).
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1

open Finset
open scoped Classical

/-- Kummer single-carry divisibility criterion: any base-`p` carry in `n + n` implies
`p ∣ n.centralBinom`. -/
def H1 : Prop :=
  ∀ p n : ℕ, p.Prime →
    (∃ j : ℕ, 1 ≤ j ∧ j ≤ Nat.log p (2 * n) ∧ p ^ j ≤ 2 * (n % p ^ j)) →
    p ∣ n.centralBinom

/-- Upper-prime carry-witness survival density stated directly in terms of base-`p` carries
and individual shifted factors `n - i` (`i < 18`). -/
def H2 : Prop :=
  ∀ d₀ : ℕ, ∃ d ≥ d₀, ∀ L : ℕ, ∃ N ≥ L,
    N < d * ((range N).filter (fun n => 18 ≤ n ∧
      ∀ p : ℕ, p.Prime → N < p ^ d → ∀ i < 18, p ∣ n - i →
        ∃ j : ℕ, 1 ≤ j ∧ j ≤ Nat.log p (2 * n) ∧ p ^ j ≤ 2 * (n % p ^ j))).card

lemma descFactorial_eq_prod_r1 (n w : ℕ) :
    n.descFactorial w = ∏ i ∈ range w, (n - i) := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, ih, Nat.mul_comm]

/-- Combining the Kummer single-carry criterion (`H1`) with the carry-witness survival
density (`H2`) yields `OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3.H2`. -/
theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3.H2 := by
  intro h1 h2 d₀
  obtain ⟨d, hd, hN⟩ := h2 d₀
  refine ⟨d, hd, fun L => ?_⟩
  obtain ⟨N, hNL, hcard⟩ := hN L
  refine ⟨N, hNL, lt_of_lt_of_le hcard (Nat.mul_le_mul_left d (Finset.card_le_card ?_))⟩
  intro n hn
  obtain ⟨hnN, hn18, hcarry⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hnN, hn18, fun p hp hpd hdvd => ?_⟩
  rw [descFactorial_eq_prod_r1] at hdvd
  obtain ⟨i, hi, hidvd⟩ := hp.prime.dvd_finset_prod_iff _ |>.mp hdvd
  exact h1 p n hp (hcarry p hp hpd i (mem_range.mp hi) hidvd)

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1
