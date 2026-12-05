import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2
import Mathlib

/-!
# Divisibility of the central binomial coefficient prime by prime (`R1.H2.R1.H3.R3.H1.R2.H3.R3`)

The step (under its two premises) asks for a positive upper density of windows
`a + 1, ..., a + k + 2` all of whose entries `m` divide `C(2m, m)`.

`H1` is the prime-by-prime divisibility criterion: if `v_p(m) ≤ v_p(C(2m, m))` at every prime `p`,
then `m ∣ C(2m, m)`.

`H2` is the step with `m ∣ C(2m, m)` replaced by those valuation inequalities.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2_H3_R3

open Finset
open scoped Classical

/-- Divisibility `m ∣ C(2m, m)` from the valuation inequalities at every prime. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m →
    (∀ p : ℕ, p.Prime → m.factorization p ≤ m.centralBinom.factorization p) →
    m ∣ m.centralBinom

/-- The step with the divisibility stated through valuations. -/
def H2 : Prop :=
  (∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
    L ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
  (∀ p n : ℕ, p.Prime →
    ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
      ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
  ∀ k : ℕ, 17 ≤ k →
    (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ d : ℕ, 0 < d ∧ ∀ M : ℕ, ∃ N ≥ M, N ≤ d *
      ((Finset.range N).filter fun a => ∀ i ∈ Finset.range (k + 2),
        ∀ p : ℕ, p.Prime →
          (a + i + 1).factorization p ≤ (a + i + 1).centralBinom.factorization p).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2.H3 := by
  intro h1 h2 q1 q2 k hk hw
  obtain ⟨d, hd, h⟩ := h2 q1 q2 k hk hw
  refine ⟨d, hd, fun M => ?_⟩
  obtain ⟨N, hN, hle⟩ := h M
  refine ⟨N, hN, hle.trans (Nat.mul_le_mul_left d (Finset.card_le_card ?_))⟩
  intro a ha
  simp only [Finset.mem_filter] at ha ⊢
  exact ⟨ha.1, fun i hi => h1 (a + i + 1) (by omega) (ha.2 i hi)⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2_H3_R3
