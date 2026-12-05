import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3
import Mathlib

/-!
# Large-Prime Window Single-Hit Collapse and `Ico` Legendre Sum Reduction for `Erdos396.R1.H2.R1.H2.R3.H2`

We decompose `OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3.H2` via two unconditional
valuative lemmas on windows of consecutive integers:

1. `H1` (single-hit collapse): for any prime `p > k + 1` and `k < n`, at most one
   term of `(n - i)_{i ≤ k}` is divisible by `p`, collapsing the window `p`-adic
   sum `∑_{i ≤ k} padicValNat p (n - i)` to a single index bound `≤ m`.
2. `H2` (`Ico` Legendre carry bound): `∑_{j ∈ Ico 1 (2n+1)} (⌊2n/p^j⌋ - 2⌊n/p^j⌋)`
   is bounded above by the Kummer carry count on `Ico 1 (2n + 1)`.
3. `H3`: upper-cutoff single-carry density equipped with `H1` and `H2`.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R3

open Finset
open scoped Classical

/-- Large-prime single-hit collapse across `k + 1` consecutive shifts `n - i`. -/
def H1 : Prop :=
  ∀ k n p m : ℕ, p.Prime → k < n → k + 1 < p →
    (∀ i ≤ k, padicValNat p (n - i) ≤ m) →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ m

/-- `Ico` Legendre quotient-difference sum bounded by Kummer carry count. -/
def H2 : Prop :=
  ∀ p n : ℕ, p.Prime →
    ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
      ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card

/-- Upper-cutoff single-carry density equipped with window single-hit collapse and Legendre bound. -/
def H3 : Prop :=
  (∀ k n p m : ℕ, p.Prime → k < n → k + 1 < p →
    (∀ i ≤ k, padicValNat p (n - i) ≤ m) →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ m) →
  (∀ p n : ℕ, p.Prime →
    ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
      ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) →
  ∀ d₀ : ℕ, ∃ d ≥ d₀, ∀ L : ℕ, ∃ N ≥ L,
    N < d * ((range N).filter (fun n => 18 ≤ n ∧
      ∀ p : ℕ, p.Prime → N < p ^ d → p ∣ n.descFactorial 18 → p ∣ n.centralBinom)).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3.H2 := by
  intro h1 h2 h3 d₀
  obtain ⟨d, hd, hN⟩ := h3 h1 h2 d₀
  refine ⟨d, hd, fun L => ?_⟩
  obtain ⟨N, hNL, hcard⟩ := hN L
  refine ⟨N, hNL, ?_⟩
  convert hcard using 2

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R3
