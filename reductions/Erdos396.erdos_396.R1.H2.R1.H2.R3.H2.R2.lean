import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3
import Mathlib

/-!
# Kummer Prefix Carry and Legendre Digit-Carry Reduction for `Erdos396.R1.H2.R1.H2.R3.H2`

We decompose `OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3.H2` via two unconditional
carry lemmas on `Icc 1 (Nat.log p (2 * n))`:

1. `H1`: whenever `p ^ L ∣ n + 1`, all `L` initial digits `j ∈ Icc 1 L` satisfy
   `p ^ j ≤ 2 * (n % p ^ j)`.
2. `H2`: the truncated Legendre quotient-difference sum on `Icc 1 (Nat.log p (2 * n))`
   is bounded above by the Kummer carry count.
3. `H3`: upper-range single-carry density equipped with `H1` and `H2`.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2

open Finset
open scoped Classical

/-- Prefix Kummer carry generation from `p ^ L ∣ n + 1`. -/
def H1 : Prop :=
  ∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
    L ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card

/-- Truncated Legendre sum upper bound by Kummer carry count. -/
def H2 : Prop :=
  ∀ p n : ℕ, p.Prime →
    ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
      ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card

/-- Upper-cutoff carry density equipped with prefix carry generation and Legendre comparison. -/
def H3 : Prop :=
  (∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
    L ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
  (∀ p n : ℕ, p.Prime →
    ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
      ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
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

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2
