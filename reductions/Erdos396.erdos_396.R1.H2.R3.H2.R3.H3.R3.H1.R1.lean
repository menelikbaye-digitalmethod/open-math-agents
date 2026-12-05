import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3
import Mathlib

/-!
# Legendre bound for the even branch (`Erdos396.R1.H2.R3.H2.R3.H3.R3.H1.R1`)

The step (even `k ≥ 6`) asks for `n > k` with `((k + 1)!) ^ 2 ∣ n + 1` such that for every
prime `p > k` dividing a factor `n - i` (`i ≤ k`), `padicValNat p (n - i)` is at most the
Legendre carry sum `∑ j ∈ Icc 1 (log p (2 n)), (2 n / p ^ j - 2 (n / p ^ j))`.

`H1` (Kummer and Legendre): the `p`-adic valuation of the central binomial `(2 n).choose n` is at
most that carry sum. Proved through `Nat.factorization_choose'`: each counted carry position `j`
has quotient difference at least `1`.

`H2` is the step with the carry sum replaced by `(Nat.centralBinom n).factorization p`: the
core stated as divisibility information about the central binomial itself.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H1_R1

open Finset

/-- The `p`-adic valuation of `centralBinom n` is at most the Legendre carry sum. -/
def H1 : Prop :=
  ∀ p n : ℕ, p.Prime → (Nat.centralBinom n).factorization p ≤
    ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))

/-- The even branch stated with the valuation of the central binomial. -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → Even k → ∃ n : ℕ, k < n ∧ (Nat.factorial (k + 1)) ^ 2 ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      padicValNat p (n - i) ≤ (Nat.centralBinom n).factorization p

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3.H1 := by
  intro h1 h2 k hk hev
  obtain ⟨n, hkn, hdvd, h⟩ := h2 k hk hev
  exact ⟨n, hkn, hdvd, fun p hp hkp i hi hpi => (h p hp hkp i hi hpi).trans (h1 p n hp)⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H1_R1
