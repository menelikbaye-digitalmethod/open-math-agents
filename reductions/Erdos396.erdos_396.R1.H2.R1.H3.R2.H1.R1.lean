import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2
import Mathlib

/-!
# Large-Prime Single-Factor Decomposition for Aligned Windows

For any prime `p > L`, at most one factor `n - i` (`i < L`) of `n.descFactorial L` is
divisible by `p`. Consequently, checking `(n.descFactorial L).factorization p ≤
n.centralBinom.factorization p` for primes `p > L` reduces equivalently to checking
each individual factor `n - i` divisible by `p`.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1

open scoped BigOperators

/-- For any prime `p > L` and `n ≥ L`, bounding the `p`-adic valuation of each individual
factor `n - i` (`i < L`) divisible by `p` suffices to bound `(n.descFactorial L).factorization p`. -/
def H1 : Prop :=
  ∀ n L p : ℕ, L ≤ n → p.Prime → L < p →
    (∀ i < L, p ∣ n - i → (n - i).factorization p ≤ n.centralBinom.factorization p) →
    (n.descFactorial L).factorization p ≤ n.centralBinom.factorization p

/-- Aligned endpoint search where large-prime valuations are certified term-by-term
on each factor `n - i` of the window. -/
def H2 : Prop :=
  ∀ k : ℕ, 17 ≤ k →
    (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ n : ℕ, k + 2 ≤ n ∧ ((k + 2).factorial *
        ∏ p ∈ (Finset.Ioc ((k + 2) / 2) (k + 2)).filter Nat.Prime, p) ∣ n + 1 ∧
      ∀ i < k + 2, ∀ p : ℕ, p.Prime → k + 2 < p → p ∣ n - i →
        (n - i).factorization p ≤ n.centralBinom.factorization p

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2.H1 := by
  intro h1 h2 k hk hw
  obtain ⟨n, hn, ha, hf⟩ := h2 k hk hw
  refine ⟨n, hn, ha, fun p hp hlt => ?_⟩
  exact h1 n (k + 2) p hn hp hlt (fun i hi hdiv => hf i hi p hp hlt hdiv)

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1
