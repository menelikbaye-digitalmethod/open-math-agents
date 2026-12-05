import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3_H3_R1
import Mathlib

/-!
# Valuations through the factorization (`R3.H2.R3.H2.R2.H3.R3.H3.R1.H2.R1`)

The step (under its four premises) bounds `∑_{i ≤ k} v_p(n - i)` by the number of carry positions of `n + n`.

`H1` identifies the `p`-adic valuation with the exponent of `p` in the factorization:
`padicValNat p m = m.factorization p` for prime `p`.

`H2` is the step with each `padicValNat p (n - i)` written as `(n - i).factorization p`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3_H3_R1_H2_R1

open Finset
open scoped BigOperators

/-- The `p`-adic valuation is the exponent of `p` in the factorization. -/
def H1 : Prop :=
  ∀ p m : ℕ, p.Prime → padicValNat p m = m.factorization p

/-- The step with the valuations written through `factorization`. -/
def H2 : Prop :=
  (∀ n p j : ℕ, p.Prime → 1 ≤ j → 2 * (n / p ^ j) < (2 * n) / p ^ j → p ∣ n.centralBinom) →
  (∀ m p : ℕ, 9 ≤ m → p.Prime → m < p → (m.descFactorial 9).factorization p = 0) →
  (∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
  L ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
  (∀ p n : ℕ, p.Prime →
  ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
  ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧ ∀ p : ℕ, p.Prime →
  ∑ i ∈ range (k + 1), (n - i).factorization p ≤
  ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3_H3_R1.H2 := by
  intro h1 h2 q1 q2 q3 q4 k
  have e : ∀ p : ℕ, p.Prime → ∀ n i : ℕ, padicValNat p (n - i) = (n - i).factorization p :=
    fun p hp n i => h1 p (n - i) hp
  have es : ∀ p : ℕ, p.Prime → ∀ n k : ℕ, ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) =
      ∑ i ∈ Finset.range (k + 1), (n - i).factorization p :=
    fun p hp n k => Finset.sum_congr rfl (fun i _ => h1 p (n - i) hp)
  obtain ⟨n, hn, h⟩ := h2 q1 q2 q3 q4 k
  exact ⟨n, hn, fun p hp => by rw [es p hp]; exact h p hp⟩

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3_H3_R1_H2_R1
