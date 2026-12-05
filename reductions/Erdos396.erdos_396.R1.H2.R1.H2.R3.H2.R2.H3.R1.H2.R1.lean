import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1
import Mathlib

/-!
# Cofactor digits as digits of the endpoint (`R1.H2.R1.H2.R3.H2.R2.H3.R1.H2.R1`)

The step is a finite odd Bonferroni bound on smooth-rich prefixes, in which the bad primes
`P d N n` of an endpoint `n` are those with `N < p ^ d` whose cofactor digits
`(n / p) / p ^ j % p`, `j < d`, all lie in the lower half.

`H1` is the digit-shift identity `n / p / p ^ j = n / p ^ (j + 1)`: the digit of the cofactor
`n / p` in position `j` is the digit of `n` in position `j + 1`.

`H2` is the step with the bad primes described by the digits `n / p ^ (j + 1) % p` of the
endpoint itself. By `H1` the two descriptions of `P d N n` are the same set, so `H2` is the step.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1_H2_R1

open Finset
open scoped Classical

/-- Dividing by `p` and then by `p ^ j` is dividing by `p ^ (j + 1)`. -/
def H1 : Prop :=
  ∀ n p j : ℕ, n / p / p ^ j = n / p ^ (j + 1)

/-- The step with the bad-prime digits read off the endpoint. -/
def H2 : Prop :=
  let S (N : ℕ) := (range N).filter (fun n => 18≤n ∧ ∀ p : ℕ, p.Prime → 34<p →
        p∣n.descFactorial 18 → p^2≤2*n)
  let P (d N n : ℕ) := (n.descFactorial 18).primeFactors.filter (fun p => N<p^d ∧
        ∀ j<d, 2*((n/p^(j+1))%p)<p)
  ∃ C : ℕ, 0<C ∧ ∀ D : ℕ, 0<D → (∀ L : ℕ, ∃ N≥L, N<D*(S N).card) →
    ∃ d : ℕ, 5≤d ∧ 294912*D*C^2≤d^2 ∧ ∃ b : ℕ, b≤9*d ∧
      ∀ L : ℕ, ∃ N≥L, 34^d≤N ∧ N<C*D*(S N).card ∧
        ((S N).card : ℤ) ≤ (C : ℤ) * ∑ k∈range (2*b+2),
          (-1 : ℤ)^k * ∑ n∈S N, ((P d N n).card.choose k : ℤ)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1.H2 := by
  intro h1 h2
  have e : ∀ n p j : ℕ, n / p / p ^ j = n / p ^ (j + 1) := h1
  have hP : (fun d N n : ℕ => (n.descFactorial 18).primeFactors.filter (fun p => N<p^d ∧
        ∀ j<d, 2*((n/p^(j+1))%p)<p)) =
      (fun d N n : ℕ => (n.descFactorial 18).primeFactors.filter (fun p => N<p^d ∧
        ∀ j<d, 2*(((n/p)/p^j)%p)<p)) := by
    funext d N n
    apply Finset.filter_congr
    intro p _
    simp only [e]
  unfold H2 at h2
  rw [hP] at h2
  exact h2

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1_H2_R1
