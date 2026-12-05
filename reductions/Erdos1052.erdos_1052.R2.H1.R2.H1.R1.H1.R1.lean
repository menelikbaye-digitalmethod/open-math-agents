import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H1.R1 of Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H1
-- Credit: @Salofe

/-!
# Erdős 1052: square prime divisors of the shifts, five prime factors classified

The step asks for one bound `A` on the odd primes `p` with `p ^ 2 ∣ 1 + q ^ a_q` for a prime
`q` of a unitary perfect number `n` (`a_q` the exponent of `q` in `n`) with at least four odd
primes occurring to the first power.

Such an `n` is even (the factors `1 + q ^ a_q` of `∏ (1 + q ^ a_q) = 2 n` are even for odd `q`),
so it has at least five distinct prime factors. The solutions are split by that number.

* `H1` (a finite classification, a case of Graham 1989 on squarefree odd parts): if `n`
  has at most five distinct prime factors, then `n = 2 ^ 6 * 3 * 5 * 7 * 13 = 87360`. Then
  `n = 2 ^ a q₁ q₂ q₃ q₄` with odd primes `q₁ < q₂ < q₃ < q₄` and
  `(1 + 2 ^ a) ∏ (1 + q_i) = 2 ^ (a + 1) ∏ q_i`. The four even factors force `a ≥ 3`, then
  `∏ (1 + 1 / q_i) ≥ 16 / 9` forces `q₁ = 3` and `q₂ ∈ {5, 7}`, bounds `q₃`, and for each
  remaining triple the equation is linear in `q₄` with a bounded power `2 ^ a`.
* `H2` (the open core): the same bound for the solutions with at least six distinct prime
  factors. The known unitary perfect number `146361946186458562560000` is of this kind; whether
  there are infinitely many unitary perfect numbers is open.

For `n = 87360` every such `p` satisfies `p ≤ p ^ 2 ≤ 1 + q ^ a_q ≤ 1 + n`, so the bound
`max A 87361` works. `H2` is the step restricted to six or more prime factors, so it is not
stronger than the step.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R1

/-- Classification: a unitary perfect number with at least four simple odd prime factors and at
most five distinct prime factors is `87360`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    n.primeFactors.card ≤ 5 → n = 87360

/-- The open core: the step restricted to at least six distinct prime factors. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    6 ≤ n.primeFactors.card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors,
      p ^ 2 ∣ 1 + q ^ n.factorization q → p ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1.H1 := by
  rintro h1 ⟨A, hA⟩
  refine ⟨max A 87361, fun n hn hcard p hp hp2 q hq hdiv => ?_⟩
  rcases Nat.lt_or_ge n.primeFactors.card 6 with hc | hc
  · have h87 : n = 87360 := h1 n hn hcard (by omega)
    have hn0 : n ≠ 0 := by omega
    have hle : q ^ n.factorization q ≤ n := Nat.ordProj_le q hn0
    have h3 : p ^ 2 ≤ 1 + q ^ n.factorization q := Nat.le_of_dvd (by omega) hdiv
    have h4 : p ≤ p ^ 2 := Nat.le_self_pow (by norm_num) p
    have h5 : p ≤ 87361 := by omega
    exact le_trans h5 (le_max_right _ _)
  · exact le_trans (hA n hn hcard hc p hp hp2 q hq hdiv) (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R1
-- Re-run after the statement or reduction merged upstream.
