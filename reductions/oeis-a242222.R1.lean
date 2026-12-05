import OMAStatements.S_oeis_a242222

-- Reduction oeis-a242222.R1 of A242222: Number of primes p <= (prime(n)+1)/2 such that the harmonic number H(p-1) = sum_{0<k<p} 1/k is a primitive root modulo prime(n), o
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a242222_R1

open OMA.S_oeis_a242222 (harmonicMod)
open scoped Classical

-- The finite range verified in Sun's Remark 3.10.
-- See https://arxiv.org/abs/1405.0290.
def H1 : Prop := ∀ p : ℕ, p.Prime → 5 < p → p < 100000000 →
  ∃ q : ℕ, q.Prime ∧ q ≤ (p + 1) / 2 ∧ IsPrimitiveRoot (harmonicMod p q) (p - 1)

-- Möbius inversion counts primitive values in an arbitrary finite sample.
-- The main term uses only the size of the nonzero part of the sample.
def H2 : Prop := ∀ (p : ℕ) (_ : p.Prime) (Q : Finset ℕ) (f : ℕ → ZMod p),
  let N := p - 1
  let C := fun d : ℕ => ((Q.filter fun q => f q ^ (N / d) = 1).card : ℝ)
  ((Q.filter fun q => IsPrimitiveRoot (f q) N).card : ℝ) =
    C 1 * (N.totient : ℝ) / N +
    ∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℝ) * (C d - C 1 / d)

-- The prime-index harmonic sample is sufficiently close to uniform in the
-- power subgroups, with errors summed over the squarefree divisors of p - 1.
def H3 : Prop := ∀ p : ℕ, p.Prime → 100000000 ≤ p →
  let N := p - 1
  let Q := (Finset.Icc 2 ((p + 1) / 2)).filter Nat.Prime
  let C := fun d : ℕ => ((Q.filter fun q => harmonicMod p q ^ (N / d) = 1).card : ℝ)
  (∑ d ∈ N.divisors, |(ArithmeticFunction.moebius d : ℝ) * (C d - C 1 / d)|) <
    C 1 * (N.totient : ℝ) / N

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a242222.main := by
  intro hFinite hCount hEstimate p hp hpFive
  by_cases hpSmall : p < 100000000
  · exact hFinite p hp hpFive hpSmall
  · let N := p - 1
    let Q := (Finset.Icc 2 ((p + 1) / 2)).filter Nat.Prime
    let C := fun d : ℕ => ((Q.filter fun q => harmonicMod p q ^ (N / d) = 1).card : ℝ)
    let error := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) * (C d - C 1 / d)
    let P := Q.filter fun q => IsPrimitiveRoot (harmonicMod p q) N
    have hEq : (P.card : ℝ) = C 1 * (N.totient : ℝ) / N + ∑ d ∈ N.divisors, error d :=
      hCount p hp Q (harmonicMod p)
    have hErr : (∑ d ∈ N.divisors, |error d|) < C 1 * (N.totient : ℝ) / N :=
      hEstimate p hp (le_of_not_gt hpSmall)
    have hAbs := Finset.abs_sum_le_sum_abs error N.divisors
    have hSum := (abs_lt.mp (hAbs.trans_lt hErr)).1
    have hPos : (0 : ℝ) < P.card := by linarith only [hEq, hSum]
    have hNonempty : P.Nonempty := Finset.card_pos.mp (by exact_mod_cast hPos)
    obtain ⟨q, hq⟩ := hNonempty
    obtain ⟨hqQ, hqRoot⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqRange, hqPrime⟩ := Finset.mem_filter.mp hqQ
    exact ⟨q, hqPrime, (Finset.mem_Icc.mp hqRange).2, hqRoot⟩

end OMA.R_oeis_a242222_R1
