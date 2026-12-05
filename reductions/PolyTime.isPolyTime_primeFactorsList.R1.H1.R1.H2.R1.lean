import OMAReductions.R_PolyTime_isPolyTime_primeFactorsList_R1_H1_R1

-- Reduction PolyTime.isPolyTime_primeFactorsList.R1.H1.R1.H2.R1 of step PolyTime.isPolyTime_primeFactorsList.R1.H1.R1.H2

/-!
# Least-prime-factor threshold reduction for polynomial-time bounded-factor queries

Reduces `PolyTime.isPolyTime_primeFactorsList.R1.H1.R1.H2` (deciding whether an odd integer `n ≥ 3`
has an odd prime divisor `p ≤ b`) to deciding the single threshold predicate `n.minFac ≤ b`,
factoring out the three-way arithmetic equivalence between odd prime divisors `≤ b`, nontrivial
divisors `2 ≤ d ≤ b`, and `n.minFac ≤ b`.
-/

namespace OMA.R_PolyTime_isPolyTime_primeFactorsList_R1_H1_R1_H2_R1

open ComplexityTheory

/-- Three-way equivalence for odd integers `n ≥ 3` and any bound `b`: existence of an odd prime
divisor `p ≤ b` is equivalent to existence of a nontrivial divisor `2 ≤ d ≤ b`, which is equivalent
to `n.minFac ≤ b`. -/
def H1 : Prop :=
  ∀ n b : ℕ, 3 ≤ n → ¬ 2 ∣ n →
    ((∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ≤ b ∧ p ∣ n) ↔ (∃ d : ℕ, 2 ≤ d ∧ d ≤ b ∧ d ∣ n)) ∧
    ((∃ d : ℕ, 2 ≤ d ∧ d ≤ b ∧ d ∣ n) ↔ n.minFac ≤ b)

/-- Polynomial-time least-prime-factor threshold query: decide `n.minFac ≤ b` for odd `n ≥ 3` and
`2 ≤ b` with `b * b ≤ n`. -/
def H2 : Prop :=
  ∃ query : ℕ × ℕ → Bool, IsPolyTime query ∧
    ∀ n b : ℕ, 3 ≤ n → ¬ 2 ∣ n → 2 ≤ b → b * b ≤ n →
      (query (n, b) = true ↔ n.minFac ≤ b)

theorem main : H1 → H2 →
    OMA.R_PolyTime_isPolyTime_primeFactorsList_R1_H1_R1.H2 := by
  intro hequiv ⟨query, hpoly, hspec⟩
  refine ⟨query, hpoly, fun n b hn hodd hb hbb => ?_⟩
  obtain ⟨h1, h2⟩ := hequiv n b hn hodd
  exact (hspec n b hn hodd hb hbb).trans (h1.trans h2).symm

end OMA.R_PolyTime_isPolyTime_primeFactorsList_R1_H1_R1_H2_R1
