import Mathlib

open scoped BigOperators

namespace OMA.S_oeis_a357057

def firstPassing (test : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel + 1, p => if test p then p else firstPassing test fuel (p + 1)

/-- The terms of A356886 through index n, newest first. The artificial
zero at index 0 never affects a search for a positive unused product. -/
def history : ℕ → List ℕ
  | 0 => [0]
  | n + 1 =>
    let prior := history n
    let low := 2 ^ (n + 1).log2
    let term := if n + 1 = low then n + 1 else
      let reflected := 2 * low - (n + 1)
      let a := prior[n - reflected]?.getD 1
      -- A prime divisor of M!+1 exceeds M, so one of the candidates
      -- in the interval is necessarily an unused multiplier.
      let bound := (prior.foldl max 3).factorial + 1
      let p := firstPassing (fun p => decide p.Prime && !(prior.contains (a*p))) bound 3
      a*p
    term :: prior

def baseTerm (n : ℕ) : ℕ := (history n).headD 0

def term (n : ℕ) : ℕ := baseTerm (2 ^ n + 1) / baseTerm (2 ^ n - 1)

def blockStart (m j : ℕ) : ℕ := 1 + ∑ i ∈ Finset.range j, (2 + m + i)

def primeStart (m j : ℕ) : ℕ := ∑ i ∈ Finset.range j, (1 + m + i)

/-- The stated pattern alternates one prime used twice with increasingly
long runs of primes used once, reading the odd primes in their order. -/
theorem main : ∃ (m : ℕ) (p : ℕ → ℕ), StrictMono p ∧
    Set.range p = {q : ℕ | q.Prime ∧ 2 < q} ∧
    ∀ j, term (blockStart m j) = p (primeStart m j) ∧
      term (blockStart m j + 1) = p (primeStart m j) ∧
      ∀ t < m + j, term (blockStart m j + 2 + t) = p (primeStart m j + 1 + t) := by
  sorry

end OMA.S_oeis_a357057
