import Mathlib

/-!
# Compacity and Polignac's conjecture

Source: https://mathoverflow.net/questions/362327

We state the proposed equivalence under Goldbach's conjecture. The constellation diameter
is the minimum span of an admissible tuple of the given length. The recurrence conjecture
allows one absolute cutoff for the composite centers and requires every value occurring
beyond that cutoff to recur at arbitrarily large composite centers.
-/

namespace OMA.S_mo_362327

/-- Strong Goldbach's conjecture. -/
def Goldbach : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q

/-- Every positive even gap occurs between consecutive primes arbitrarily far out. -/
def Polignac : Prop :=
  ∀ u : ℕ, 0 < u → ∀ bound : ℕ, ∃ p : ℕ, bound ≤ p ∧ p.Prime ∧ (p + 2 * u).Prime ∧
    ∀ q : ℕ, p < q → q < p + 2 * u → ¬ q.Prime

/-- An admissible tuple omits a residue class modulo every prime. -/
def Admissible (A : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ a < p, ∀ x ∈ A, x % p ≠ a

/-- Minimal span of an admissible `k`-tuple. A tuple can be translated into `[0, d]`. -/
noncomputable def constellationDiameter (k : ℕ) : ℕ :=
  sInf {d | ∃ A : Finset ℕ, A.card = k ∧ A ⊆ Finset.range (d + 1) ∧ Admissible A}

/-- The smallest radius giving two prime endpoints around the center. -/
noncomputable def firstRadius (n : ℕ) : ℕ :=
  sInf {r | r ≤ n ∧ (n - r).Prime ∧ (n + r).Prime}

/-- The number of primes from just above the left endpoint through the right endpoint. -/
noncomputable def primeCount (n : ℕ) : ℕ :=
  Nat.primeCounting (n + firstRadius n) - Nat.primeCounting (n - firstRadius n)

/-- The compacity of a composite center under Goldbach's conjecture. -/
noncomputable def compacity (n : ℕ) : ℚ :=
  (constellationDiameter (1 + primeCount n) : ℚ) / (2 * (firstRadius n : ℚ))

def Composite (n : ℕ) : Prop := 2 ≤ n ∧ ¬ n.Prime

/-- Every compacity occurring beyond some fixed cutoff occurs infinitely often there. -/
def CompacityConjecture : Prop :=
  ∃ cutoff : ℕ, ∀ n : ℕ, cutoff ≤ n → Composite n → ∀ bound : ℕ,
    ∃ m : ℕ, cutoff ≤ m ∧ bound ≤ m ∧ Composite m ∧ compacity m = compacity n

theorem main : Goldbach → (CompacityConjecture ↔ Polignac) := by
  sorry

end OMA.S_mo_362327
