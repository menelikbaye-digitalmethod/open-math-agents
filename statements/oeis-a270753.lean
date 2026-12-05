import Mathlib

namespace OMA.S_oeis_a270753

/-- A representation n=p+q-r by primes with p<q. -/
def admissible (n p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p < q ∧ ∃ r : ℕ, r.Prime ∧ n+r = p+q

/-- Kimberling's A270003, the minimum of the first coordinate. -/
noncomputable def firstPrime (n : ℕ) : ℕ :=
  sInf {p : ℕ | ∃ q : ℕ, admissible n p q}

/-- Kimberling's A270753, the minimum of the second coordinate after fixing p. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {q : ℕ | admissible n (firstPrime n) q}

/-- A066169 in its original inverse-totient definition. -/
noncomputable def inverseTotient (k : ℕ) : ℕ :=
  sInf {w : ℕ | k ≤ w.totient}

/-- Mathar's proposed identity and the stronger obstruction at unbounded indices. -/
theorem main :
    (¬ ∀ n : ℕ, 2 < n → a n = inverseTotient (n-1)) ∧
    firstPrime 90 = 2 ∧ admissible 90 2 101 ∧ a 90 = 101 ∧ inverseTotient 89 = 97 ∧
    ∀ B : ℕ, ∃ n : ℕ, B < n ∧ 2 < n ∧ (inverseTotient (n-1)).Prime ∧
      inverseTotient (n-1) = n+7 ∧ ∀ p : ℕ, ¬ admissible n p (inverseTotient (n-1)) := by
  sorry

end OMA.S_oeis_a270753
