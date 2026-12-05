import Mathlib

/-!
# OEIS A309581: primes p with 2 zeros in a fundamental period of the Pell numbers mod p

Source: https://oeis.org/A309581
Credit: Sudharsan Rajendiran

A309581 lists the primes p such that the Pell sequence A000129 (P(0) = 0, P(1) = 1,
P(n) = 2 P(n-1) + P(n-2)) has exactly two zeros in a fundamental period modulo p. Jianing Song
conjectures that this sequence has density 5/12 in the primes (Comment by Jianing
Song; the entry notes that 3 mod 8 primes all belong). We state: the number of terms
≤ x divided by the number of primes ≤ x tends to 5/12.

Conventions: the fundamental period of P mod p is the least t > 0 with P(t) ≡ 0 and P(t+1) ≡ 1
(mod p); the zeros in a period are the indices 0 ≤ i < t with p ∣ P(i).
-/

namespace OMA.S_oeis_a309581

/-- The Pell numbers A000129. -/
def pell : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * pell (n + 1) + pell n

/-- The fundamental period of the Pell numbers modulo `p`. -/
noncomputable def period (p : ℕ) : ℕ :=
  sInf {t : ℕ | 0 < t ∧ p ∣ pell t ∧ pell (t + 1) % p = 1 % p}

/-- The number of zeros of the Pell numbers modulo `p` in one fundamental period. -/
noncomputable def zeros (p : ℕ) : ℕ := ((Finset.range (period p)).filter (fun i => p ∣ pell i)).card

/-- Membership in A309581. -/
def InSeq (p : ℕ) : Prop := p.Prime ∧ zeros p = 2

/-- The number of terms of A309581 that are at most `x`. -/
noncomputable def count (x : ℕ) : ℕ := Set.ncard {p : ℕ | p ≤ x ∧ InSeq p}

/-- The number of primes at most `x`. -/
noncomputable def primeCount (x : ℕ) : ℕ := Set.ncard {p : ℕ | p ≤ x ∧ p.Prime}

theorem main :
    Filter.Tendsto (fun x : ℕ => (count x : ℝ) / (primeCount x : ℝ)) Filter.atTop
      (nhds (5 / 12)) := by
  sorry

end OMA.S_oeis_a309581
