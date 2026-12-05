import Mathlib

/-!
# OEIS A309696

Numbers `m` such that the numerator of `Sum_{k=1..m, gcd(k,m) = 1} 1/k^2` is divisible by `m^2`.

Offset: `1, 2`
DATA: `1, 39, 42, 78, 155, 156, 266, 310, 465, 546, 620, 793, 798, 930, 1092, 1586, 1596, 1638, 1860, 2170, ...`

Related sequence OEIS A290815:
Numbers `m` such that the numerator of `Sum_{k=1..m, gcd(k,m) = 1} 1/k` is divisible by `m^3`.
DATA: `1, 39, 78, 155, 310, 465, 546, 793, 798, 930, 1092, 1586, 1638, 1860, 2170, 2379, ...`

Conjectures (OEIS A309696 comments):
1. Probably A290815 is a subset of these numbers. How to prove it?
2. Conjecture: odd terms of this sequence are odd terms of A290815.
-/

namespace OMA.S_oeis_a309696

/-- Sum of `1 / k^e` over integers `1 ≤ k ≤ m` coprime to `m`. -/
def coprimeHarmonic (m e : ℕ) : ℚ :=
  ∑ k ∈ (Finset.Icc 1 m).filter (fun k => Nat.Coprime k m), (1 : ℚ) / (k : ℚ) ^ e

/-- Membership in OEIS A309696: `m ≥ 1` and `m^2` divides the numerator of
`∑_{1 ≤ k ≤ m, gcd(k,m)=1} 1 / k^2`. -/
def isA309696 (m : ℕ) : Prop :=
  1 ≤ m ∧ ((m : ℤ) ^ 2 ∣ (coprimeHarmonic m 2).num)

/-- Membership in OEIS A290815: `m ≥ 1` and `m^3` divides the numerator of
`∑_{1 ≤ k ≤ m, gcd(k,m)=1} 1 / k`. -/
def isA290815 (m : ℕ) : Prop :=
  1 ≤ m ∧ ((m : ℤ) ^ 3 ∣ (coprimeHarmonic m 1).num)

theorem main :
    (∀ m : ℕ, isA290815 m → isA309696 m) ∧
    (∀ m : ℕ, Odd m → (isA309696 m ↔ isA290815 m)) := by
  sorry

end OMA.S_oeis_a309696
