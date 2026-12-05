import Mathlib

/-!
# Density of prescribed primitive roots in arithmetic progressions

Sources: https://oeis.org/A306198 and https://oeis.org/A399926.
Densities are measured among all primes, as specified by PrimePi(N)
in A306198. The Kronecker symbol with positive denominator is the
Jacobi symbol on its odd part times the contribution from powers of two.
-/

namespace OMA.S_oeis_a306198

open Filter
open scoped Topology

def atTwo (c : ℤ) : ℤ :=
  if c % 2 = 0 then 0 else if c % 8 = 1 ∨ c % 8 = 7 then 1 else -1

def kronecker (c : ℤ) (m : ℕ) : ℤ :=
  let e := m.factorization 2
  atTwo c ^ e * jacobiSym c (m / 2 ^ e)

def residueWeight (n m : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, (p - (if m % p = 1 then 1 else 0))

def modulusWeight (n : ℕ) : ℕ :=
  ∑ m ∈ (Finset.range n).filter (Nat.Coprime n), residueWeight n m

noncomputable def artinConstant : ℝ :=
  ∏' p : {p : ℕ // Nat.Prime p},
    (1 - 1 / ((p.val : ℝ) * ((p.val : ℝ) - 1)))

noncomputable def primeCount (a : ℤ) (n m N : ℕ) : ℕ := by
  classical
  exact ((Finset.range (N + 1)).filter fun p =>
    p.Prime ∧ p % n = m % n ∧ orderOf (a : ZMod p) = p - 1).card

theorem main :
    ∀ (c : ℤ) (b n m : ℕ), Squarefree c → c ≠ 1 → 0 < b → 0 < n → 0 < m →
      (if c % 4 = 1 then c else 4 * c) ∣ (n : ℤ) → Nat.Coprime m n →
      let a : ℤ := (b : ℤ)^2 * c
      a ≠ -1 → (∀ k : ℕ, 2 ≤ k → ∀ x : ℤ, x ^ k ≠ a) →
      Tendsto (fun N : ℕ => (primeCount a n m N : ℝ) / (N.primeCounting : ℝ))
        atTop (𝓝 (if kronecker c m = -1 then
          artinConstant * (2 * residueWeight n m : ℝ) / modulusWeight n else 0)) := by
  sorry

end OMA.S_oeis_a306198
