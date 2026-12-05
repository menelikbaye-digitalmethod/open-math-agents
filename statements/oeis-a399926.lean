import Mathlib

/-!
# Primitive-root densities in progressions (OEIS A399926)

Source: https://oeis.org/A399926
Normalization: https://oeis.org/A306198
Artin constant: https://oeis.org/A005596
Credit: @Andolini001

The conjecture is about a density among all primes, with the progression and
primitive-root conditions both in the numerator. The squarefree kernel c is
signed. The gcd restriction and both cases of the Kronecker symbol follow
the OEIS comment.
-/

open Filter Topology

namespace OMA.S_oeis_a399926

/-- The product R(n,m) from the OEIS comment. -/
def weight (n m : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, (p - if m % p = 1 then 1 else 0)

/-- A306198, expressed as the sum of R over a complete reduced residue system. -/
def normalizer (n : ℕ) : ℕ :=
  ∑ m ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n), weight n m

/-- The Kronecker symbol at 2. -/
def symbolAtTwo (c : ℤ) : ℤ :=
  if c % 2 = 0 then 0 else if c % 8 = 1 ∨ c % 8 = 7 then 1 else -1

/-- The Kronecker symbol for a positive denominator m. Split off its power
of 2 and use the Jacobi symbol for the odd part. -/
def kronecker (c : ℤ) (m : ℕ) : ℤ :=
  symbolAtTwo c ^ (m.factorization 2) *
    jacobiSym c (m / 2 ^ (m.factorization 2))

/-- The Artin constant, an Euler product over the primes. -/
noncomputable def artinConstant : ℝ :=
  ∏' p : {p : ℕ // p.Prime},
    (1 - (1 : ℝ) / ((p.val : ℝ) * ((p.val : ℝ) - 1)))

/-- Count the primes at most x in the progression for which g is a primitive root. -/
noncomputable def primeCount (g : ℤ) (n m x : ℕ) : ℕ :=
  {p : ℕ | p.Prime ∧ p ≤ x ∧ p ≡ m [MOD n] ∧
    IsPrimitiveRoot (g : ZMod p) (p - 1)}.ncard

/-- The conjectured normalized counting limits for the two symbol values. -/
theorem main :
    ∀ (c : ℤ) (b n m : ℕ),
      Squarefree c → c ≠ 1 → 0 < b → 0 < n →
      (if c % 4 = 1 then c else 4 * c) ∣ (n : ℤ) →
      Nat.Coprime m n →
      let g : ℤ := (b : ℤ) ^ 2 * c
      g ≠ -1 → (¬ ∃ (d : ℤ) (k : ℕ), 1 < k ∧ g = d ^ k) →
      (kronecker c m = -1 →
        Tendsto (fun x : ℕ => (primeCount g n m x : ℝ) / Nat.primeCounting x)
          atTop (𝓝 ((2 * (weight n m : ℝ) / normalizer n) * artinConstant))) ∧
      (kronecker c m = 1 →
        Tendsto (fun x : ℕ => (primeCount g n m x : ℝ) / Nat.primeCounting x)
          atTop (𝓝 0)) := by
  sorry

end OMA.S_oeis_a399926
