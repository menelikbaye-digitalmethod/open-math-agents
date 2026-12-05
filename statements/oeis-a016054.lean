import Mathlib

/-!
# OEIS A016054: the generalized repunit prime counting conjecture

Source: https://oeis.org/A016054
Credit: @JensFred

Paul Bourdelais's post linked by the catalogue gives the counting form
in its first numbered property. For base b the prime-value count up to x,
divided by log base |b| of log base |b| of x, is conjectured to tend to
exp(Euler's constant).
https://listserv.nodak.edu/cgi-bin/wa.exe?A2=NMBRTHRY;417ab0d6.0906

The post gives the domain as bases having repunit primes and excludes
exponent 2 for negative bases. We read the base condition literally as
having at least one such prime, so this includes base 4.
-/

open Filter Topology

namespace OMA.S_oeis_a016054

def repunit (b : ℤ) (p : ℕ) : ℤ := (b ^ p - 1) / (b - 1)

def primeValues (b : ℤ) : Set ℕ :=
  {v | v.Prime ∧ ∃ p : ℕ, p.Prime ∧ (0 < b ∨ p ≠ 2) ∧ (v : ℤ) = repunit b p}

/-- Count distinct positive prime values up to the real cutoff x. -/
noncomputable def primeCount (b : ℤ) (x : ℝ) : ℕ :=
  (primeValues b ∩ {v : ℕ | (v : ℝ) ≤ x}).ncard

theorem main :
    ∀ b : ℤ, 2 ≤ b.natAbs → (primeValues b).Nonempty →
      Tendsto
        (fun x : ℝ => (primeCount b x : ℝ) /
          Real.logb (b.natAbs : ℝ) (Real.logb (b.natAbs : ℝ) x))
        atTop (𝓝 (Real.exp Real.eulerMascheroniConstant)) := by
  sorry

end OMA.S_oeis_a016054
