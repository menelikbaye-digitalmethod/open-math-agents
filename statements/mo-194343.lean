import Mathlib

/-! Source: https://mathoverflow.net/questions/194343 -/

open scoped NumberField

namespace OMA.S_mo_194343

def rootSum {K : Type} [Field K] {p : ℕ} (z : 𝓞 K) (I : Finset (Fin (p - 1))) : 𝓞 K :=
  ∑ i ∈ I, z ^ i.val

noncomputable def normProduct {K : Type} [Field K] [NumberField K]
    {p : ℕ} (z : 𝓞 K) : ℕ := by
  classical
  exact ∏ I ∈ (Finset.univ.filter fun I : Finset (Fin (p - 1)) => rootSum z I ≠ 0),
    (Algebra.norm ℤ (rootSum z I)).natAbs

def Occurs {K : Type} [Field K] {p : ℕ} (z : 𝓞 K) (l : ℕ) : Prop :=
  ∃ I : Finset (Fin (p - 1)), rootSum z I ≠ 0 ∧
    ∃ P : Ideal (𝓞 K), P.IsPrime ∧
      P.under ℤ = Ideal.span ({(l : ℤ)} : Set ℤ) ∧ rootSum z I ∈ P

/-- An integer whose prime divisors are exactly the rational primes below
prime divisors of the nonzero subset sums. The cyclotomic prime itself
never occurs. -/
theorem main : ∀ (p : ℕ), p.Prime → 3 < p →
    ∀ (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
      (z : 𝓞 K), IsPrimitiveRoot z p →
      (∀ l : ℕ, l.Prime → (Occurs (p := p) z l ↔ l ∣ normProduct (p := p) z)) ∧
        ¬ Occurs (p := p) z p := by sorry

end OMA.S_mo_194343
