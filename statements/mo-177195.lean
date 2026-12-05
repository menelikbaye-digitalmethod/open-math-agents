import Mathlib

/-!
# Base change of schemes over rings of S-integers

Source: https://mathoverflow.net/questions/177195 (MathOverflow question 177195, CC BY-SA).

The question (current version): let S be a finite set of maximal ideals of the ring of integers
O_K of a number field K and let A = O_K[S^{-1}]. Let X be an arbitrary A-scheme and consider the
scheme X_A = X ×_ℤ A as an A-scheme via the second projection. Is X_A the disjoint union of at
most [K : ℚ] copies of X?

This file states the claim for affine A-schemes X = Spec B, B an arbitrary A-algebra, and with
isomorphism of schemes (not of A-schemes). This special case is implied by the claim of the
question, so a counterexample to `main` is a counterexample to the claim.

Reading choices:
- O_K[S^{-1}] is the ring of S-integers `S.integer K` of Mathlib: the elements of K whose
  valuation at every maximal ideal outside S is at most one. Maximal ideals of O_K are its
  height one primes (`IsDedekindDomain.HeightOneSpectrum`).
- For X = Spec B we have X_A = Spec (A ⊗_ℤ B), and a disjoint union of m copies of Spec B is
  Spec (B^m). Affine schemes are isomorphic iff their rings are, so X_A is a disjoint union of m
  copies of X (as schemes) iff `A ⊗[ℤ] B ≃+* (Fin m → B)`. Isomorphism as A-schemes would also
  require A-linearity; dropping it gives the weaker claim stated here.

Status: the answer (score 2) says no, but its example (A = ℤ[x]/(x^2)) belongs to an earlier
version of the question and is not of the form O_K[S^{-1}]. We refute `main` with our own example:
K = ℚ(i), S = ∅, so A = ℤ[i], and B = A/𝔭 for a maximal ideal 𝔭 containing 2. Then
A ⊗_ℤ B has the nonzero nilpotent (1 + i) ⊗ 1 (its square is 2i ⊗ 1 = i ⊗ 2 = 0), while every
power B^m of the field B is reduced. The April 2024 Stack Exchange data dump was used; later
answers were not seen.

Not stated: non-affine A-schemes and the finer notion of isomorphism of A-schemes (both are
covered by the refutation, since `main` is the weaker claim), and the earlier versions of the
question.
-/

open NumberField TensorProduct

namespace OMA.S_mo_177195

/-- For every number field `K`, every finite set `S` of maximal ideals of `𝓞 K` and every algebra
`B` over `A = O_K[S^{-1}]`, the ring `A ⊗[ℤ] B` is isomorphic to a product of at most `[K : ℚ]`
copies of `B`. -/
theorem main : ∀ (K : Type) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))), S.Finite →
    ∀ (B : Type) [CommRing B] [Algebra (S.integer K) B],
      ∃ m : ℕ, m ≤ Module.finrank ℚ K ∧ Nonempty ((S.integer K) ⊗[ℤ] B ≃+* (Fin m → B)) := by
  sorry

end OMA.S_mo_177195
