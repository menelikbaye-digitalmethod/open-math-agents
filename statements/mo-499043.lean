import Mathlib

/-!
# Commensurate frequencies give infinitely many common zeros

Source: https://mathoverflow.net/questions/499043

For the indicated sums of one-coordinate exponentials, it suffices that
the frequencies in one coordinate are integer multiples of a common
nonzero complex number. That coordinate then has a common period for all
the equations. Translating the origin by its integer multiples gives
distinct common zeros.
-/

namespace OMA.S_mo_499043

noncomputable def exponentialSum {n m r : ℕ}
    (a b : Fin m → Fin r → ℂ) (index : Fin m → Fin r → Fin n)
    (i : Fin m) (z : Fin n → ℂ) : ℂ :=
  ∑ q, a i q * Complex.exp (b i q * z (index i q))

theorem main : ∀ (n m r : ℕ) (a b : Fin m → Fin r → ℂ)
    (index : Fin m → Fin r → Fin n) (j : Fin n) (β : ℂ),
    β ≠ 0 →
    (∀ i q, index i q = j → ∃ k : ℤ, b i q = (k : ℂ) * β) →
    (∀ i, exponentialSum a b index i 0 = 0) →
    ∃ v : Fin n → ℂ, v ≠ 0 ∧
      (∀ i, Function.Periodic (exponentialSum a b index i) v) ∧
      Function.Injective (fun k : ℤ => k • v) ∧
      (∀ (k : ℤ) i, exponentialSum a b index i (k • v) = 0) := by
  sorry

end OMA.S_mo_499043
