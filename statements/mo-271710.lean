import Mathlib

/-!
# Zero digits of a p-adic algebraic number (MathOverflow 271710)

Let `p` be a prime and `α ∈ ℤ_[p]` be an algebraic `p`-adic integer satisfying an
irreducible integer polynomial `P ∈ ℤ[X]` of degree `d ≥ 2`.
We show:
1. Every `α ∈ ℤ_[p]` admits a `p`-adic digit expansion `a : ℕ → ℕ` (`a i < p`)
   whose partial sums approximate `α` modulo `p ^ k`.
2. For any such expansion, if `a i = 0` for all `i ∈ [i₀, i₀ + h]`, then `h` obeys
   the effective Liouville-type bound
   `p ^ (h + 1) ≤ (∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j).natAbs) * p ^ ((P.natDegree - 1) * i₀)`.
-/

namespace OMA.S_mo_271710

open scoped Polynomial

/-- Effective upper bound on consecutive zero `p`-adic digits of an algebraic `p`-adic
integer, together with existence of the `p`-adic digit expansion. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (α : ℤ_[p]),
      (∃ a : ℕ → ℕ, (∀ i, a i < p) ∧
        ∀ k : ℕ, (p : ℤ_[p]) ^ k ∣
          α - ∑ i ∈ Finset.range k, (a i : ℤ_[p]) * (p : ℤ_[p]) ^ i) ∧
      (∀ (P : ℤ[X]) (a : ℕ → ℕ),
        Irreducible P → 2 ≤ P.natDegree → Polynomial.aeval α P = 0 →
        (∀ i, a i < p) →
        (∀ k : ℕ, (p : ℤ_[p]) ^ k ∣
          α - ∑ i ∈ Finset.range k, (a i : ℤ_[p]) * (p : ℤ_[p]) ^ i) →
        ∀ i₀ h : ℕ, (∀ i, i₀ ≤ i → i ≤ i₀ + h → a i = 0) →
          p ^ (h + 1) ≤
            (∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j).natAbs) *
              p ^ ((P.natDegree - 1) * i₀)) := by
  sorry

end OMA.S_mo_271710
