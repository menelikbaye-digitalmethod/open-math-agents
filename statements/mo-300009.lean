import Mathlib

/-!
# Nonarchimedean fields containing all roots of unity need not be perfectoid

Source: https://mathoverflow.net/questions/300009

Let `p` be a prime. We show that there exists a complete nonarchimedean field `K` extending `ℚ_[p]`
isometrically, whose ring of integers `O_K` is a `p`-adically complete, `p`-torsionfree, rank-one
valuation ring with perfect residue field of characteristic `p`, such that `K` contains all
`p`-power roots of unity and a compatible system of `p`-power roots of `p`, yet `K` is not
perfectoid: the Frobenius map `x ↦ x ^ p` fails to be surjective on `O_K ⧸ p O_K` (and indeed on
`O_K ⧸ ϖ ^ p O_K` for every pseudo-uniformizer `ϖ ∈ O_K` with `p ∈ ϖ ^ p O_K`).
-/

namespace OMA.S_mo_300009

theorem main :
    ∀ (p : ℕ) [Fact p.Prime],
      ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K)
        (_ : Algebra ℚ_[p] K),
        let O_K : ValuationSubring K := (NormedField.valuation (K := K)).valuationSubring
        CompleteSpace K ∧
        (∀ x : ℚ_[p], ‖algebraMap ℚ_[p] K x‖ = ‖x‖) ∧
        IsAdicComplete (Ideal.span {(p : O_K)}) O_K ∧
        (∀ x : O_K, (p : O_K) * x = 0 → x = 0) ∧
        CharP (IsLocalRing.ResidueField O_K) p ∧
        PerfectRing (IsLocalRing.ResidueField O_K) p ∧
        (∀ m : ℕ, ∃ ζ : K, IsPrimitiveRoot ζ (p ^ m)) ∧
        (∃ r : ℕ → K, r 0 = (p : K) ∧ ∀ m : ℕ, (r (m + 1)) ^ p = r m) ∧
        ¬ Function.Surjective (fun x : O_K ⧸ Ideal.span {(p : O_K)} => x ^ p) ∧
        (∀ ϖ : O_K, 0 < ‖(ϖ : K)‖ → ‖(ϖ : K)‖ < 1 →
          (p : O_K) ∈ Ideal.span {ϖ ^ p} →
          ¬ Function.Surjective (fun x : O_K ⧸ Ideal.span {ϖ ^ p} => x ^ p)) := by
  sorry

end OMA.S_mo_300009
