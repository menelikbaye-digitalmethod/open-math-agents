import Mathlib

namespace OMA.S_arxiv_2212_10116

/-- Laurent polynomials in `d` variables over the `p`-adic integers, with
their exponent vectors written as integer tuples. -/
abbrev Laurent (p d : ℕ) [Fact (Nat.Prime p)] :=
  AddMonoidAlgebra (PadicInt p) (Fin d → ℤ)

/-- Corollary 3.3 of Alin Bostan, Armin Straub, and Sergey Yurkevich,
*On the representability of sequences as constant terms*
(https://arxiv.org/abs/2212.10116). For `A(n) = ct(P^n Q)`,
the terms at `p^s n + k` and `p^r n + k` agree modulo `p^r`
when `s ≥ r ≥ 1` and each coordinate of each exponent in `P^k Q` has
absolute value less than `p`. -/
theorem main :
    ∀ (p d : ℕ) [Fact (Nat.Prime p)] (P Q : Laurent p d) (n k r s : ℕ),
      1 ≤ r → r ≤ s →
      (∀ a ∈ (P ^ k * Q).coeff.support, ∀ i : Fin d, Int.natAbs (a i) < p) →
      PadicInt.toZModPow r ((P ^ (p ^ s * n + k) * Q).coeff 0) =
        PadicInt.toZModPow r ((P ^ (p ^ r * n + k) * Q).coeff 0) := by
  sorry

end OMA.S_arxiv_2212_10116
