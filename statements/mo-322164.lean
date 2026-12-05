import Mathlib

/-!
# Valuation rings are the maximal pairs (subring, prime ideal)

Source: https://mathoverflow.net/questions/322164 (Valuation Rings and Ultrafilters II)

Let `K` be a field and let `𝒮` be the set of pairs `(R, 𝔭)` with `R` a subring of `K` and `𝔭` a
prime ideal of `R`. Order it by `(R, 𝔭) ≤ (S, 𝔮)` when `R ⊆ S` and `𝔮 ∩ R = 𝔭`. The question recalls
the elementary fact that the valuation rings with fraction field `K` are precisely the maximal
elements of `𝒮`; the pre-screened claim to settle is exactly this fact.

Formalization notes:
* `Pair K` is the type of pairs `(R, 𝔭)`; `Pair.le x y` is the order above, where `𝔮 ∩ R` is the
  preimage of `y.p` under the inclusion `x.R → y.R`.
* `x` is maximal when every `y` above it is also below it (the order is a partial order, so this
  is the usual notion of a maximal element).
* A pair is a valuation ring of `K` when its ring is Mathlib's `ValuationSubring K` (which means
  `x ∈ R` or `x⁻¹ ∈ R` for each `x ≠ 0`, so the fraction field is `K`), and its prime is the maximal
  ideal of that valuation ring, which Mathlib describes as `ValuationSubring.nonunits`.
-/

namespace OMA.S_mo_322164

/-- A subring `R` of `K` together with a prime ideal `p` of `R`. -/
structure Pair (K : Type*) [Field K] where
  R : Subring K
  p : Ideal R
  isPrime : p.IsPrime

/-- `(R, p) ≤ (S, q)` when `R ⊆ S` and `q ∩ R = p`. -/
def Pair.le {K : Type*} [Field K] (x y : Pair K) : Prop :=
  ∃ h : x.R ≤ y.R, y.p.comap (Subring.inclusion h) = x.p

/-- The maximal elements of `Pair K` are exactly the valuation rings of `K`, each with its maximal
ideal as the prime. -/
theorem main : ∀ (K : Type*) [Field K] (x : Pair K),
    (∀ y : Pair K, x.le y → y.le x) ↔
      ∃ A : ValuationSubring K, A.toSubring = x.R ∧
        ∀ r : x.R, r ∈ x.p ↔ (r : K) ∈ A.nonunits := by
  sorry

end OMA.S_mo_322164
