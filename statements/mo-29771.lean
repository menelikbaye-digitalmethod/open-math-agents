import Mathlib

/-!
# Gaps in Dimension Polynomials

Source: https://mathoverflow.net/questions/29771

Let `K ⊆ K⟨η⟩` be a partial differential field extension of characteristic zero,
equipped with `m` mutually commuting derivations `δ₀, …, δ_{m-1}`. For a finite
tuple `η = (η₁, …, ηᵣ)` of elements of `K⟨η⟩`, the Kolchin (differential
dimension) polynomial `ω_{η/K}(t) ∈ ℚ[t]` is the unique polynomial that agrees
with the transcendence degree of `K(δ^α ηₐ : |α| ≤ t)` over `K` for all
sufficiently large `t : ℕ`.

The primary question asks: if `deg(ω_{η/K}) = n > 0`, is it true that for every
`k < n` there exists a finite tuple `ν` in `K⟨η⟩` such that `deg(ω_{ν/K}) = k`?

Not stated here: the post also mentions a commutative-algebra analogy for Hilbert
polynomials of graded algebras for readers unfamiliar with differential algebra;
this file formalizes the primary differential-algebra question on Kolchin
polynomials.
-/

namespace OMA.S_mo_29771

/-- Apply a multi-index `α : Fin m → ℕ` of commuting derivations `δ` to `x : L`,
computing `δ₀^(α 0) (δ₁^(α 1) (⋯ (δ_{m-1}^(α (m-1)) x) ⋯))`. -/
def iterDeriv {L : Type*} [Field L] {m : ℕ} (δ : Fin m → Derivation ℤ L L)
    (α : Fin m → ℕ) (x : L) : L :=
  (List.finRange m).foldr (fun i acc => (δ i)^[α i] acc) x

/-- All derivatives of order at most `t` of the entries of a finite tuple `η`. -/
def derivsUpTo {L : Type*} [Field L] {m r : ℕ} (δ : Fin m → Derivation ℤ L L)
    (η : Fin r → L) (t : ℕ) : Set L :=
  {y : L | ∃ (a : Fin r) (α : Fin m → ℕ), (∑ i : Fin m, α i) ≤ t ∧ y = iterDeriv δ α (η a)}

/-- All derivatives of arbitrary order of the entries of a finite tuple `η`. -/
def allDerivs {L : Type*} [Field L] {m r : ℕ} (δ : Fin m → Derivation ℤ L L)
    (η : Fin r → L) : Set L :=
  {y : L | ∃ (a : Fin r) (α : Fin m → ℕ), y = iterDeriv δ α (η a)}

/-- `IsKolchinPoly K δ η ω` holds when `ω ∈ ℚ[X]` is the Kolchin (differential
dimension) polynomial of the finite tuple `η` over the differential subfield `K`:
for all sufficiently large `t : ℕ`, the transcendence degree of
`K(δ^α ηₐ : |α| ≤ t)` over `K` equals `ω(t)`. -/
def IsKolchinPoly {L : Type*} [Field L] (K : Subfield L) {m r : ℕ}
    (δ : Fin m → Derivation ℤ L L) (η : Fin r → L) (ω : Polynomial ℚ) : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
    ∃ d : ℕ,
      Algebra.trdeg K ↥(IntermediateField.adjoin K (derivsUpTo δ η t)) = (d : Cardinal) ∧
      ω.eval (t : ℚ) = (d : ℚ)

/-- Does every partial differential field extension `K ⊆ K⟨η⟩` of characteristic zero
whose Kolchin polynomial `ω_{η/K}` has degree `n > 0` contain, for every `k < n`,
a finite tuple `ν` whose Kolchin polynomial `ω_{ν/K}` has degree `k`? -/
theorem main :
    ∀ (L : Type) [Field L] [CharZero L]
      (m : ℕ) (δ : Fin m → Derivation ℤ L L),
      (∀ i j x, δ i (δ j x) = δ j (δ i x)) →
      ∀ (K : Subfield L),
        (∀ i, ∀ x ∈ K, δ i x ∈ K) →
        ∀ (r : ℕ) (η : Fin r → L),
          IntermediateField.adjoin K (allDerivs δ η) = ⊤ →
          ∀ (ω : Polynomial ℚ) (n : ℕ),
            IsKolchinPoly K δ η ω →
            ω.degree = (n : WithBot ℕ) →
            0 < n →
            ∀ k : ℕ, k < n →
              ∃ (s : ℕ) (ν : Fin s → L) (ω' : Polynomial ℚ),
                IsKolchinPoly K δ ν ω' ∧ ω'.degree = (k : WithBot ℕ) := by
  sorry

end OMA.S_mo_29771
