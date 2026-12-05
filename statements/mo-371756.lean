import Mathlib

/-!
# Topology of real-zero polynomials with bounded real algebraic varieties

Let `ℝ[x]_d` be the finite-dimensional real vector space of polynomials in `n ≥ 1` variables
of total degree at most `d`, equipped with the Euclidean topology on its monomial basis.
Let `ℝ0[x]_d` be the set of real-zero (RZ) polynomials (`p(0) ≠ 0` and for every `u ∈ ℝ^n`,
all complex roots of `z ↦ p(z • u)` are real), and let `bℝ0[x]_d ⊆ ℝ0[x]_d` be the subset
whose real zero set `{x ∈ ℝ^n | p(x) = 0}` is bounded.

Then `bℝ0[x]_d` has nonempty interior in `ℝ[x]_d` if and only if `n = 1` or `d` is even.

Source: https://mathoverflow.net/questions/371756
-/

namespace OMA.S_mo_371756

/-- Multi-indices `α : Fin n → ℕ` of total degree at most `d`. -/
def monomialIndex (n d : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)).filter
    fun α => (∑ i : Fin n, α i) ≤ d

/-- The finite-dimensional Euclidean space `ℝ[x]_d` of real polynomials in `n` variables
of total degree at most `d`, in the monomial basis. -/
abbrev PolySpace (n d : ℕ) : Type := EuclideanSpace ℝ (monomialIndex n d)

/-- The multivariate polynomial in `ℝ[x_1, ..., x_n]` represented by `c : PolySpace n d`. -/
noncomputable def toMvPoly {n d : ℕ} (c : PolySpace n d) : MvPolynomial (Fin n) ℝ :=
  ∑ α : monomialIndex n d,
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α.1) (c.ofLp α)

/-- A real multivariate polynomial `p` is a real-zero (RZ) polynomial if `p(0) ≠ 0` and
for every direction `u ∈ ℝ^n`, every complex root of `z ↦ p(z • u)` is real. -/
def IsRealZero {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Prop :=
  MvPolynomial.eval (0 : Fin n → ℝ) p ≠ 0 ∧
    ∀ (u : Fin n → ℝ) (z : ℂ),
      MvPolynomial.aeval (fun i : Fin n => z * (u i : ℂ)) p = 0 → z.im = 0

/-- The subset `bℝ0[x]_d` of real-zero polynomials in `ℝ[x]_d` with bounded real zero set. -/
def boundedRealZeroSet (n d : ℕ) : Set (PolySpace n d) :=
  {c : PolySpace n d |
    IsRealZero (toMvPoly c) ∧
    Bornology.IsBounded
      {x : EuclideanSpace ℝ (Fin n) | MvPolynomial.eval x.ofLp (toMvPoly c) = 0}}

theorem main :
    ∀ (n d : ℕ), 1 ≤ n →
      ((interior (boundedRealZeroSet n d)).Nonempty ↔ n = 1 ∨ Even d) := by
  sorry

end OMA.S_mo_371756
