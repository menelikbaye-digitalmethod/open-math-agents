import Mathlib

/-!
# Ellipses maximize the Haar measure of almost-symmetries (dimension 2)

Source: https://mathoverflow.net/questions/160754

Credit: Sudharsan Rajendiran

For a convex body `K ⊂ ℝⁿ` with the origin in its interior and `λ ≥ 1`, let
`R(K, λ) = {T ∈ GL(n, ℝ) : (1/λ) K ⊆ T(K) ⊆ λ K}` and `ρ(K, λ) = μ(R(K, λ))`, where `μ` is the
Haar measure on `GL(n, ℝ)` given by `dA / |det A|ⁿ` (`dA` the Lebesgue measure on `n × n`
matrices). The asker's Question 3: intuitively ellipsoids maximize `ρ`; can this be verified at
least in dimension `2`? We state the dimension `2` claim: for every such `K ⊂ ℝ²` and every
`λ ≥ 1`, `ρ(K, λ) ≤ ρ(D, λ)`, where `D` is the closed Euclidean unit disk (all centred
ellipses give the same value, since `ρ` is invariant under `K ↦ S(K)` for `S ∈ GL(2, ℝ)`).

Formalization conventions.
* Points of the plane are `x : Fin 2 → ℝ`; a `2 × 2` matrix is a function `Fin 2 → Fin 2 → ℝ`
  with Lebesgue measure, acting by `Matrix.mulVec`.
* A convex body containing the origin in its interior: convex, compact, `0 ∈ interior K`.
* `T(K) ⊆ λ K` and `(1/λ) K ⊆ T(K)` use pointwise scalar multiplication of sets; the
  condition `(1/λ) K ⊆ T(K)` forces `T` to be invertible, so the set below lies in `GL(2, ℝ)`.
* `ρ` is the lower Lebesgue integral of `|det A|⁻²` over this set, valued in `ℝ≥0∞`.
-/

namespace OMA.S_mo_160754

open MeasureTheory Pointwise

/-- The closed Euclidean unit disk in `ℝ²`. -/
def disk : Set (Fin 2 → ℝ) := {x | x 0 ^ 2 + x 1 ^ 2 ≤ 1}

/-- `R(K, λ)`: matrices `A` with `(1/λ) K ⊆ A(K) ⊆ λ K`. -/
def Rset (K : Set (Fin 2 → ℝ)) (lam : ℝ) : Set (Fin 2 → Fin 2 → ℝ) :=
  {A | lam⁻¹ • K ⊆ (fun x => (Matrix.of A).mulVec x) '' K ∧
    (fun x => (Matrix.of A).mulVec x) '' K ⊆ lam • K}

/-- `ρ(K, λ)`: the Haar measure `dA / |det A|²` of `R(K, λ)`. -/
noncomputable def rho (K : Set (Fin 2 → ℝ)) (lam : ℝ) : ENNReal :=
  ∫⁻ A in Rset K lam, ENNReal.ofReal (|(Matrix.of A).det| ^ 2)⁻¹

theorem main : ∀ (K : Set (Fin 2 → ℝ)), Convex ℝ K → IsCompact K → (0 : Fin 2 → ℝ) ∈ interior K →
    ∀ lam : ℝ, 1 ≤ lam → rho K lam ≤ rho disk lam := by
  sorry

end OMA.S_mo_160754
