import Mathlib

/-!
# Flatness constant in dimension 3

Source: G. Codenotti and F. Santos, *Hollow polytopes of large width*, Proc. Amer. Math. Soc. 148
(2020), Conjecture 1.2 (catalogue entry `flatness-constant-dimension-three`).
Credit: @sirrenderstudios

A convex body `K ⊂ ℝ³` is *hollow* (lattice-free) if its interior contains no point of `ℤ³`. Its
lattice width is `w(K) = min over nonzero u ∈ ℤ³ of (max_{x∈K} u·x − min_{x∈K} u·x)`, and the
flatness constant `Flt(3)` is the supremum of `w(K)` over hollow convex bodies.

Conjecture (Codenotti and Santos): `Flt(3) = 2 + √2`, attained by their hollow tetrahedron.
The lower bound `Flt(3) ≥ 2 + √2` is that explicit example; the open part is the upper bound,
which is the statement below: every hollow convex body in `ℝ³` has lattice width at most
`2 + √2`, i.e. some nonzero integer direction has width at most `2 + √2`.

Conventions:
* Points of `ℝ³` are `x : Fin 3 → ℝ` (the product topology is the Euclidean one); a convex body is
  a compact convex set with nonempty interior.
* The pairing of an integer direction `u : Fin 3 → ℤ` with `x` is `∑ i, (u i : ℝ) * x i`.
* The width of `K` in direction `u` is `sSup (u·K) − sInf (u·K)` (attained, since `K` is compact
  and nonempty).
* Hollow: no integer point `(z i : ℝ)` lies in `interior K`.
-/

namespace OMA.S_flatness_constant_dimension_three

/-- The pairing `u · x` of an integer direction with a point of `ℝ³`. -/
def pair (u : Fin 3 → ℤ) (x : Fin 3 → ℝ) : ℝ := ∑ i, (u i : ℝ) * x i

/-- The width of `K` in the integer direction `u`. -/
noncomputable def width (K : Set (Fin 3 → ℝ)) (u : Fin 3 → ℤ) : ℝ :=
  sSup (pair u '' K) - sInf (pair u '' K)

/-- Codenotti–Santos conjecture (upper bound): every hollow convex body in `ℝ³` has lattice width
at most `2 + √2`. -/
theorem main :
    ∀ K : Set (Fin 3 → ℝ), IsCompact K → Convex ℝ K → (interior K).Nonempty →
      (∀ z : Fin 3 → ℤ, (fun i => (z i : ℝ)) ∉ interior K) →
        ∃ u : Fin 3 → ℤ, u ≠ 0 ∧ width K u ≤ 2 + Real.sqrt 2 := by
  sorry

end OMA.S_flatness_constant_dimension_three
