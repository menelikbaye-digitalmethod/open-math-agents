import Mathlib

/-!
# Number of vectors such that the projection is decomposable

Source: https://mathoverflow.net/questions/290865
Credit: @Andyi955

Let `V` be a vector space of dimension `n ≥ 6` over a finite field `F` of size `q`, and let
`ω ∈ ⋀^{n-3} V` be nonzero. Its annihilator subspace is `V_ω = {z ∈ V : ω ∧ z = 0}`.
Assuming `dim V_ω = n - k` with `5 ≤ k ≤ n`, MathOverflow #290865 asks whether the number of
vectors `x ∈ V` such that `ω ∧ x ∈ ⋀^{n-2} V` is decomposable is at most
`q^{n-k} (q^{k-3} - 1) (q^2 + 1)`.

## Encoding

* The finite field `𝔽_q` is encoded as any finite field `(F : Type) [Field F] [Fintype F]` with
  `q = Fintype.card F`.
* `V` is any finite-dimensional `F`-vector space with `Module.finrank F V = n`.
* `⋀^{n-3} V` is Mathlib's exterior power `⋀[F]^(n - 3) V` (a submodule of `ExteriorAlgebra F V`),
  and the exterior product `ω ∧ x` is `(ω : ExteriorAlgebra F V) * ExteriorAlgebra.ι F x`.
* The annihilator subspace `V_ω = {z ∈ V : ω ∧ z = 0}` is defined as `annihilator ω`, the kernel
  of the linear map `z ↦ ω * ExteriorAlgebra.ι F z`.
* A decomposable element of `⋀^d V` is defined as `IsDecomposable d η`: a nonzero element of the
  form `v_1 ∧ ⋯ ∧ v_d` (`ExteriorAlgebra.ιMulti F d v`) for linearly independent vectors
  `v : Fin d → V`.
-/

namespace OMA.S_mo_290865

/-- The annihilator subspace `V_ω = {z ∈ V : ω ∧ z = 0}` of an element `ω ∈ ⋀^d V`. -/
def annihilator {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {d : ℕ}
    (ω : ⋀[F]^d V) : Submodule F V :=
  LinearMap.ker ((LinearMap.mulLeft F (ω : ExteriorAlgebra F V)).comp (ExteriorAlgebra.ι F))

/-- An element of `ExteriorAlgebra F V` is decomposable of degree `d` if it is nonzero and equals
`v 0 ∧ ⋯ ∧ v (d - 1)` for a linearly independent family `v : Fin d → V`. -/
def IsDecomposable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] (d : ℕ)
    (η : ExteriorAlgebra F V) : Prop :=
  η ≠ 0 ∧ ∃ v : Fin d → V, LinearIndependent F v ∧ η = ExteriorAlgebra.ιMulti F d v

/-- **MathOverflow #290865**: For an `n`-dimensional vector space `V` (`n ≥ 6`) over a finite field
`F` of cardinality `q`, and a nonzero `ω ∈ ⋀^{n-3} V` whose annihilator subspace `V_ω` has
dimension `n - k` with `5 ≤ k ≤ n`, the number of `x ∈ V` for which `ω ∧ x ∈ ⋀^{n-2} V` is
decomposable is at most `q^{n-k} (q^{k-3} - 1) (q^2 + 1)`. -/
theorem main :
    ∀ (F : Type) [Field F] [Fintype F]
      (V : Type) [AddCommGroup V] [Module F V] [Module.Finite F V]
      (n k : ℕ),
      6 ≤ n →
      5 ≤ k →
      k ≤ n →
      Module.finrank F V = n →
      ∀ (ω : ⋀[F]^(n - 3) V),
        ω ≠ 0 →
        Module.finrank F (annihilator ω) = n - k →
        Set.ncard
          {x : V | IsDecomposable (n - 2) ((ω : ExteriorAlgebra F V) * ExteriorAlgebra.ι F x)} ≤
          Fintype.card F ^ (n - k) * (Fintype.card F ^ (k - 3) - 1) * (Fintype.card F ^ 2 + 1) := by
  sorry

end OMA.S_mo_290865
