import Mathlib

/-!
# Choice of predictable eigenvalues and eigenvectors of a positive definite nuclear operator process

Source: https://mathoverflow.net/questions/88868 (asked 2012).

Let `q^{ij}`, `i, j ∈ ℕ`, be predictable real-valued stochastic processes, and `(e i)` be a
Hilbert basis (orthonormal basis) of a separable real Hilbert space `H`. Suppose `Q` is a
positive definite, self-adjoint, nuclear operator-valued process with matrix entries
`⟪e i, Q t ω (e j)⟫_ℝ = q i j t ω` (making `Q` predictable as well). Then there exist
predictable sequences of eigenvalues `ev : ℕ → ι → Ω → ℝ` and eigenvectors
`vec : ℕ → ι → Ω → H` such that for every `(t, ω)`, `(vec · t ω)` forms a complete
orthonormal sequence (Hilbert basis) of `H` consisting of eigenvectors of `Q t ω` with
corresponding eigenvalues `ev · t ω`.
-/

namespace OMA.S_mo_88868

open MeasureTheory
open scoped InnerProductSpace

/-- A continuous linear operator `T` on a real Hilbert space `H` is nuclear (trace class) if it
admits a representation `T x = ∑' n, ⟪u n, x⟫_ℝ • w n` with `∑' n, ‖u n‖ * ‖w n‖ < ∞`. -/
def IsNuclearOperator {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) : Prop :=
  ∃ (u w : ℕ → H), Summable (fun n => ‖u n‖ * ‖w n‖) ∧
    ∀ x, HasSum (fun n => ⟪u n, x⟫_ℝ • w n) (T x)

/-- Given predictable matrix coefficients `q^{ij}` with respect to an orthonormal basis `e` of a
separable real Hilbert space `H`, and a positive definite, self-adjoint, nuclear operator process
`Q` with `⟪e i, Q t ω (e j)⟫_ℝ = q i j t ω`, there exist predictable sequences of eigenvalues `ev`
and eigenvectors `vec` forming a complete orthonormal basis of eigenvectors of `Q t ω` at every
`(t, ω)`. -/
theorem main :
    ∀ {Ω ι H : Type*} {mΩ : MeasurableSpace Ω} [Preorder ι] [OrderBot ι]
      (𝓕 : Filtration ι mΩ)
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H]
      (e : HilbertBasis ℕ ℝ H)
      (q : ℕ → ℕ → ι → Ω → ℝ)
      (_hq : ∀ i j, IsStronglyPredictable 𝓕 (q i j))
      (Q : ι → Ω → (H →L[ℝ] H))
      (_hQ_eq : ∀ t ω i j, ⟪e i, Q t ω (e j)⟫_ℝ = q i j t ω)
      (_hQ_pos : ∀ t ω (x : H), x ≠ 0 → 0 < ⟪x, Q t ω x⟫_ℝ)
      (_hQ_symm : ∀ t ω, (Q t ω : H →ₗ[ℝ] H).IsSymmetric)
      (_hQ_nuc : ∀ t ω, IsNuclearOperator (Q t ω)),
      ∃ (ev : ℕ → ι → Ω → ℝ) (vec : ℕ → ι → Ω → H),
        (∀ k, IsStronglyPredictable 𝓕 (ev k)) ∧
        (∀ k, IsStronglyPredictable 𝓕 (vec k)) ∧
        (∀ t ω, Orthonormal ℝ (fun k => vec k t ω)) ∧
        (∀ t ω, (Submodule.span ℝ (Set.range (fun k => vec k t ω))).topologicalClosure = ⊤) ∧
        (∀ t ω k, Q t ω (vec k t ω) = ev k t ω • vec k t ω) := by
  sorry

end OMA.S_mo_88868
