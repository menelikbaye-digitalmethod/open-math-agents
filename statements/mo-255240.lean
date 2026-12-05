import Mathlib

/-!
# MathOverflow 255240: Dependence of optimization problem on the linear constraints

Source: https://mathoverflow.net/questions/255240
Credit: @YevhenDiachenko0

Fix `n` distinct reals `x_1, ..., x_n` and a matrix `c`. For probability vectors `α, β` on the
`n` points let `M(α, β)` be the set of matrices `p ≥ 0` with row sums `α`, column sums `β` and
`∑_j p_ij x_j = α_i x_i` for all `i` (a martingale optimal transport problem), and let
`P(α, β) = sup_{p ∈ M(α, β)} ∑_{i,j} p_ij c_ij`. The question: is there a continuous
`f : ℝⁿ × ℝⁿ → ℝ_+` with `f(0, 0) = 0` such that
`|P(α, β) - P(α', β')| ≤ f(α - α', β - β')` for all pairs of probability vectors `(α, β)`,
`(α', β')` with `M(α, β) ≠ ∅` and `M(α', β') ≠ ∅`?

Conventions. Vectors are functions `Fin n → ℝ`, the points are an injective `x : Fin n → ℝ`,
`ℝⁿ × ℝⁿ` is `(Fin n → ℝ) × (Fin n → ℝ)` with its product topology, and `f` may depend on `x`
and `c` (which the post fixes) but not on the marginals. `P` is `sSup` of the set of values
(a genuine supremum whenever `M(α, β)` is nonempty, since the values are bounded).
-/

namespace OMA.S_mo_255240

/-- `M(α, β)`: the plans `p = (p_ij)` with row sums `α`, column sums `β`, nonnegative entries
and the martingale constraint `∑_j p_ij x_j = α_i x_i`. -/
def M {n : ℕ} (x α β : Fin n → ℝ) : Set (Fin n → Fin n → ℝ) :=
  {p | (∀ i, ∑ j, p i j = α i) ∧ (∀ j, ∑ i, p i j = β j) ∧ (∀ i j, 0 ≤ p i j) ∧
    ∀ i, ∑ j, p i j * x j = α i * x i}

/-- `P(α, β) = sup_{p ∈ M(α, β)} ∑_{i,j} p_ij c_ij`. -/
noncomputable def P {n : ℕ} (x : Fin n → ℝ) (c : Fin n → Fin n → ℝ) (α β : Fin n → ℝ) : ℝ :=
  sSup ((fun p : Fin n → Fin n → ℝ => ∑ i, ∑ j, p i j * c i j) '' M x α β)

/-- `α` is a probability distribution on the `n` points. -/
def IsProb {n : ℕ} (α : Fin n → ℝ) : Prop := (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1

theorem main : ∀ (n : ℕ) (x : Fin n → ℝ) (c : Fin n → Fin n → ℝ), Function.Injective x →
    ∃ f : (Fin n → ℝ) × (Fin n → ℝ) → ℝ, Continuous f ∧ (∀ z, 0 ≤ f z) ∧ f (0, 0) = 0 ∧
      ∀ α β α' β' : Fin n → ℝ, IsProb α → IsProb β → IsProb α' → IsProb β' →
        (M x α β).Nonempty → (M x α' β').Nonempty →
        |P x c α β - P x c α' β'| ≤ f (α - α', β - β') := by
  sorry

end OMA.S_mo_255240
