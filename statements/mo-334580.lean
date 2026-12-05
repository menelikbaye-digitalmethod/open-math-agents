import Mathlib

/-!
# Is the minimal Chern number of a toric manifold at least 2?
[Source](https://mathoverflow.net/questions/334580)

Via Delzant's theorem, compact symplectic toric manifolds `(M^{2d}, ω, T^d)` correspond
bijectively (up to equivariant symplectomorphism) to Delzant polytopes `Δ ⊂ ℝ^d`,
expressed as finite intersections of half-spaces `⟨v_i, x⟩ ≥ λ_i` with primitive inward
integer normals `v_i ∈ ℤ^d`. Under the symplectic reduction presentation
`M = ℂ^n // K` with `H_2(M; ℤ) ≃ Lie(K)_ℤ = {a ∈ ℤ^n | ∑ a_i v_i = 0}`, the first Chern
class evaluates on `a ∈ H_2(M; ℤ)` as `⟨c_1(M), a⟩ = ∑ a_i`. Thus the minimal Chern number
`N_M` is the least positive integer of the form `∑ a_i` over `a ∈ ker(β)`.
-/

namespace OMA.S_mo_334580

/-- The convex polytope in `ℝ^d` cut out by `n` half-space inequalities `⟨v_i, x⟩ ≥ λ_i`. -/
def halfSpacePolytope {d n : ℕ} (normal : Fin n → Fin d → ℤ) (rhs : Fin n → ℝ) :
    Set (Fin d → ℝ) :=
  { x | ∀ i : Fin n, rhs i ≤ ∑ j : Fin d, (normal i j : ℝ) * x j }

/-- A Delzant polytope in `ℝ^d` (`d ≥ 1`) with `n` irredundant facets: compact, full-dimensional,
simple, rational, and smooth (unimodular) at every vertex. -/
structure DelzantPolytope (d n : ℕ) where
  dim_pos : 0 < d
  normal : Fin n → Fin d → ℤ
  rhs : Fin n → ℝ
  compact : IsCompact (halfSpacePolytope normal rhs)
  nonempty_interior :
    ∃ x : Fin d → ℝ, ∀ i : Fin n, rhs i < ∑ j : Fin d, (normal i j : ℝ) * x j
  irredundant :
    ∀ i : Fin n, ∃ x : Fin d → ℝ,
      (∑ j : Fin d, (normal i j : ℝ) * x j = rhs i) ∧
      (∀ k : Fin n, k ≠ i → rhs k < ∑ j : Fin d, (normal k j : ℝ) * x j)
  delzant :
    ∀ p ∈ (halfSpacePolytope normal rhs).extremePoints ℝ,
      ∃ idx : Fin d ↪ Fin n,
        (∀ i : Fin n,
          (∑ j : Fin d, (normal i j : ℝ) * p j = rhs i) ↔ i ∈ Set.range idx) ∧
        IsUnit (Matrix.of (fun k j : Fin d => normal (idx k) j)).det

/-- The set of positive values of the first Chern class `⟨c_1(M), A⟩` for `A ∈ H_2(M; ℤ)`. -/
def positiveChernValues {d n : ℕ} (P : DelzantPolytope d n) : Set ℕ :=
  { l : ℕ | 0 < l ∧ ∃ a : Fin n → ℤ,
    (∀ j : Fin d, ∑ i : Fin n, a i * P.normal i j = 0) ∧
    ∑ i : Fin n, a i = (l : ℤ) }

/-- The minimal Chern number `N_M = min { l > 0 | ∃ A ∈ H_2(M; ℤ), ⟨c_1(M), A⟩ = l }`. -/
noncomputable def minimalChernNumber {d n : ℕ} (P : DelzantPolytope d n) : ℕ :=
  sInf (positiveChernValues P)

theorem main : ∀ (d n : ℕ) (P : DelzantPolytope d n),
    2 ≤ minimalChernNumber P := by
  sorry

end OMA.S_mo_334580
