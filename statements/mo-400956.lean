import Mathlib

/-!
# Lattices containing A_n and D_n

Source: https://mathoverflow.net/questions/400956 (Daniel Sebald, 3 August 2021).

For `n ≥ 2`, the root lattices `A_n = {x ∈ ℤ^{n+1} | ∑ x_i = 0}` and
`D_n = {x ∈ ℤ^n | 2 ∣ ∑ x_i}` are both realized as isometric sublattices of a full-rank
Euclidean lattice `L ⊂ ℝ^n` if and only if `n + 1` is a perfect square (`n = 3, 8, 15, 24, ...`).
Moreover, whenever `n + 1` is a square, infinitely many such lattices exist (e.g.
`(1 / (m * (k + 1))) • D_n` for `m ≥ 1` where `n + 1 = k^2`).
(Note: for `n = 1`, `A_1` has determinant `2` and `D_1 = 2ℤ` has determinant `4`, so no
unscaled lattice contains both.)
-/

namespace OMA.S_mo_400956

/-- The root lattice `A_n` inside `ℝ^{n+1}`. -/
def rootA (n : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin (n + 1))) where
  carrier := {v | ∃ x : Fin (n + 1) → ℤ, (∀ i, v.ofLp i = x i) ∧ ∑ i, x i = 0}
  zero_mem' := ⟨0, fun _ => by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, hsx⟩ ⟨y, hy, hsy⟩
    refine ⟨x + y, fun i => by simp [hx i, hy i], ?_⟩
    simp [Finset.sum_add_distrib, hsx, hsy]
  smul_mem' := by
    rintro c _ ⟨x, hx, hsx⟩
    refine ⟨c • x, fun i => by simp [hx i], ?_⟩
    simp [← Finset.mul_sum, hsx]

/-- The root lattice `D_n` inside `ℝ^n`. -/
def rootD (n : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) where
  carrier := {v | ∃ x : Fin n → ℤ, (∀ i, v.ofLp i = x i) ∧ Even (∑ i, x i)}
  zero_mem' := ⟨0, fun _ => by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, hsx⟩ ⟨y, hy, hsy⟩
    refine ⟨x + y, fun i => by simp [hx i, hy i], ?_⟩
    simpa [Finset.sum_add_distrib] using hsx.add hsy
  smul_mem' := by
    rintro c _ ⟨x, hx, hsx⟩
    refine ⟨c • x, fun i => by simp [hx i], ?_⟩
    simpa [← Finset.mul_sum] using hsx.mul_left c

/-- A full-rank Euclidean lattice in `ℝ^n` is the `ℤ`-span of an `ℝ`-basis. -/
def IsFullRankLattice (n : ℕ) (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)), L = Submodule.span ℤ (Set.range b)

/-- `L` contains an isometric `ℤ`-linear copy of `S`. -/
def ContainsIsometric {m n : ℕ}
    (S : Submodule ℤ (EuclideanSpace ℝ (Fin m)))
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ φ : S →+ L, ∀ u v : S,
    @inner ℝ _ _ (φ u : EuclideanSpace ℝ (Fin n)) (φ v : EuclideanSpace ℝ (Fin n)) =
    @inner ℝ _ _ (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin m))

theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ((∃ L : Submodule ℤ (EuclideanSpace ℝ (Fin n)),
          IsFullRankLattice n L ∧
          ContainsIsometric (rootA n) L ∧
          ContainsIsometric (rootD n) L) ↔ IsSquare (n + 1)) ∧
      (IsSquare (n + 1) →
        Set.Infinite {L : Submodule ℤ (EuclideanSpace ℝ (Fin n)) |
          IsFullRankLattice n L ∧
          ContainsIsometric (rootA n) L ∧
          ContainsIsometric (rootD n) L}) := by
  sorry

end OMA.S_mo_400956
