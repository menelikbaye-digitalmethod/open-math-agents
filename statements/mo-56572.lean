import Mathlib

/-!
# Alternating exact minimization of the homogeneous residual

Tony proposes alternating least squares for the homogeneous system in
which the data matrix R is fixed and the orthonormal frame and the unit
parameter vector are the two blocks of unknowns.
https://mathoverflow.net/questions/56572#56976

The two arrays encode the two three-row data blocks for each observation.
The objective is the squared residual norm. The proposed guarantee would
rule out a nonzero-residual fixed point even when a zero residual is
attainable. Here a fixed point minimizes the objective in each block
with the other block held fixed.
-/

namespace OMA.S_mo_56572

open scoped BigOperators

abbrev Frame := Fin 3 → Fin 3 → ℝ

abbrev BlockData (n m : ℕ) := Fin n → Fin 3 → Fin m → ℝ

def IsFrame (f : Frame) : Prop :=
  ∀ i j, f i ⬝ᵥ f j = if i = j then 1 else 0

def IsUnitVector {m : ℕ} (θ : Fin m → ℝ) : Prop := θ ⬝ᵥ θ = 1

noncomputable def blockResidual {m : ℕ} (a : ℝ) (u : Fin 3 → Fin m → ℝ)
    (x z : Fin 3 → ℝ) (θ : Fin m → ℝ) : ℝ :=
  ∑ j, (x j - a * z j) * (u j ⬝ᵥ θ)

noncomputable def cost {n m : ℕ} (a b : Fin n → ℝ) (u v : BlockData n m)
    (f : Frame) (θ : Fin m → ℝ) : ℝ :=
  ∑ i, ((blockResidual (a i) (u i) (f 0) (f 2) θ) ^ 2 +
    (blockResidual (b i) (v i) (f 1) (f 2) θ) ^ 2)

theorem main :
    ∀ (n m : ℕ), 0 < m → m < 2 * n →
      ∀ (a b : Fin n → ℝ) (u v : BlockData n m),
      (∃ f θ, IsFrame f ∧ IsUnitVector θ ∧ cost a b u v f θ = 0) →
      ∀ f θ, IsFrame f → IsUnitVector θ →
      (∀ g, IsFrame g → cost a b u v f θ ≤ cost a b u v g θ) →
      (∀ η, IsUnitVector η → cost a b u v f θ ≤ cost a b u v f η) →
        cost a b u v f θ = 0 := by
  sorry

end OMA.S_mo_56572
