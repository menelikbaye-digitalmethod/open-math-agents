import Mathlib.Data.Fin.Basic

/-!
# Does the Hurwitz action of the braid group on rank-into-rank embeddings tend to increase the critical points?

Source: https://mathoverflow.net/questions/319896
Credit: @yhay81

The question starts from a self-distributive algebra `(X, *)`, i.e. `x * (y * z) = (x * y) * (x * z)`,
and says that the positive braid monoid `B_n^+` then acts on `X^n` by
`(x_1, ..., x_n) · σ_i = (x_1, ..., x_{i-1}, x_i * x_{i+1}, x_i, x_{i+2}, ..., x_n)`
(the Hurwitz action).

That this rule defines a right action of `B_n^+` is stated here: the maps `s_i : X^n → X^n`
given by the rule satisfy the defining relations of the positive braid monoid,
`σ_i σ_{i+1} σ_i = σ_{i+1} σ_i σ_{i+1}` and `σ_i σ_j = σ_j σ_i` for `j ≥ i + 2`. For a right
action, `x · σ_i σ_{i+1} σ_i` is `s_i (s_{i+1} (s_i x))`. Coordinates are indexed by
`Fin n = {0, ..., n-1}`, so `s_i` (for `i + 1 < n`) changes the coordinates `i` and `i + 1`.

Not stated here: the partial action of the braid group for left-cancellative `X`, the algebra
of elementary embeddings `j : V_λ → V_λ`, and the question itself (whether the action tends to
increase critical points).
-/

namespace OMA.S_mo_319896

variable {X : Type} (op : X → X → X)

/-- The Hurwitz move `x ↦ x · σ_i`: coordinates `i, i + 1` become `x_i * x_{i+1}, x_i`. -/
def s {n : ℕ} (i : ℕ) (h : i + 1 < n) (x : Fin n → X) : Fin n → X := fun j =>
  if j.val = i then op (x ⟨i, by omega⟩) (x ⟨i + 1, h⟩)
  else if j.val = i + 1 then x ⟨i, by omega⟩ else x j

/-- For a self-distributive operation the Hurwitz moves satisfy the braid relations. -/
theorem main :
    ∀ (X : Type) (op : X → X → X), (∀ x y z, op x (op y z) = op (op x y) (op x z)) →
      ∀ n : ℕ,
        (∀ (i : ℕ) (h : i + 2 < n) (x : Fin n → X),
          s op i (by omega) (s op (i + 1) h (s op i (by omega) x)) =
            s op (i + 1) h (s op i (by omega) (s op (i + 1) h x))) ∧
        (∀ (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n) (x : Fin n → X), i + 2 ≤ j →
          s op i hi (s op j hj x) = s op j hj (s op i hi x)) := by
  sorry

end OMA.S_mo_319896
