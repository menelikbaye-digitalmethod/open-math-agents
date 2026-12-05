import OMAStatements.S_mo_488236
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod

/-!
Disproof, following the MathOverflow answer of 18 June 2026. Let `Q = {1, 2}` be the trivial
quandle (`i * j = j`), `S = {1, 2}` and `σ = (1 2)`. Put `β_{1,2} = σ` and `β_{i,j} = 1`
otherwise, and `β'_{i,j} = β_{σ i, σ j}`. Both are cocycles (all values commute), and
`(i, s) ↦ (σ i, s)` is an isomorphism from `Q ×_β S` to `Q ×_{β'} S`. If `γ` made them
cohomologous, then `σ = β'_{2,1} = γ(2 * 1) β_{2,1} γ(1)⁻¹ = γ(1) γ(1)⁻¹ = 1`, a contradiction.
-/

namespace OMA.P_mo_488236

open OMA.S_mo_488236

/-- The trivial quandle on two elements: `x * y = y`. -/
def op (_x y : Bool) : Bool := y

/-- `β_{x,y} = σ` for `(x, y) = (1, 2)` and `1` otherwise, with `1 = false`, `2 = true`. -/
def β (x y : Bool) : Equiv.Perm Bool :=
  if x = false ∧ y = true then Equiv.swap false true else 1

/-- `β'_{x,y} = β_{σ x, σ y}`. -/
def β' (x y : Bool) : Equiv.Perm Bool := β (!x) (!y)

/-- The isomorphism `(i, s) ↦ (σ i, s)`. -/
def φ : Bool × Bool ≃ Bool × Bool where
  toFun p := (!p.1, p.2)
  invFun p := (!p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp

theorem quandle : IsQuandle op :=
  ⟨by decide, by decide, fun _ => Function.bijective_id⟩

theorem cocycle : IsCocycle op β := ⟨by decide, by decide⟩

theorem cocycle' : IsCocycle op β' := ⟨by decide, by decide⟩

theorem iso : ∀ p q, φ (ext op β p q) = ext op β' (φ p) (φ q) := by
  decide

theorem not_cohomologous : ¬ Cohomologous op β β' := by
  rintro ⟨γ, hγ⟩
  have h := hγ true false
  have h1 : β' true false = Equiv.swap false true := by decide
  have h2 : β true false = 1 := by decide
  rw [h1, h2, mul_one] at h
  simp only [op, mul_inv_cancel] at h
  exact absurd h (by decide)

theorem disproved : ¬ (∀ (Q S : Type) (op : Q → Q → Q), IsQuandle op →
      ∀ β β' : Q → Q → Equiv.Perm S, IsCocycle op β → IsCocycle op β' →
        (∃ φ : Q × S ≃ Q × S, ∀ p q, φ (ext op β p q) = ext op β' (φ p) (φ q)) →
          Cohomologous op β β') := by
  intro H
  exact not_cohomologous (H Bool Bool op quandle β β' cocycle cocycle' ⟨φ, iso⟩)

end OMA.P_mo_488236

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_488236.main) := by
  exact OMA.P_mo_488236.disproved
