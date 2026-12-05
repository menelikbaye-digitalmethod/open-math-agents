import Mathlib.Logic.Equiv.Defs
import Mathlib.GroupTheory.Perm.Basic

/-!
# Trivial quandle covers (Question 1)

Source: https://mathoverflow.net/questions/488236 (21 February 2025).

A quandle is a set `Q` with a binary operation `*` such that `x * (y * z) = (x * y) * (x * z)`,
`x * x = x`, and every left multiplication `L_x : y ↦ x * y` is bijective. A quandle cocycle
with values in `Sym(S)` is a map `β : Q × Q → Sym(S)`, `(x, y) ↦ β_{x,y}`, with
`β_{x*y, x*z} β_{x,z} = β_{x, y*z} β_{y,z}` and `β_{x,x} = 1`. Then `Q × S` with
`(x, a) * (y, b) = (x * y, β_{x,y}(b))` is a quandle, written `Q ×_β S`. Two cocycles are
cohomologous if there is `γ : Q → Sym(S)` with `β'_{x,y} = γ(x * y) β_{x,y} γ(y)⁻¹` for all
`x, y`; cohomologous cocycles give isomorphic quandles. The question asks:

> Question 1. If `β` and `β'` are cohomologous, then `Q ×_β S` and `Q ×_{β'} S` are isomorphic as
> quandles. What about the converse?

This file states the converse for all quandles `Q`, sets `S` and cocycles `β, β'`. Products of
permutations are composition (`(f * g) b = f (g b)`). Question 2 (the case `β' = 1`) is not
stated here.
-/

namespace OMA.S_mo_488236

/-- `op` is a quandle operation on `Q`. -/
def IsQuandle {Q : Type} (op : Q → Q → Q) : Prop :=
  (∀ x y z, op x (op y z) = op (op x y) (op x z)) ∧ (∀ x, op x x = x) ∧
    ∀ x, Function.Bijective (op x)

/-- `β` is a quandle cocycle of `(Q, op)` with values in `Sym(S)`. -/
def IsCocycle {Q S : Type} (op : Q → Q → Q) (β : Q → Q → Equiv.Perm S) : Prop :=
  (∀ x y z, β (op x y) (op x z) * β x z = β x (op y z) * β y z) ∧ ∀ x, β x x = 1

/-- The operation of the quandle `Q ×_β S`: `(x, a) * (y, b) = (x * y, β_{x,y}(b))`. -/
def ext {Q S : Type} (op : Q → Q → Q) (β : Q → Q → Equiv.Perm S) (p q : Q × S) : Q × S :=
  (op p.1 q.1, β p.1 q.1 q.2)

/-- `β` and `β'` are cohomologous. -/
def Cohomologous {Q S : Type} (op : Q → Q → Q) (β β' : Q → Q → Equiv.Perm S) : Prop :=
  ∃ γ : Q → Equiv.Perm S, ∀ x y, β' x y = γ (op x y) * β x y * (γ y)⁻¹

/-- The converse asked in Question 1: if `Q ×_β S ≅ Q ×_{β'} S` as quandles, then `β` and `β'`
are cohomologous. -/
theorem main :
    ∀ (Q S : Type) (op : Q → Q → Q), IsQuandle op →
      ∀ β β' : Q → Q → Equiv.Perm S, IsCocycle op β → IsCocycle op β' →
        (∃ φ : Q × S ≃ Q × S, ∀ p q, φ (ext op β p q) = ext op β' (φ p) (φ q)) →
          Cohomologous op β β' := by
  sorry

end OMA.S_mo_488236
