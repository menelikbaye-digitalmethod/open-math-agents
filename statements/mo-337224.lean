import Mathlib

/-! # Branching rules for E6 into SU(3)^3
Source: https://mathoverflow.net/questions/337224 -/

namespace OMA.S_mo_337224
abbrev SU := ↥(Matrix.specialUnitaryGroup (Fin 3) ℂ)
abbrev H := SU × SU × SU
abbrev M := Matrix (Fin 3) (Fin 3) ℂ
abbrev T := (Fin 3 × Fin 3 × Fin 3) → ℂ

def sl : Submodule ℂ M where
  carrier := {X | X.trace = 0}
  zero_mem' := by simp
  add_mem' := by intro X Y hX hY; change X.trace = 0 at hX; change Y.trace = 0 at hY; simp [Matrix.trace_add, hX, hY]
  smul_mem' := by intro c X hX; change X.trace = 0 at hX; simp [Matrix.trace_smul, hX]
abbrev W := sl × sl × sl × T × T

def bar (A : M) : M := A.map (starRingEnd ℂ)
def twist (b : Bool) (A : M) : M := if b then bar A else A

def adj (g : SU) (X : sl) : sl :=
  ⟨g.val * X.val * (g⁻¹ : SU).val, by
    have h : (g⁻¹ : SU).val * g.val = 1 := congrArg Subtype.val (inv_mul_cancel g)
    change (g.val * X.val * (g⁻¹ : SU).val).trace = 0
    rw [Matrix.trace_mul_comm, ← mul_assoc, h, one_mul]
    exact X.property⟩

def ten (A B C : M) (x : T) : T := fun i =>
  ∑ j : Fin 3 × Fin 3 × Fin 3, A i.1 j.1 * B i.2.1 j.2.1 * C i.2.2 j.2.2 * x j

/-- On the two 27-dimensional summands use conjugate tensor products;
`false` labels case A, and `true` labels case B. -/
def branching (b : Bool) (g : H) (w : W) : W :=
  (adj g.1 w.1, adj g.2.1 w.2.1, adj g.2.2 w.2.2.1,
    ten g.1.val (twist b g.2.1.val) (twist b g.2.2.val) w.2.2.2.1,
    ten (bar g.1.val) (twist (!b) g.2.1.val) (twist (!b) g.2.2.val) w.2.2.2.2)

/-- The two formulas differ only by a change of coordinates on the subgroup.
The assertion is uniform in the ambient group and representation, in particular
for the adjoint representation of E6. The parametrization is allowed to have
kernel, as is appropriate for the central quotient of SU(3)^3. -/
theorem main :
    ∃ a : H ≃* H,
      (∀ g : H, (a g).1 = g.1 ∧ (a g).2.1.val = bar g.2.1.val ∧
        (a g).2.2.val = bar g.2.2.val) ∧
      (∀ (G : Type) [Group G] (i : H →* G), (i.comp a.toMonoidHom).range = i.range) ∧
      (∀ (G V : Type) [Group G] [AddCommGroup V] [Module ℂ V]
        (i : H →* G) (ρ : Representation ℂ G V),
        (∃ e : V ≃ₗ[ℂ] W, ∀ g v, e (ρ (i g) v) = branching false g (e v)) ↔
        (∃ e : V ≃ₗ[ℂ] W, ∀ g v, e (ρ (i (a g)) v) = branching true g (e v))) := by sorry
end OMA.S_mo_337224
