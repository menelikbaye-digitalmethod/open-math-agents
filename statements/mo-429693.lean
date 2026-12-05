import Mathlib

/-! # On ellipticity and Fredholmness on smooth sections
Source: https://mathoverflow.net/questions/429693

A counterexample on the circle `ℝ/ℤ`, on the trivial real plane bundle. We
represent a smooth periodic scalar function by the sequence of all its
derivatives (including order zero), with the subspace topology from the product
of compact-open function spaces. This is the smooth Fréchet topology.
-/
namespace OMA.S_mo_429693
noncomputable section
abbrev Raw := ℕ → C(ℝ, ℝ)

def jets : Submodule ℝ Raw where
  carrier := {f | (∀ n, Function.Periodic (f n) 1) ∧ ∀ n x, HasDerivAt (f n) (f (n+1) x) x}
  zero_mem' := ⟨fun _ _ => rfl, fun _ x => hasDerivAt_const x 0⟩
  add_mem' := by
    rintro a b ⟨ap, ad⟩ ⟨bp, bd⟩
    exact ⟨fun n x => congrArg₂ (· + ·) (ap n x) (bp n x), fun n x => (ad n x).add (bd n x)⟩
  smul_mem' := by
    rintro c a ⟨ap, ad⟩
    exact ⟨fun n x => congrArg (c • ·) (ap n x), fun n x => (ad n x).const_smul c⟩
abbrev S := ↥jets

/-- Differentiation of periodic functions. -/
def D : S →L[ℝ] S where
  toFun f := ⟨fun n => f.val (n+1), fun n => f.property.1 (n+1), fun n => f.property.2 (n+1)⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
  cont := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro n
    exact (continuous_apply (n+1)).comp continuous_subtype_val

abbrev V := Fin 2 → S
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

/-- A first order system `I + A d/dx`. -/
def act (A : Mat) (f : V) (i : Fin 2) : S := f i + ∑ j, A i j • D (f j)

/-- There exists a genuinely first order system which is even a topological
linear isomorphism (hence Fredholm), but whose principal symbol at `dx` is singular. -/
theorem main : ∃ A : Mat, A ≠ 0 ∧ A.det = 0 ∧
    ∃ P : V ≃L[ℝ] V, ∀ f, P f = act A f := by sorry
end
end OMA.S_mo_429693
