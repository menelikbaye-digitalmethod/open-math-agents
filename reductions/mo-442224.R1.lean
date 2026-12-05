import OMAStatements.S_mo_442224

namespace OMA.R_mo_442224_R1

open OMA.S_mo_442224
open Set

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ (a b : ℝ) (f p q : ℝ → ℝ), 0<a → 0<b → f 0=0 → f a=b → regular a f p → (∀ t ∈ Icc 0 a, 0≤f t) → (∀ t ∈ Ioo 0 a, HasDerivAt p (q t) t ∧ 0≤q t) → 2*(∫ t in (0:ℝ)..a, f t * Real.sqrt (1+(p t)^2)) ≤ b * Real.sqrt (a^2+b^2))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ (a : ℝ) (x y v w : ℝ → ℝ), 0<a → x 0=0 → y 0=0 → regular a x v → regular a y w → (∀ t ∈ Ioo 0 a, 0<x t ∧ 0≤y t ∧ 0≤v t ∧ y t*v t ≤ x t*w t) → 2*(∫ t in (0:ℝ)..a, y t * Real.sqrt ((v t)^2+(w t)^2)) ≤ y a * Real.sqrt ((x a)^2+(y a)^2))

theorem main : H1 → H2 → type_of% @OMA.S_mo_442224.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_442224_R1
