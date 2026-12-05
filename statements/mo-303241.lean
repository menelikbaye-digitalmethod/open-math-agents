import Mathlib

namespace OMA.S_mo_303241

abbrev V : Type := Fin 3 → ℝ

def alpha (x v : V) : ℝ :=
  v (2 : Fin 3) - x (1 : Fin 3) * v (0 : Fin 3)

def omega (x v : V) : ℝ :=
  x (2 : Fin 3) * v (0 : Fin 3)

def Omega (x u v : V) : ℝ :=
  u (2 : Fin 3) * v (0 : Fin 3) - v (2 : Fin 3) * u (0 : Fin 3)

theorem main :
    (∀ x : V, ∀ u v : V,
      alpha x u = 0 → alpha x v = 0 → Omega x u v = 0) ∧
    (∀ (U : Set V), IsOpen U →
      ∀ f : V → ℝ,
        ContDiffOn ℝ 2 f U →
        (∀ x ∈ U, ∀ v : V,
          alpha x v = 0 →
          fderiv ℝ f x v + omega x v * f x = 0) →
        ∀ x ∈ U, f x = 0) := by
  sorry

end OMA.S_mo_303241
