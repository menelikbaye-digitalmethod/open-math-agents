import Mathlib

/-! # Definition for the Chern–Weil formula?
https://mathoverflow.net/questions/473509

Linear-map version of the trace and integration calculation. `L` contracts
with the Kähler form and `W` wedges with its (m-1)st power. `D` multiplies a
function by the volume form; `J` integrates a top form. `hK` is the Kähler
contraction identity. `hCW` selects the first Chern form representative.
-/
namespace OMA.S_mo_473509

open scoped BigOperators

theorem main : ∀ {X V T : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup T] [Module ℂ T] (m r : ℕ) (_ : 0 < m) (_ : r ≠ 0)
    (W : V →ₗ[ℂ] T) (L : V →ₗ[ℂ] (X → ℂ)) (D : (X → ℂ) →ₗ[ℂ] T)
    (J : T →ₗ[ℂ] ℂ) (_ : J (D 1) ≠ 0)
    (_ : ∀ a, W a = ((m-1).factorial : ℂ) • D (L a))
    (F : Matrix (Fin r) (Fin r) V) (c : V) (s : ℂ)
    (_ : c = (Complex.I / (2 * (Real.pi : ℂ))) • ∑ j, F j j)
    (_ : ∀ j k x, Complex.I * L (F j k) x = if j = k then s else 0),
    s = (2 * (Real.pi : ℂ)) / ((r : ℂ) * ((m-1).factorial : ℂ) * J (D 1)) * J (W c) := by sorry

end OMA.S_mo_473509
