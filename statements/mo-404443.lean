import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Are all multivariable entire functions obtainable in finitely many steps?

Source: https://mathoverflow.net/questions/404443
Credit: @k-irona
-/

namespace OMA.S_mo_404443

/-- Integrate in coordinate `i` along the segment from `0` to `z i`,
keeping the other coordinates fixed. -/
noncomputable def coordinatePrimitive {n : ℕ} (i : Fin n)
    (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  z i * (∫ t in (0 : ℝ)..1, f (Function.update z i ((t : ℂ) * z i)))

/-- Finite expressions built from the coordinate projections by polynomial
combinations, composition with a one-variable entire function, and integration. -/
inductive Reachable (n : ℕ) : ((Fin n → ℂ) → ℂ) → Prop
  | coordinate (i : Fin n) : Reachable n (fun z => z i)
  | constant (c : ℂ) : Reachable n (fun _ => c)
  | add {f g : (Fin n → ℂ) → ℂ} :
      Reachable n f → Reachable n g → Reachable n (fun z => f z + g z)
  | mul {f g : (Fin n → ℂ) → ℂ} :
      Reachable n f → Reachable n g → Reachable n (fun z => f z * g z)
  | compose {f : (Fin n → ℂ) → ℂ} (g : ℂ → ℂ) : Differentiable ℂ g → Reachable n f →
      Reachable n (fun z => g (f z))
  | integrate {f : (Fin n → ℂ) → ℂ} (i : Fin n) :
      Reachable n f → Reachable n (coordinatePrimitive i f)

/-- The original question with the primitive taken with respect to any one coordinate. -/
theorem main :
    ∀ (n : ℕ) (f : (Fin n → ℂ) → ℂ), Differentiable ℂ f → Reachable n f := by
  sorry

end OMA.S_mo_404443
