import Mathlib

/-! # Differential graded modules and the Serre-Swan theorem
https://mathoverflow.net/questions/454926

The proposed universal correspondence is false already over a point. For the
real de Rham DGA of a point, a DG module is a real cochain complex, whereas the
module of forms with coefficients in a finite rank flat bundle is the fiber
concentrated in degree zero. -/
namespace OMA.S_mo_454926
open CategoryTheory

theorem main : ¬ (∀ C : HomologicalComplex (ModuleCat ℝ) (ComplexShape.up ℤ),
    ∃ n : ℕ, Nonempty (HomotopyEquiv C
      ((HomologicalComplex.single (ModuleCat ℝ) (ComplexShape.up ℤ) 0).obj
        (ModuleCat.of ℝ (Fin n → ℝ))))) := by
  sorry
end OMA.S_mo_454926
