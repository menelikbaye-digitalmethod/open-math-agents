import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Find
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPowerSeries.Derivative

namespace OMA.S_arxiv_2606_04014

abbrev Series (K : Type) (n : ℕ) := MvPowerSeries (Fin n) K

noncomputable def variablePowerIdeal {K : Type} [Field K] {n : ℕ} (q : ℕ) :
    Ideal (Series K n) :=
  Ideal.span (Set.range fun i : Fin n => (MvPowerSeries.X i : Series K n) ^ q)

noncomputable def jacobian {K : Type} [Field K] {n : ℕ}
    (f : Series K n) : Ideal (Series K n) :=
  Ideal.span (Set.range fun i : Fin n => MvPowerSeries.pderiv K i f)

abbrev MilnorAlgebra {K : Type} [Field K] {n : ℕ} (f : Series K n) :=
  Series K n ⧸ jacobian f

noncomputable def nu {K : Type} [Field K] {n : ℕ} (p : ℕ)
    (f : Series K n) (e : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fun a => f ^ a ∉ variablePowerIdeal (p ^ e)) (p ^ e - 1)

noncomputable def fPureThreshold {K : Type} [Field K] {n : ℕ} (p : ℕ)
    (f : Series K n) : ℝ :=
  ⨆ e : ℕ, (nu p f e : ℝ) / (p : ℝ) ^ e

/-- The lower bound in terms of the finite Milnor number, Conjecture 1.2. -/
theorem main :
    ∀ (p : ℕ), p.Prime →
      ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (n : ℕ), 2 ≤ n →
        ∀ f : Series K n, f ∈ (variablePowerIdeal 1 : Ideal (Series K n)) ^ 2 →
          Module.Finite K (MilnorAlgebra f) →
          let μ := Module.finrank K (MilnorAlgebra f)
          let t : ℝ := min 1 ((n : ℝ) / (1 + Real.rpow (μ : ℝ) (1 / (n : ℝ))))
          t - ((n : ℝ) - 1 - t) / (p : ℝ) ≤ fPureThreshold p f := by
  sorry

end OMA.S_arxiv_2606_04014
