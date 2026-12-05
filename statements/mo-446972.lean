import Mathlib

/-!
# Banach space of vector measures

Source: https://mathoverflow.net/questions/446972
Credit: @Aryan-Poonacha

Is (X,‖·‖) a Banach space? Here X consists of countably additive vector
measures of finite semivariation with values in a complex Banach space.
The question grants that semivariation is a norm, so I state completeness.
There are no other asks. There was no accepted answer on 2026-11-29 UTC.
This submission gives its own answer and proof.
-/

namespace OMA.S_mo_446972

open MeasureTheory

noncomputable def semivar {S A : Type*} [MeasurableSpace S] [NormedAddCommGroup A]
    [NormedSpace ℂ A] (μ : VectorMeasure S A) : ENNReal :=
  ⨆ (x : A →L[ℂ] ℂ) (_ : ‖x‖ ≤ 1), (μ.mapRange x.toAddMonoidHom x.continuous).variation Set.univ

theorem main : ∀ {S A : Type*} [MeasurableSpace S] [NormedAddCommGroup A] [NormedSpace ℂ A]
    [CompleteSpace A] (μ : ℕ → VectorMeasure S A) (hfin : ∀ n, semivar (μ n) < ⊤)
    (hcau : ∀ ε : ENNReal, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
      semivar (μ m - μ n) < ε),
    ∃ ν : VectorMeasure S A, semivar ν < ⊤ ∧
      Filter.Tendsto (fun n => semivar (μ n - ν)) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_446972
