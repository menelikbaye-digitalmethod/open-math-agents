import Mathlib

/-!
# Unitary equivalence of the bilateral shift and an irrational rotation

Source: https://mathoverflow.net/questions/129392
Credit: @zarnab222-dev

The source considers the bilateral shift U on l^2(ℤ) and the operator V of rotation by an irrational angle α
on L^2(T, μ), T the circle with its rotation-invariant Lebesgue measure, and asserts:
the spectrum of U is absolutely continuous while that of V is pure point, hence no unitary equivalence between
the two operators is possible.
This states that assertion. The circle is T = ℝ/ℤ (AddCircle 1) with its Haar probability measure, the
rotation by the irrational number α (the angle 2πα) is t ↦ t + α, V f = f ∘ (t ↦ t + α), and (U x)(n) = x(n - 1).
A unitary equivalence is a ℂ-linear isometric isomorphism W : l^2(ℤ) → L^2(T) with W ∘ U = V ∘ W.
-/

namespace OMA.S_mo_129392

open MeasureTheory

/-- The Hilbert space l^2(ℤ) of square-summable complex sequences. -/
abbrev L2Z : Type := lp (fun _ : ℤ => ℂ) 2

/-- The Hilbert space L^2(T) of the circle T = ℝ/ℤ with its Haar probability measure. -/
abbrev L2T : Type := Lp ℂ 2 (volume : Measure (AddCircle (1 : ℝ)))

/-- The bilateral shift (U x)(n) = x(n - 1) on l^2(ℤ). -/
noncomputable def U (x : L2Z) : L2Z :=
  ⟨fun n => x (n - 1), by
    have h := lp.memℓp x
    rw [memℓp_gen_iff (by norm_num)] at h
    exact (memℓp_gen_iff (by norm_num)).2 ((Equiv.subRight (1 : ℤ)).summable_iff.2 h)⟩

/-- The rotation operator (V f)(t) = f(t + α) on L^2(T). -/
noncomputable def V (α : ℝ) (f : L2T) : L2T :=
  Lp.compMeasurePreserving (fun t : AddCircle (1 : ℝ) => t + (α : AddCircle (1 : ℝ)))
    (measurePreserving_add_right volume (α : AddCircle (1 : ℝ))) f

theorem main : ∀ α : ℝ, Irrational α →
    ¬ ∃ W : L2Z ≃ₗᵢ[ℂ] L2T, ∀ x : L2Z, W (U x) = V α (W x) := by
  sorry

end OMA.S_mo_129392
