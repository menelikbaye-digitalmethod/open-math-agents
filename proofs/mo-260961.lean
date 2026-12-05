-- Credit: @zhibuzhibu
import OMAStatements.S_mo_260961

open scoped Manifold ContDiff

namespace OMA.Work

open OMA.S_mo_260961

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

theorem coeff_after_pullback
    (F : Diffeomorph 𝓘(ℝ, E n) 𝓘(ℝ, E n) M M ∞)
    (g : Tensor n M) {s : E n → M}
    (hs : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ s) :
    coeff (pb F g) s = coeff g (F ∘ s) := by
  funext x i j
  unfold coeff pb
  rw [mfderiv_comp x (F.mdifferentiable (by simp) (s x))
    (hs.mdifferentiable (by simp) x)]
  rfl

theorem regular_after_comp
    (F : Diffeomorph 𝓘(ℝ, E n) 𝓘(ℝ, E n) M M ∞)
    {s : E n → M} (hs : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ s)
    {x : E n} (hx : Function.Bijective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) s x)) :
    Function.Bijective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (F ∘ s) x) := by
  rw [mfderiv_comp x (F.mdifferentiable (by simp) (s x))
    (hs.mdifferentiable (by simp) x)]
  exact (F.mfderivToContinuousLinearEquiv (by simp) (s x)).bijective.comp hx

theorem positive_pullback_iff
    (F : Diffeomorph 𝓘(ℝ, E n) 𝓘(ℝ, E n) M M ∞)
    (g : Tensor n M) : positive g ↔ positive (pb F g) := by
  constructor
  · intro h s hs x hx
    rw [coeff_after_pullback F g hs]
    exact h (F ∘ s) (F.contMDiff.comp hs) x (regular_after_comp F hs hx)
  · intro h s hs x hx
    have hs' : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ (F.symm ∘ s) :=
      F.symm.contMDiff.comp hs
    have htest := h (F.symm ∘ s) hs' x (regular_after_comp F.symm hs hx)
    rw [coeff_after_pullback F g hs'] at htest
    have hcancel : (F : M → M) ∘ ((F.symm : M → M) ∘ s) = s :=
      funext fun y => F.apply_symm_apply (s y)
    rw [hcancel] at htest
    exact htest

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_mo_260961.main := by
  intro n M _ _ _ _ g _ _ F
  exact OMA.Work.positive_pullback_iff F g
