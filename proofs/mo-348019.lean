import OMAStatements.S_mo_348019
import Mathlib

open Set OMA.S_mo_348019
open scoped InnerProductSpace

private lemma ext_gram {d m : ℕ} (v : Fin m → Space d) (σ : Equiv.Perm (Fin m))
    (hσ : ∀ i j, ⟪v (σ i), v (σ j)⟫_ℝ = ⟪v i, v j⟫_ℝ) :
    ∃ T : Space d ≃ₗᵢ[ℝ] Space d, ∀ i, T (v i) = v (σ i) := by
  let A := Fintype.linearCombination ℝ v
  let B := Fintype.linearCombination ℝ fun i => v (σ i)
  have hn (a : Fin m → ℝ) : ‖B a‖ = ‖A a‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    simp only [← real_inner_self_eq_norm_sq, A, B, Fintype.linearCombination_apply, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, hσ]
  have hk : A.ker ≤ B.ker := fun a ha => LinearMap.mem_ker.2 (norm_eq_zero.1 (by rw [hn, LinearMap.mem_ker.1 ha, norm_zero]))
  let L : A.range →ₗ[ℝ] Space d := (A.ker.liftQ B hk).comp A.quotKerEquivRange.symm.toLinearMap
  have hL (a : Fin m → ℝ) : L (A.rangeRestrict a) = B a := by
    change A.ker.liftQ B hk (A.quotKerEquivRange.symm ⟨A a, _⟩) = B a
    rw [LinearMap.quotKerEquivRange_symm_apply_image]; rfl
  let I : A.range →ₗᵢ[ℝ] Space d :=
    { toLinearMap := L
      norm_map' := by rintro ⟨_, a, rfl⟩; change ‖L (A.rangeRestrict a)‖ = ‖A a‖; rw [hL, hn] }
  let T := LinearIsometryEquiv.ofSurjective I.extend
    (LinearMap.surjective_of_injective (f := I.extend.toLinearMap) I.extend.injective)
  refine ⟨T, fun i => ?_⟩
  let a : Fin m → ℝ := Pi.single i 1
  have hA : A a = v i := by simp [A, a]
  exact calc
    T (v i) = I.extend (A a) := by rw [hA]; rfl
    _ = I (A.rangeRestrict a) := I.extend_apply (A.rangeRestrict a)
    _ = B a := hL a
    _ = v (σ i) := by simp [B, a]

theorem OMA.solution : type_of% @OMA.S_mo_348019.main := by
  classical
  intro d m v hv
  refine ⟨fun T => ⟨fun hT => ?_, fun ⟨σ, hσ⟩ => ?_⟩, fun σ => ⟨ext_gram v σ, fun ⟨T, hT⟩ i j => ?_⟩, fun T U h x hx => ?_⟩
  · choose f hf using fun i : Fin m => mem_range.1 (by rw [← hT]; exact ⟨v i, mem_range_self i, rfl⟩)
    have fi : Function.Injective f := fun i j hij => hv (T.injective ((hf i).symm.trans ((congrArg v hij).trans (hf j))))
    exact ⟨Equiv.ofBijective f ⟨fi, Finite.surjective_of_injective fi⟩, fun i => (hf i).symm⟩
  · ext x; constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨σ i, (hσ i).symm⟩
    · rintro ⟨j, rfl⟩; exact ⟨v (σ.symm j), mem_range_self _, by simp [hσ]⟩
  · rw [← hT, ← hT]; exact T.inner_map_map _ _
  · let D : Space d →ₗ[ℝ] Space d := T.toLinearEquiv.toLinearMap - U.toLinearEquiv.toLinearMap
    have hs : Submodule.span ℝ (range v) ≤ D.ker := Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact LinearMap.mem_ker.2 (sub_eq_zero.2 (h i)))
    exact sub_eq_zero.1 (LinearMap.mem_ker.1 (hs hx))
