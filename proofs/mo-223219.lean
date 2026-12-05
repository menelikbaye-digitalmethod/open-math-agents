import OMAStatements.S_mo_223219
import Mathlib

/-!
Counterexample: `J t = t • 1`. A nonzero multiple of the identity is Fredholm, while the zero
operator is not (its kernel is all of `ℓ²`), so the essential spectrum of `c • 1` is `{c}`. Hence
`a t = b t = t`, the right-hand side is `[0, 1]`, but the integral is again a multiple of the
identity and its essential spectrum has at most one point.
-/

namespace MO223219

open OMA.S_mo_223219

theorem not_finiteDimensional_H : ¬ FiniteDimensional ℂ H := by
  intro h
  have hli : LinearIndependent ℂ (fun n : ℕ => (lp.single 2 n (1 : ℂ) : H)) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have h1 := congrArg (fun f : H => f i) hg
    simp only [lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply, lp.single_apply,
      smul_eq_mul, lp.coeFn_zero, Pi.zero_apply] at h1
    rw [Finset.sum_eq_single i] at h1
    · simpa using h1
    · intro j _ hji
      simp [Pi.single_eq_of_ne (Ne.symm hji)]
    · intro hni
      exact absurd hi hni
  have := hli.finite_of_isNoetherian
  exact not_finite ℕ

theorem fredholm_smul_one (c : ℂ) (hc : c ≠ 0) : IsFredholm (c • (1 : H →L[ℂ] H)) := by
  have hker : LinearMap.ker ((c • (1 : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have hx' : c • x = 0 := hx
    exact (smul_eq_zero.mp hx').resolve_left hc
  have hsurj : ∀ y : H, ∃ x : H, (c • (1 : H →L[ℂ] H)) x = y := by
    intro y
    refine ⟨c⁻¹ • y, ?_⟩
    show c • (c⁻¹ • y) = y
    rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hrange : LinearMap.range ((c • (1 : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  refine ⟨?_, ?_, ?_⟩
  · rw [hker]
    infer_instance
  · have hr : Set.range (c • (1 : H →L[ℂ] H)) = Set.univ := Set.range_eq_univ.mpr hsurj
    rw [hr]
    exact isClosed_univ
  · have : Subsingleton (H ⧸ LinearMap.range ((c • (1 : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H)) :=
      Submodule.Quotient.subsingleton_iff.mpr hrange
    infer_instance

theorem eq_of_mem_ess {z : ℂ} {r : ℝ} (h : r ∈ essSpectrum (z • (1 : H →L[ℂ] H))) :
    z = (r : ℂ) := by
  by_contra hne
  have h' : ¬ IsFredholm (z • (1 : H →L[ℂ] H) - (r : ℂ) • (1 : H →L[ℂ] H)) := h
  rw [← sub_smul] at h'
  exact h' (fredholm_smul_one _ (sub_ne_zero.mpr hne))

theorem ess_real (s : ℝ) : essSpectrum (((s : ℂ)) • (1 : H →L[ℂ] H)) = Set.Icc s s := by
  rw [Set.Icc_self]
  ext r
  rw [Set.mem_singleton_iff]
  constructor
  · intro h
    have h1 := eq_of_mem_ess h
    exact_mod_cast h1.symm
  · rintro rfl
    intro hF
    rw [sub_self] at hF
    obtain ⟨hk, -, -⟩ := hF
    apply not_finiteDimensional_H
    have hker : LinearMap.ker ((0 : H →L[ℂ] H) : H →ₗ[ℂ] H) = ⊤ := by
      ext x
      simp
    rw [hker] at hk
    have := hk
    exact (Submodule.topEquiv : (⊤ : Submodule ℂ H) ≃ₗ[ℂ] H).finiteDimensional

end MO223219

open OMA.S_mo_223219 in
theorem OMA.solution : type_of% @OMA.S_mo_223219.main := by
  intro hall
  have key := hall (fun t => ((t : ℂ)) • (1 : H →L[ℂ] H)) id id
    (Complex.continuous_ofReal.smul continuous_const)
    (fun t _ => IsSelfAdjoint.smul (Complex.conj_ofReal t) (IsSelfAdjoint.one _))
    (fun t _ => ⟨le_refl _, MO223219.ess_real t⟩)
    (by rw [Set.image_id]; exact bddBelow_Icc)
    (by rw [Set.image_id]; exact bddAbove_Icc)
  rw [Set.image_id, csInf_Icc zero_le_one, csSup_Icc zero_le_one,
    intervalIntegral.integral_smul_const] at key
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  rw [← key] at h0 h1
  have e0 := MO223219.eq_of_mem_ess h0
  have e1 := MO223219.eq_of_mem_ess h1
  rw [e0] at e1
  norm_num at e1
