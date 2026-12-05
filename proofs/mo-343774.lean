-- Credit: @zhibuzhibu
import OMAStatements.S_mo_343774

namespace OMA.Work

open Complex

lemma bounded_of_periods {g : ℂ → ℂ} (hc : Continuous g)
    (h₂ : Function.Periodic g 2) (hI : Function.Periodic g I) :
    Bornology.IsBounded (Set.range g) := by
  let K := Complex.reProdIm (Set.Icc (0 : ℝ) 2) (Set.Icc (0 : ℝ) 1)
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hsub : Set.range g ⊆ g '' K := by
    rintro _ ⟨z, rfl⟩
    let m : ℤ := ⌊z.re / 2⌋
    let n : ℤ := ⌊z.im⌋
    let u : ℂ := z - (m : ℂ) * 2 - (n : ℂ) * I
    have hre : u.re = z.re - (m : ℝ) * 2 := by
      simp [u, Complex.mul_re]
    have him : u.im = z.im - (n : ℝ) := by
      simp [u, Complex.mul_im]
    have hu : u ∈ K := by
      change u.re ∈ Set.Icc 0 2 ∧ u.im ∈ Set.Icc 0 1
      rw [hre, him]
      constructor
      · exact ⟨Int.sub_floor_div_mul_nonneg z.re (by norm_num),
          (Int.sub_floor_div_mul_lt z.re (by norm_num)).le⟩
      · exact ⟨Int.fract_nonneg z.im, (Int.fract_lt_one z.im).le⟩
    refine ⟨u, hu, ?_⟩
    dsimp [u]
    rw [hI.sub_int_mul_eq n, h₂.sub_int_mul_eq m]
  exact (hK.image hc).isBounded.subset hsub

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_mo_343774.main := by
  rintro ⟨f, hf, h₁, hI, h₀⟩
  let g : ℂ → ℂ := fun z => f (z, 0)
  have hg : Differentiable ℂ g :=
    hf.comp (differentiable_id.prodMk (differentiable_const (0 : ℂ)))
  have ha : Function.Antiperiodic g 1 := fun z => h₁ z 0
  have hp : Function.Periodic g 2 := by
    simpa using ha.periodic_two_mul
  have hq : Function.Periodic g Complex.I := fun z => hI z 0
  have hb := OMA.Work.bounded_of_periods hg.continuous hp hq
  have he : g 1 = g 0 := hg.apply_eq_apply_of_bounded hb 1 0
  have hz : g 0 = 1 := h₀
  have hc := ha.eq
  rw [he, hz] at hc
  norm_num at hc
