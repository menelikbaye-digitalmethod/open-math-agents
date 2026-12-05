import OMAStatements.S_mo_188326

open Set
open scoped BigOperators ContDiff Convex

noncomputable section

namespace OMA.S_mo_188326

private theorem boundaryExtreme {n : ℕ} {ρ : Point n → ℝ} (hρ : RegularDomain ρ)
    (i : Fin n) :
    ∃ x : Point n, ∃ s : ℝ, s * s = 1 ∧ ρ x = 0 ∧ 0 < s * x i ∧
      0 < s * partialDeriv ρ x i ∧ ∀ j, j ≠ i → partialDeriv ρ x j = 0 := by
  obtain ⟨hsmooth, ⟨u, hu⟩, hcompact, hregular⟩ := hρ
  let s : ℝ := if 0 ≤ u i then 1 else -1
  have hss : s * s = 1 := by
    dsimp [s]
    split_ifs <;> norm_num
  have hsu : 0 ≤ s * u i := by
    dsimp [s]
    split_ifs <;> linarith
  let D : Set (Point n) := {y | ρ y < 0}
  have hD : IsOpen D := isOpen_lt hsmooth.continuous continuous_const
  have push (y : Point n) (hy : y ∈ D) : ∃ z ∈ D, s * y i < s * z i := by
    let path : ℝ → Point n := fun t => y + t • (s • axis i)
    have hopen : IsOpen (path ⁻¹' D) :=
      hD.preimage (continuous_const.add (continuous_id.smul continuous_const))
    have hzero : (0 : ℝ) ∈ path ⁻¹' D := by simpa [path] using hy
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero
    have ht : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      linarith
    refine ⟨path (ε / 2), hball ht, ?_⟩
    change s * y i < s * (y i + (ε / 2) * (s * axis i i))
    rw [show axis i i = 1 by simp [axis]]
    nlinarith only [hss, hε, congrArg (fun r : ℝ => r * (ε / 2)) hss]
  obtain ⟨x, hx, hmax⟩ := hcompact.exists_isMaxOn ⟨u, subset_closure hu⟩
    (f := fun y : Point n => s * y i) (continuous_const.mul (continuous_apply i)).continuousOn
  obtain ⟨z, hz, hsz⟩ := push u hu
  have hxpos : 0 < s * x i := hsu.trans_lt (hsz.trans_le (hmax (subset_closure hz)))
  have houtside (y : Point n) (hy : s * x i ≤ s * y i) : 0 ≤ ρ y := by
    by_contra! hyneg
    obtain ⟨w, hw, hyw⟩ := push y hyneg
    exact (not_lt_of_ge (hmax (subset_closure hw))) (hy.trans_lt hyw)
  have hxzero : ρ x = 0 := le_antisymm
    (closure_minimal (fun _ hy => le_of_lt hy) (isClosed_le hsmooth.continuous continuous_const) hx)
    (houtside x le_rfl)
  let halfspace : Set (Point n) := {y | s * x i ≤ s * y i}
  have hmin : IsMinOn ρ halfspace x :=
    fun y hy => hxzero.symm ▸ houtside y hy
  have hdiff := (hsmooth.differentiable (by simp)).differentiableAt (x := x)
  have derivNonneg (v : Point n) (hv : 0 ≤ s * v i) : 0 ≤ fderiv ℝ ρ x v := by
    apply hmin.localize.hasFDerivWithinAt_nonneg hdiff.hasFDerivAt.hasFDerivWithinAt
    apply mem_posTangentConeAt_of_segment_subset
    rw [segment_subset_iff]
    intro a b _ hb hab
    change s * x i ≤ s * (a * x i + b * (x i + v i))
    have h := mul_nonneg hb hv
    nlinarith only [h, congrArg (fun r : ℝ => r * (s * x i)) hab]
  have htrans (j : Fin n) (hj : j ≠ i) : partialDeriv ρ x j = 0 := by
    have hv : axis j i = 0 := by simp [axis, Pi.single_eq_of_ne (Ne.symm hj)]
    apply le_antisymm _ (derivNonneg (axis j) (by simp [hv]))
    simpa [partialDeriv] using derivNonneg (-axis j) (by simp [hv])
  have hax : 0 ≤ s * partialDeriv ρ x i := by
    simpa [partialDeriv, smul_eq_mul] using
      derivNonneg (s • axis i) (by simp [axis, smul_eq_mul, hss])
  have haxne : partialDeriv ρ x i ≠ 0 := by
    intro hzero
    apply hregular x hxzero
    ext v
    have hdecomp : ∑ j : Fin n, v j • axis j = v := by
      funext k
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp [axis]
      · intro j _ hj
        simp [axis, Pi.single_eq_of_ne (Ne.symm hj)]
      · simp
    have hcoord (j : Fin n) : partialDeriv ρ x j = 0 := by
      by_cases hj : j = i
      · simpa [hj] using hzero
      · exact htrans j hj
    conv_lhs => rw [← hdecomp]
    unfold partialDeriv at hcoord
    simp [hcoord]
  have hsne : s ≠ 0 := by
    intro h
    simp [h] at hss
  exact ⟨x, s, hss, hxzero, hxpos, lt_of_le_of_ne hax (Ne.symm (mul_ne_zero hsne haxne)),
    htrans⟩

private def counterexample (x : Point 2) : ℝ := x 0 ^ 2 - x 1 ^ 4

private theorem smoothCounterexample : ContDiff ℝ ∞ counterexample := by
  unfold counterexample
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff.pow 2).sub
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff.pow 4)

private theorem counterexamplePartials (x : Point 2) :
    partialDeriv counterexample x 0 = 2 * x 0 ∧
    partialDeriv counterexample x 1 = -4 * x 1 ^ 3 := by
  have h0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt (x := x)
  have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt (x := x)
  have h := (h0.pow 2).sub (h1.pow 4)
  change HasFDerivAt counterexample _ x at h
  constructor <;> simp [partialDeriv, h.fderiv, axis, smul_eq_mul]

private theorem counterexampleNormalSigns {ρ : Point 2 → ℝ} (hρ : RegularDomain ρ) :
    (∃ x, ρ x = 0 ∧ 0 < normalDerivative counterexample ρ x) ∧
    (∃ x, ρ x = 0 ∧ normalDerivative counterexample ρ x < 0) := by
  constructor
  · obtain ⟨x, s, hss, hx, hxs, hrs, htrans⟩ := boundaryExtreme hρ 0
    refine ⟨x, hx, ?_⟩
    rw [normalDerivative, Fin.sum_univ_two, (counterexamplePartials x).1, htrans 1 (by decide),
      mul_zero, add_zero]
    have hp := mul_pos hxs hrs
    have heq : (s * x 0) * (s * partialDeriv ρ x 0) = x 0 * partialDeriv ρ x 0 := by
      linear_combination x 0 * partialDeriv ρ x 0 * hss
    rw [heq] at hp
    linarith
  · obtain ⟨x, s, hss, hx, hxs, hrs, htrans⟩ := boundaryExtreme hρ 1
    refine ⟨x, hx, ?_⟩
    rw [normalDerivative, Fin.sum_univ_two, (counterexamplePartials x).2, htrans 0 (by decide),
      mul_zero, zero_add]
    have hp := mul_pos hxs hrs
    have heq : (s * x 1) * (s * partialDeriv ρ x 1) = x 1 * partialDeriv ρ x 1 := by
      linear_combination x 1 * partialDeriv ρ x 1 * hss
    rw [heq] at hp
    have hxne : x 1 ≠ 0 := by
      intro h
      simp [h] at hxs
    have hpos := mul_pos (sq_pos_of_ne_zero hxne) hp
    nlinarith only [hpos]

private theorem counterexampleNoMetric : ¬ HarmonicMetric counterexample := by
  rintro ⟨A, hA, hpos, -, hdiv⟩
  have h0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt
    (x := (0 : Point 2))
  have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt
    (x := (0 : Point 2))
  have flux (i : Fin 2) :
      (fun y : Point 2 => ∑ j, A y i j * partialDeriv counterexample y j) =
      (fun y => A y i 0 * (2 * y 0) + A y i 1 * (-4 * y 1 ^ 3)) := by
    funext y
    rw [Fin.sum_univ_two, (counterexamplePartials y).1, (counterexamplePartials y).2]
  have hflux (i : Fin 2) :
      partialDeriv (fun y => ∑ j, A y i j * partialDeriv counterexample y j) 0 i =
        A 0 i 0 * (2 * axis i 0) := by
    let dA (j : Fin 2) :=
      ((hA i j).differentiable (by simp)).differentiableAt (x := (0 : Point 2))
    have hd := (dA 0).hasFDerivAt.mul (h0.const_mul 2) |>.add
      ((dA 1).hasFDerivAt.mul ((h1.pow 3).const_mul (-4)))
    change HasFDerivAt (fun y : Point 2 => A y i 0 * (2 * y 0) +
      A y i 1 * (-4 * y 1 ^ 3)) _ 0 at hd
    rw [flux, partialDeriv, hd.fderiv]
    simp
  have h := hdiv (0 : Point 2)
  rw [Fin.sum_univ_two, hflux, hflux] at h
  have hdiag : 0 < A 0 0 0 := (hpos 0).diag_pos
  have he0 : axis (0 : Fin 2) 0 = 1 := by simp [axis]
  have he1 : axis (1 : Fin 2) 0 = 0 := by simp [axis]
  rw [he0, he1] at h
  linarith

end OMA.S_mo_188326

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_188326.main) := by
  intro h
  exact OMA.S_mo_188326.counterexampleNoMetric
    (h 2 (by decide) OMA.S_mo_188326.counterexample OMA.S_mo_188326.smoothCounterexample
      (fun _ hρ => OMA.S_mo_188326.counterexampleNormalSigns hρ))

end
