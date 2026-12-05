import OMAStatements.S_mo_141051

open OMA.S_mo_141051 MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_141051.main := by
  intro p _ α β S _ _ hS μ hμ hLaw i j
  letI : IsProbabilityMeasure μ := hμ
  let c : Fin 2 → Fin p := ![i, j]
  let T : Mat 2 := !![0, 1/2; 1/2, 0]
  have hT : T.IsSymm := by
    ext u v
    fin_cases u <;> fin_cases v <;> rfl
  let Y : PD p → ℝ := fun A => A.val i j
  have hp : probe c T = Y := by
    funext A
    have hs : A.val j i = A.val i j := by simpa using A.property.isHermitian.apply i j
    simp [probe, trace, Fin.sum_univ_two, mul_apply, submatrix, c, T, Y, hs]
    <;> ring
  obtain ⟨hi, he⟩ := hLaw 2 c T hT
  rw [hp] at hi he
  let a := β * S i j
  let b := β ^ 2 * ((S i j) ^ 2 - S i i * S j j) / 4
  let D : ℝ → ℝ := fun t => 1 - a * t + b * t ^ 2
  have hs : S j i = S i j := by simpa using hS.isHermitian.apply i j
  have hdet (t : ℝ) : (1 - (β * t) • (S.submatrix c c * T)).det = D t := by
    simp [det_fin_two, mul_apply, Fin.sum_univ_two, submatrix, c, T, a, b, D, hs]
    <;> ring
  simp_rw [hdet] at he
  have dD (x : ℝ) : HasDerivAt D (-a + 2 * b * x) x := by
    change HasDerivAt (fun t : ℝ => 1 - a * t + b * t ^ 2) (-a + 2 * b * x) x
    apply (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul a)).add
      (((hasDerivAt_id x).pow 2).const_mul b)).congr_deriv
    simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have dlog (x : ℝ) (hx : D x ≠ 0) :
      HasDerivAt (fun t => -α * Real.log (D t)) (-α * ((-a + 2 * b * x) / D x)) x :=
    ((dD x).log hx).const_mul _
  have h0 : D 0 = 1 := by simp [D]
  have h_nz : ∀ᶠ x in 𝓝 0, D x ≠ 0 :=
    (dD 0).continuousAt.eventually_ne (by simp [h0])
  have hfirst : deriv (cgf Y μ) 0 = α * a := by
    rw [he.deriv_eq, (dlog _ (by simp [h0])).deriv, h0]
    ring
  have hder : deriv (cgf Y μ) =ᶠ[𝓝 0] fun x => -α * ((-a + 2 * b * x) / D x) := by
    filter_upwards [he.deriv, h_nz] with x h hx
    exact h.trans (dlog x hx).deriv
  have dnum : HasDerivAt (fun x : ℝ => -a + 2*b*x) (2*b) 0 := by
    apply ((hasDerivAt_const (0 : ℝ) (-a)).add ((hasDerivAt_id (0 : ℝ)).const_mul (2*b))).congr_deriv
    ring
  have hsecond : iteratedDeriv 2 (cgf Y μ) 0 = α * (a^2 - 2*b) := by
    rw [show 2 = 1+1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, hder.deriv_eq]
    apply HasDerivAt.deriv
    apply ((dnum.div (dD 0) (by simp [h0])).const_mul (-α)).congr_deriv
    rw [h0]
    ring
  have hmean := deriv_cgf_zero hi
  try simp at hmean
  constructor
  · change (∫ ω, Y ω ∂μ) = _
    rw [← hmean, hfirst]
    dsimp [a]
    ring
  · have hv := iteratedDeriv_two_cgf_eq_integral hi
    rw [hmean] at hv
    have hm : Measurable Y :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_subtype_coe)
    rw [variance_eq_integral hm.aemeasurable]
    change (∫ ω, (Y ω - ∫ u, Y u ∂μ) ^ 2 ∂μ) = _
    try simp at hv
    rw [← hv, hsecond]
    dsimp [a, b]
    ring
