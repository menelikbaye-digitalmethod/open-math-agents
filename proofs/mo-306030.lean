import OMAStatements.S_mo_306030

open Filter Topology
open OMA.S_mo_306030

private theorem product_bound {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a * b| ≤ 1 := by
  rw [abs_mul]
  simpa using mul_le_mul ha hb (abs_nonneg b) (zero_le_one' ℝ)

private theorem energy_derivative_nonneg (s c u v : ℝ)
    (hs : |s| ≤ 1) (hc : |c| ≤ 1) (hcircle : s ^ 2 + c ^ 2 = 1) :
    0 ≤ (2 + 2 * c ^ 2 / 100) * u ^ 2
      + 2 * (-s - (1 + 1 / 10000) * c - s * c ^ 2) / 100 * u * v
      + ((s ^ 2 + c ^ 2) / 100 - 2 * (1 / 10000) * (1 - s * c / 100)) * v ^ 2 := by
  let k : ℝ := (-s - (1 + 1 / 10000) * c - s * c ^ 2) / 100
  have hsc := product_bound hs hc
  have hscc : |s * c ^ 2| ≤ 1 := by
    rw [pow_two, ← mul_assoc]
    exact product_bound hsc hc
  have hcoef : |(1 + 1 / 10000 : ℝ) * c| ≤ 1 + 1 / 10000 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 10000)]
    simpa using mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 1 + 1 / 10000)
  have hk : |k| ≤ 1 / 25 := by
    rw [show k = ((-s) + (-( (1 + 1 / 10000) * c)) + (-(s * c ^ 2))) / 100 by
      dsimp [k]; ring]
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 100)]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 100)).2
    calc
      _ ≤ |(-s) + (-((1 + 1 / 10000) * c))| + |-(s * c ^ 2)| := abs_add_le ..
      _ ≤ (|-s| + |-((1 + 1 / 10000) * c)|) + |-(s * c ^ 2)| :=
        add_le_add (abs_add_le ..) le_rfl
      _ ≤ _ := by simp only [abs_neg]; linarith
  have hk2 : k ^ 2 ≤ 1 / 625 := by
    rw [← sq_abs]
    nlinarith [mul_nonneg (abs_nonneg k) (sub_nonneg.mpr hk)]
  have hvgap : k ^ 2 ≤ 1 / 100 - 2 * (1 / 10000) * (1 - s * c / 100) := by
    linarith [(abs_le.mp hsc).1]
  have hv := mul_nonneg (sub_nonneg.mpr hvgap) (sq_nonneg v)
  have hu : 0 ≤ (1 + 2 * c ^ 2 / 100) * u ^ 2 := by positivity
  rw [hcircle]
  have hkform : 2 * (-s - (1 + 1 / 10000) * c - s * c ^ 2) / 100 = 2 * k := by
    dsimp [k]
    ring
  rw [hkform]
  change 0 ≤ (2 + 2 * c ^ 2 / 100) * u ^ 2 + 2 * k * u * v
    + (1 / 100 - 2 * (1 / 10000) * (1 - s * c / 100)) * v ^ 2
  nlinarith only [sq_nonneg (u + k * v), hv, hu]

/-- At `γ = 1/10000` and `ω = 1`, a quadratic function of the integrating-factor
coordinates is nondecreasing and is positive on the diagonal away from the origin. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306030.main) := by
  intro h
  obtain ⟨δ, hδ, ha⟩ := h (1 / 10000) 1 (by norm_num) (by norm_num)
  let r := δ / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrδ : |r| < δ := by rw [abs_of_pos hr]; dsimp [r]; linarith
  obtain ⟨x₁, x₂, hx₁, hx₂, hsol, _, hlim⟩ := ha r r hrδ hrδ
  let u : ℝ → ℝ := fun t => Real.exp (Real.sin t) * x₁ t
  let v : ℝ → ℝ := fun t => Real.exp (Real.sin t) * x₂ t
  let Q : ℝ → ℝ := fun t =>
    (1 - Real.sin t * Real.cos t / 100) * v t ^ 2 - u t ^ 2
      + (2 * Real.cos t / 100) * u t * v t
  have hdu (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt u (-u t + Real.cos t * v t) t := by
    have hx := (hsol t ht).1
    rw [one_mul] at hx
    convert ((Real.hasDerivAt_sin t).exp.mul hx) using 1 <;>
      first | rfl | (simp only [u, v]; ring)
  have hdv (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt v (-(1 / 10000) * v t + Real.cos t * u t) t := by
    have hx := (hsol t ht).2
    rw [one_mul] at hx
    convert ((Real.hasDerivAt_sin t).exp.mul hx) using 1 <;>
      first | rfl | (simp only [u, v]; ring)
  have hQ (t : ℝ) (ht : 0 ≤ t) : ∃ d, HasDerivAt Q d t ∧ 0 ≤ d := by
    let s := Real.sin t
    let c := Real.cos t
    refine ⟨(2 + 2 * c ^ 2 / 100) * u t ^ 2
      + 2 * (-s - (1 + 1 / 10000) * c - s * c ^ 2) / 100 * u t * v t
      + ((s ^ 2 + c ^ 2) / 100 - 2 * (1 / 10000) * (1 - s * c / 100)) * v t ^ 2,
      ?_, ?_⟩
    · have hs := Real.hasDerivAt_sin t
      have hc := Real.hasDerivAt_cos t
      have hfirst := ((hasDerivAt_const t (1 : ℝ)).sub ((hs.mul hc).div_const 100)).mul
        ((hdv t ht).pow 2)
      have hcross := (((hc.const_mul 2).div_const 100).mul (hdu t ht)).mul (hdv t ht)
      convert (hfirst.sub ((hdu t ht).pow 2)).add hcross using 1 <;>
        first | rfl | (simp only [s, c, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]; ring)
    · exact energy_derivative_nonneg s c (u t) (v t)
        (abs_le.mpr ⟨Real.neg_one_le_sin t, Real.sin_le_one t⟩)
        (abs_le.mpr ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩)
        (Real.sin_sq_add_cos_sq t)
  have hmono : MonotoneOn Q (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t ht => ((hQ t ht).choose_spec.1.continuousAt).continuousWithinAt
    · exact fun t ht => ((hQ t (interior_subset ht)).choose_spec.1.differentiableAt).differentiableWithinAt
    · intro t ht
      obtain ⟨d, hd, hd₀⟩ := hQ t (interior_subset ht)
      rw [hd.deriv]
      exact hd₀
  have hQ0 : 0 < Q 0 := by
    simp [Q, u, v, hx₁, hx₂]
    nlinarith [sq_pos_of_pos hr]
  have hupper (t : ℝ) : Q t ≤ 2 * v t ^ 2 := by
    let s := Real.sin t
    let c := Real.cos t
    have hs : |s| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_sin t, Real.sin_le_one t⟩
    have hc : |c| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩
    have hcl := abs_le.mp hc
    have hscl := (abs_le.mp (product_bound hs hc)).1
    have hc2 : c ^ 2 ≤ 1 := by
      have hc₀ : 0 ≤ c + 1 := by linarith [hcl.1]
      nlinarith [mul_nonneg (sub_nonneg.mpr hcl.2) hc₀]
    have hvgap : 0 ≤ 2 - (1 - s * c / 100) - (c / 100) ^ 2 := by
      nlinarith only [hscl, hc2]
    have hv := mul_nonneg hvgap (sq_nonneg (v t))
    change (1 - s * c / 100) * v t ^ 2 - u t ^ 2 + 2 * c / 100 * u t * v t ≤ _
    nlinarith only [sq_nonneg (u t - (c / 100) * v t), hv]
  have hvupper (t : ℝ) : v t ^ 2 ≤ (Real.exp 1) ^ 2 * x₂ t ^ 2 := by
    rw [show v t = Real.exp (Real.sin t) * x₂ t by rfl, mul_pow]
    gcongr
    exact Real.sin_le_one t
  have hlimit : Tendsto (fun t => (2 * (Real.exp 1) ^ 2) * x₂ t ^ 2) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (hlim.pow 2)
  refine (not_le_of_gt hQ0) (le_of_tendsto_of_tendsto tendsto_const_nhds hlimit ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have h₁ : Q 0 ≤ Q t := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have h₂ := hupper t
  have h₃ := hvupper t
  linarith
