import OMAStatements.S_mo_291820

open MeasureTheory Filter Topology Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291820.main) := by
  intro claim
  let d (e : ℝ) := 1+e^2
  let atom (e : ℝ) := -(d e/e)
  let mass (p x : ℝ) := ENNReal.ofReal p • Measure.dirac x
  let μ (e : ℝ) := mass (1/d e) 0 + mass (e^2/d e) (atom e)
  have pos (e : ℝ) : 0 < d e := by dsimp [d];positivity
  have it (p x : ℝ) (f : ℝ → ℝ) : Integrable f (mass p x) :=
    (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have integ (e : ℝ) (f : ℝ → ℝ) : Integrable f (μ e) := (it _ _ f).add_measure (it _ _ f)
  have eval (e : ℝ) (f : ℝ → ℝ) : ∫ x, f x ∂(μ e) = 1/d e*f 0 + e^2/d e*f (atom e) := by
    dsimp only [μ]
    rw [integral_add_measure (it _ _ f) (it _ _ f)]
    simp [mass,integral_smul_measure,smul_eq_mul,(pos e).le,
      ENNReal.toReal_ofReal (by positivity : 0≤e^2/d e)]
  have prob (e : ℝ) : IsProbabilityMeasure (μ e) := by
    constructor
    simp only [μ,mass,Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),← add_div,show 1+e^2=d e from rfl,div_self (pos e).ne',ENNReal.ofReal_one]
  have mom (e : ℝ) (he : 0<e) : ∫ x, x^2 ∂(μ e) = d e := by
    rw [eval];dsimp [atom];field_simp [he.ne',(pos e).ne'];ring
  have lim : Tendsto (fun e : ℝ => ∫ x, x^2 ∂(μ e)) (𝓝[>] 0) (𝓝 1) := by
    have cont : Continuous d := by dsimp [d];fun_prop
    have eq : (fun e : ℝ => ∫ x, x^2 ∂(μ e)) =ᶠ[𝓝[>] 0] d := by
      filter_upwards [self_mem_nhdsWithin] with e he
      exact mom e he
    apply (tendsto_congr' eq).mpr
    simpa [d] using (cont.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  have h := claim μ 1 (fun e he => ⟨prob e,integ _ _,integ _ _,by
    rw [eval];dsimp [atom];field_simp [he.ne',(pos e).ne'];ring⟩) lim zero_lt_one
  obtain ⟨e,hp,he⟩ := (h.and self_mem_nhdsWithin).exists
  have neg : atom e ≤ 0 := neg_nonpos.mpr (div_nonneg (pos e).le he.le)
  simp [μ,mass,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply,
    Set.indicator_of_notMem (show atom e ∉ Ioi 0 from not_lt.mpr neg),Set.indicator_of_notMem (show (0:ℝ) ∉ Ioi 0 from by simp)] at hp
