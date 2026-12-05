import OMAStatements.S_mo_38821

open MeasureTheory ProbabilityTheory Real Set OMA.S_mo_38821
open scoped ENNReal

namespace MixedWaitingTime

private theorem positive_mass {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫⁻ x : ℝ in Ioi 0, gammaPDF a r x) = 1 := by
  have hzero : (∫⁻ x : ℝ in Iio 0, gammaPDF a r x) = 0 :=
    lintegral_gammaPDF_of_nonpos (le_refl 0)
  have htotal := lintegral_add_compl (μ := (volume : Measure ℝ))
    (gammaPDF a r) (A := Iio (0 : ℝ)) measurableSet_Iio
  rw [hzero, zero_add, compl_Iio, lintegral_gammaPDF_eq_one ha hr] at htotal
  simpa [Measure.restrict_congr_set Ioi_ae_eq_Ici] using htotal

private theorem density_measurable (k r : ℝ) (n : ℕ) : Measurable (rateDensity k r n) := by
  unfold rateDensity
  fun_prop

private theorem factor {k r y x : ℝ} {n : ℕ} (hk : 0 < k) (hr : 0 < r)
    (hn : k < (n : ℝ)) (hx : 0 < x) (hy : 0 < y) :
    rateDensity k r n y * gammaPDF (n : ℝ) (r + y) x =
      gammaPDF k r x * gammaPDF ((n : ℝ) - k) x y := by
  have hn' : 0 < (n : ℝ) := hk.trans hn
  have hb := Real.Gamma_pos_of_pos (sub_pos.mpr hn)
  have ha := Real.Gamma_pos_of_pos hk
  have hN := Real.Gamma_pos_of_pos hn'
  have hpow := Real.rpow_pos_of_pos (add_pos hr hy) (n : ℝ)
  have hw : 0 ≤ r ^ k * Gamma (n : ℝ) / (Gamma k * Gamma ((n : ℝ) - k)) *
      y ^ ((n : ℝ) - k - 1) / (r + y) ^ (n : ℝ) := by positivity
  rw [rateDensity, gammaPDF_of_nonneg hx.le, gammaPDF_of_nonneg hx.le, gammaPDF_of_nonneg hy.le,
    ← ENNReal.ofReal_mul hw, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hxp : x ^ ((n : ℝ) - 1) = x ^ (k - 1) * x ^ ((n : ℝ) - k) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  rw [hxp, show -((r + y) * x) = -(r * x) + -(x * y) by ring, Real.exp_add]
  field_simp
  <;> ring

private theorem pdf_measurable (a r : ℝ) : Measurable (gammaPDF a r) :=
  (measurable_gammaPDFReal a r).ennreal_ofReal

private theorem marginal {k r : ℝ} {n : ℕ} (hk : 0 < k) (hr : 0 < r)
    (hn : k < (n : ℝ)) (x : ℝ) (hx : 0 < x) :
    (∫⁻ y : ℝ in Ioi 0, rateDensity k r n y * gammaPDF (n : ℝ) (r + y) x) =
      gammaPDF k r x := by
  calc
    _ = ∫⁻ y : ℝ in Ioi 0, gammaPDF k r x * gammaPDF ((n : ℝ) - k) x y :=
      setLIntegral_congr_fun measurableSet_Ioi fun _ hy => factor hk hr hn hx hy
    _ = _ := by
      rw [lintegral_const_mul _ (pdf_measurable _ _), positive_mass (sub_pos.mpr hn) hx,
        mul_one]

private theorem joint_measurable (k r : ℝ) (n : ℕ) :
    Measurable (fun z : ℝ × ℝ => rateDensity k r n z.1 * gammaPDF (n : ℝ) (r + z.1) z.2) := by
  apply Measurable.mul ((density_measurable _ _ _).comp measurable_fst)
  unfold gammaPDF gammaPDFReal
  apply Measurable.ennreal_ofReal
  apply Measurable.ite (measurableSet_le measurable_const measurable_snd)
  · fun_prop
  · fun_prop

end MixedWaitingTime

open MixedWaitingTime in
theorem OMA.solution : type_of% @OMA.S_mo_38821.main := by
  intro k r hk hr _
  let n := ⌊k⌋₊ + 1
  have hn : k < (n : ℝ) := by
    dsimp [n]
    exact_mod_cast Nat.lt_floor_add_one k
  have hpdf := marginal hk hr hn
  refine ⟨?_, hpdf⟩
  calc
    (∫⁻ y : ℝ in Ioi 0, rateDensity k r n y) =
        ∫⁻ y : ℝ in Ioi 0, ∫⁻ x : ℝ in Ioi 0,
          rateDensity k r n y * gammaPDF (n : ℝ) (r + y) x := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro y hy
      change rateDensity k r n y = ∫⁻ x : ℝ in Ioi 0, rateDensity k r n y * gammaPDF (n : ℝ) (r + y) x
      rw [lintegral_const_mul _ (pdf_measurable _ _),
        positive_mass (hk.trans hn) (add_pos hr hy), mul_one]
    _ = ∫⁻ x : ℝ in Ioi 0, ∫⁻ y : ℝ in Ioi 0,
          rateDensity k r n y * gammaPDF (n : ℝ) (r + y) x :=
      lintegral_lintegral_swap (joint_measurable k r n).aemeasurable
    _ = ∫⁻ x : ℝ in Ioi 0, gammaPDF k r x :=
      setLIntegral_congr_fun measurableSet_Ioi hpdf
    _ = 1 := positive_mass hk hr
