import OMAStatements.S_oeis_a225128

/-! Absolute convergence after dividing out a linear factor gives the
coefficient ratio limit for Kimberling's reciprocal prime series. -/
namespace OMA.R_oeis_a225128_R1
open PowerSeries Filter
noncomputable section

/-- Locate a real factor with absolutely summable quotient coefficients. -/
def H1 : Prop :=
  let P : PowerSeries ℚ := PowerSeries.mk fun n => (OMA.S_oeis_a225128.q n : ℚ)
  ∃ L : ℝ, -1.370819406 < L ∧ L ≤ -1.370819405 ∧ ∃ D : PowerSeries ℝ,
    (1 - X) * D = rescale L⁻¹ (PowerSeries.map (Rat.castHom ℝ) P) ∧
    Summable (fun n => ‖coeff n D‖)

/-- The quotient at a root in the specified interval has an absolutely summable inverse. -/
def H2 : Prop :=
  let P : PowerSeries ℚ := PowerSeries.mk fun n => (OMA.S_oeis_a225128.q n : ℚ)
  ∀ L : ℝ, -1.370819406 < L → L ≤ -1.370819405 → ∀ D : PowerSeries ℝ,
    (1 - X) * D = rescale L⁻¹ (PowerSeries.map (Rat.castHom ℝ) P) →
    Summable (fun n => ‖coeff n D‖) →
    ∃ U : PowerSeries ℝ, D * U = 1 ∧ Summable (fun n => ‖coeff n U‖)

theorem coefficient_transfer (P : PowerSeries ℚ) (L : ℝ) (hL : L ≠ 0)
    (D U : PowerSeries ℝ)
    (factor : (1 - X) * D = rescale L⁻¹ (PowerSeries.map (Rat.castHom ℝ) P))
    (unit_eq : D * U = 1) (hD : Summable (fun n => ‖coeff n D‖))
    (hU : Summable (fun n => ‖coeff n U‖)) :
    Tendsto (fun n : ℕ => ((coeff (n+1) P⁻¹ / coeff n P⁻¹ : ℚ) : ℝ)) atTop (nhds L) := by
  let T := (rescale L⁻¹).comp (PowerSeries.map (Rat.castHom ℝ))
  let B := T P⁻¹
  have dc : constantCoeff D ≠ 0 := by
    have h := congrArg (constantCoeff (R:=ℝ)) unit_eq
    simp only [map_mul, map_one] at h
    intro e
    simp [e] at h
  have pc : constantCoeff P ≠ 0 := by
    have h := congrArg (coeff 0) factor
    simp only [sub_mul, one_mul, map_sub, coeff_zero_X_mul, sub_zero,
      coeff_rescale, pow_zero, one_mul, coeff_map, coeff_zero_eq_constantCoeff] at h
    intro e
    exact dc (by simpa [e] using h)
  have inverse : T P * B = 1 := by
    change T P * T P⁻¹ = 1
    rw [← map_mul, PowerSeries.mul_inv_cancel P pc, map_one]
  have diff : U = (1-X)*B := calc
    U = U * (T P * B) := by rw [inverse, mul_one]
    _ = (D*U) * ((1-X)*B) := by change U * (rescale L⁻¹ (PowerSeries.map (Rat.castHom ℝ) P) * B) = _; rw [← factor]; ring
    _ = (1-X)*B := by rw [unit_eq,one_mul]
  have partial_sums (n : ℕ) : coeff n B = ∑ j ∈ Finset.range (n+1), coeff j U := by
    induction n with
    | zero => simp [diff,sub_mul]
    | succ n ih =>
      rw [Finset.sum_range_succ,← ih]
      have h := congrArg (coeff (n+1)) diff
      simp only [sub_mul, one_mul, map_sub, coeff_succ_X_mul] at h
      linarith
  let S := ∑' n, coeff n U
  have product : (∑' n, coeff n D) * S = 1 := by
    rw [show S = ∑' n, coeff n U from rfl,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hD hU]
    simp_rw [← coeff_mul,unit_eq,coeff_one]
    simp
  have hS : S ≠ 0 := by intro e; simp [e] at product
  have conv : Tendsto (fun n => coeff n B) atTop (nhds S) := by
    simpa only [partial_sums, Function.comp_def] using
      (hU.of_norm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  have ratios := ((conv.comp (tendsto_add_atTop_nat 1)).div conv hS).const_mul L
  have scaled (n : ℕ) : coeff n B = L⁻¹ ^ n * ((coeff n P⁻¹ : ℚ) : ℝ) := by
    simp [B,T,coeff_map]
  simp only [Function.comp_def,div_self hS,mul_one] at ratios
  convert ratios using 1
  funext n
  simp only [Pi.div_apply,Rat.cast_div,scaled,pow_succ]
  by_cases e : coeff n P⁻¹ = 0
  · simp [e]
  · have ne : ((coeff n P⁻¹ : ℚ) : ℝ) ≠ 0 := by exact_mod_cast e
    field_simp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a225128.main := by
  intro h1 h2
  obtain ⟨L,lo,hi,D,hD,sd⟩ := h1
  obtain ⟨U,unit_eq,su⟩ := h2 L lo hi D hD sd
  refine ⟨L,lo,hi,coefficient_transfer _ L (by linarith) D U hD unit_eq sd su⟩

end
end OMA.R_oeis_a225128_R1
