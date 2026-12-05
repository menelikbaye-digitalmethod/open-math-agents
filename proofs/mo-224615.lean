import OMAStatements.S_mo_224615
import Mathlib
open MeasureTheory Set Filter OMA.S_mo_224615
open scoped Topology
private lemma vol (r : ℝ) (hr : 0 ≤ r) : volume.real (Icc 0 r) = r := by simp [Measure.real_def, Real.volume_Icc, hr]
private lemma bd (r x : ℝ) (hr : 0 < r) : wave 1 r (fun _ _ => r⁻¹) x 0 = ∫ k in Icc (0:ℝ) 1, Real.cos (k*x) := by
  simp [wave, vol r hr.le, smul_eq_mul, hr.ne']
private lemma est (s r : ℝ) (hs : 0 < s) (hr : 1 ≤ r) : energy s 1 r (fun _ _ => r⁻¹) ≤ 3^s * r^(2*s-1) := by
  have hp : 0 < r := by linarith
  let M := (3*r^2)^s * (r⁻¹)^2
  have inner (k : ℝ) (hk : k ∈ Icc 0 1) : (∫ l in Icc 0 r, (1+k^2+l^2)^s * (r⁻¹)^2) ≤ r*M := by
    have h := setIntegral_mono_on (μ := volume) (s := Icc 0 r) (f := fun l : ℝ => (1+k^2+l^2)^s * (r⁻¹)^2) (g := fun _ => M) (Continuous.integrableOn_Icc (by fun_prop (disch := positivity))) (continuous_const.integrableOn_Icc) measurableSet_Icc (by
      intro l hl
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply Real.rpow_le_rpow (by positivity) _ hs.le
      have h1 := sq_le_sq' (by linarith [hk.1] : -1 ≤ k) hk.2
      have h2 := sq_le_sq' (by linarith [hl.1] : -r ≤ l) hl.2
      nlinarith [sq_nonneg (r-1)])
    simpa [vol r hp.le, smul_eq_mul] using h
  unfold energy
  by_cases hc : IntegrableOn (fun k : ℝ => ∫ l in Icc 0 r, (1+k^2+l^2)^s * (r⁻¹)^2) (Icc 0 1)
  · have h := setIntegral_mono_on hc continuous_const.integrableOn_Icc measurableSet_Icc inner
    simp only [setIntegral_const, vol 1 (by norm_num), smul_eq_mul, one_mul] at h
    apply h.trans_eq
    dsimp [M]
    rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast_mul hp.le, Real.rpow_sub hp, Real.rpow_one]
    push_cast
    field_simp
    <;> ring
  · rw [integral_undef hc]; positivity

theorem OMA.solution : type_of% @OMA.S_mo_224615.main := by
  intro s hs ht D _ _ R hi
  rintro ⟨T, hag, hcont⟩
  let r := fun n : ℕ => (n:ℝ)+1
  have hr (n) : 1 ≤ r n := by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp (n) : 0 < r n := by linarith [hr n]
  have hlim : Tendsto r atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hpow := (tendsto_rpow_neg_atTop (by linarith : 0 < 1-2*s)).comp hlim
  have he : Tendsto (fun n => energy s 1 (r n) (fun _ _ => (r n)⁻¹)) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => by unfold energy; positivity) (fun n => est s (r n) hs (hr n))
    simpa [Function.comp_def, neg_sub] using hpow.const_mul (3^s : ℝ)
  have h := hcont (fun _ => 1) r (fun n _ _ => (r n)⁻¹) (fun n => ⟨by norm_num, hp n, continuous_const⟩) he
  have eqn (n : ℕ) := hag 1 (r n) (fun _ _ => (r n)⁻¹) (by norm_num) (hp n) continuous_const
  simp_rw [eqn, bd _ _ (hp _)] at h
  exact hi (tendsto_nhds_unique tendsto_const_nhds h)
