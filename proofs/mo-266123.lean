import OMAStatements.S_mo_266123
import Mathlib

-- Problem: Conditions for a monotonic integral average (MathOverflow 266123)
-- Credit: @yhay81
-- With Q the unit cube centered at 0, the average over cube a d equals
-- phi d = ∫ u in Q, f (a + d • u). For 0 < d1 ≤ d2 and t = d1 / d2, convexity gives
-- f (a + d1 • u) ≤ (1+t)/2 f (a + d2 • u) + (1-t)/2 f (a - d2 • u), and Q = -Q.

namespace OMA.P266123

open MeasureTheory Set OMA.S_mo_266123 Pointwise

variable {n : ℕ}

def Q (n : ℕ) : Set (Fin n → ℝ) := Set.pi univ fun _ => Icc (-(1 / 2 : ℝ)) (1 / 2)

theorem Q_compact : IsCompact (Q n) := isCompact_univ_pi fun _ => isCompact_Icc

theorem Q_meas : MeasurableSet (Q n) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

theorem neg_Q : (fun u : Fin n → ℝ => -u) ⁻¹' Q n = Q n := by
  ext u
  simp only [Q, mem_preimage, mem_pi, mem_univ, true_implies, mem_Icc, Pi.neg_apply]
  constructor
  · intro h i; have := h i; constructor <;> linarith [this.1, this.2]
  · intro h i; have := h i; constructor <;> linarith [this.1, this.2]

theorem cube_shift (a : Fin n → ℝ) (d : ℝ) :
    (fun x : Fin n → ℝ => a + x) ⁻¹' cube a d = cube 0 d := by
  ext x
  simp only [cube, mem_preimage, mem_pi, mem_univ, true_implies, mem_Icc, Pi.add_apply,
    Pi.zero_apply]
  constructor
  · intro h i; have := h i; constructor <;> linarith [this.1, this.2]
  · intro h i; have := h i; constructor <;> linarith [this.1, this.2]

theorem cube_smul {d : ℝ} (hd : 0 < d) : d • Q n = cube 0 d := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hd.ne']
  simp only [Q, cube, mem_pi, mem_univ, true_implies, mem_Icc, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply, zero_sub, zero_add]
  apply forall_congr'
  intro i
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have := mul_le_mul_of_nonneg_left h1 hd.le
      rw [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul] at this; linarith
    · have := mul_le_mul_of_nonneg_left h2 hd.le
      rw [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul] at this; linarith
  · rintro ⟨h1, h2⟩
    have hi : 0 < d⁻¹ := inv_pos.2 hd
    constructor
    · have := mul_le_mul_of_nonneg_left h1 hi.le
      have e : d⁻¹ * -(d / 2) = -(1 / 2) := by field_simp
      linarith
    · have := mul_le_mul_of_nonneg_left h2 hi.le
      have e : d⁻¹ * (d / 2) = 1 / 2 := by field_simp
      linarith

theorem vol_cube {d : ℝ} (hd : 0 < d) (a : Fin n → ℝ) :
    (volume (cube a d)).toReal = d ^ n := by
  have hc : cube a d = Icc (fun i => a i - d / 2) (fun i => a i + d / 2) := Set.pi_univ_Icc _ _
  rw [hc, Real.volume_Icc_pi_toReal (fun i => by linarith)]
  have : ∀ i : Fin n, a i + d / 2 - (a i - d / 2) = d := fun i => by ring
  simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem integral_cube (f : (Fin n → ℝ) → ℝ) {d : ℝ} (hd : 0 < d) (a : Fin n → ℝ) :
    ∫ x in cube a d, f x = d ^ n * ∫ u in Q n, f (a + d • u) := by
  have h1 : ∫ x in cube a d, f x = ∫ x in cube 0 d, f (a + x) := by
    rw [← cube_shift a d]
    exact ((measurePreserving_add_left volume a).setIntegral_preimage_emb
      (measurableEmbedding_addLeft a) f (cube a d)).symm
  have h2 := Measure.setIntegral_comp_smul_of_pos volume (fun x => f (a + x)) (Q n) hd
  rw [cube_smul hd, Module.finrank_fin_fun] at h2
  rw [h1, h2, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hd.ne'), one_mul]

theorem sol :
    ∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ), ConvexOn ℝ univ f →
      ∀ a : Fin n → ℝ, MonotoneOn (fun d => average f a d) (Ioi 0) := by
  intro n f hf a
  have hcont : Continuous f := continuousOn_univ.1 (hf.continuousOn isOpen_univ)
  have havg : ∀ d, 0 < d → average f a d = ∫ u in Q n, f (a + d • u) := by
    intro d hd
    unfold OMA.S_mo_266123.average
    rw [vol_cube hd, integral_cube f hd, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hd.ne'), one_mul]
  have hI : ∀ g : (Fin n → ℝ) → ℝ, Continuous g → IntegrableOn g (Q n) := fun g hg =>
    hg.continuousOn.integrableOn_compact Q_compact
  intro d1 hd1 d2 hd2 h12
  simp only [mem_Ioi] at hd1 hd2
  simp only
  rw [havg d1 hd1, havg d2 hd2]
  set t := d1 / d2 with ht
  have ht0 : 0 < t := div_pos hd1 hd2
  have ht1 : t ≤ 1 := (div_le_one hd2).2 h12
  have hp : 0 ≤ (1 + t) / 2 := by linarith
  have hq : 0 ≤ (1 - t) / 2 := by linarith
  have hpq : (1 + t) / 2 + (1 - t) / 2 = 1 := by ring
  have hpt : ∀ u : Fin n → ℝ, f (a + d1 • u) ≤
      (1 + t) / 2 * f (a + d2 • u) + (1 - t) / 2 * f (a + d2 • -u) := by
    intro u
    have := hf.2 (mem_univ (a + d2 • u)) (mem_univ (a + d2 • -u)) hp hq hpq
    have e : ((1 + t) / 2) • (a + d2 • u) + ((1 - t) / 2) • (a + d2 • -u) = a + d1 • u := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      rw [ht]
      field_simp
      ring
    rw [e] at this
    simpa [smul_eq_mul] using this
  have hsymm : ∫ u in Q n, f (a + d2 • -u) = ∫ u in Q n, f (a + d2 • u) := by
    have := (Measure.measurePreserving_neg (volume : Measure (Fin n → ℝ))).setIntegral_preimage_emb
      (MeasurableEquiv.neg (Fin n → ℝ)).measurableEmbedding (fun u => f (a + d2 • u)) (Q n)
    rw [neg_Q] at this
    exact this
  have c1 : Continuous fun u : Fin n → ℝ => f (a + d2 • u) := by fun_prop
  have c2 : Continuous fun u : Fin n → ℝ => f (a + d2 • -u) := by fun_prop
  have hmono := setIntegral_mono_on (hI _ (by fun_prop)) (hI _ (by fun_prop)) Q_meas
    (fun u (_ : u ∈ Q n) => hpt u)
  rw [integral_add ((hI _ c1).const_mul _) ((hI _ c2).const_mul _), integral_const_mul,
    integral_const_mul, hsymm, ← add_mul, hpq, one_mul] at hmono
  exact hmono

end OMA.P266123

theorem OMA.solution : type_of% @OMA.S_mo_266123.main := OMA.P266123.sol
