import OMAStatements.S_mo_287800

namespace PrimitiveLattice
open OMA.S_mo_287800
abbrev Prim := {v : Fin 2 → ℤ // Int.gcd (v 0) (v 1) = 1}
noncomputable def form (e : ℝ) := Matrix.diagonal (![e,e⁻¹] : Fin 2 → ℝ)
noncomputable def Q (e : ℝ) (v : Prim) := e*(v.1 0:ℝ)^2+e⁻¹*(v.1 1:ℝ)^2

theorem form_pos {e : ℝ} (he : 0 < e) : (form e).PosDef := by
  apply Matrix.posDef_diagonal_iff.mpr
  intro i; fin_cases i <;> simp [he]

theorem det_one {e : ℝ} (he : 0 < e) : (form e).det = 1 := by
  simp [form, Matrix.det_diagonal, Fin.prod_univ_two, he.ne']

theorem Q_eq (e : ℝ) (v : Prim) : (∑ i : Fin 2, ∑ j : Fin 2, (v.1 i:ℝ)*form e i j*(v.1 j:ℝ)) = Q e v := by
  simp [Fin.sum_univ_two, form, Q, Matrix.diagonal_apply]; ring

theorem lower_Q {e : ℝ} (he : 0 < e) (hs : e ≤ 1) (v : Prim) :
    e*‖v.1‖^2 ≤ Q e v := by
  have inv : e ≤ e⁻¹ := hs.trans ((one_le_inv₀ he).mpr hs)
  have hn : ‖v.1‖ ≤ max |(v.1 0:ℝ)| |(v.1 1:ℝ)| := by
    apply (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (le_max_left _ _))).mpr
    intro i; fin_cases i
    · simpa [Int.norm_eq_abs] using le_max_left |(v.1 0:ℝ)| |(v.1 1:ℝ)|
    · simpa [Int.norm_eq_abs] using le_max_right |(v.1 0:ℝ)| |(v.1 1:ℝ)|
  have hv : ‖v.1‖^2 ≤ (v.1 0:ℝ)^2+(v.1 1:ℝ)^2 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
    rcases le_total |(v.1 0:ℝ)| |(v.1 1:ℝ)| with h|h
    · rw [max_eq_right h, sq_abs]; linarith [sq_nonneg (v.1 0:ℝ)]
    · rw [max_eq_left h, sq_abs]; linarith [sq_nonneg (v.1 1:ℝ)]
  unfold Q
  nlinarith [mul_le_mul_of_nonneg_left hv he.le,
    mul_le_mul_of_nonneg_right inv (sq_nonneg (v.1 1:ℝ))]

theorem summable_Q {e : ℝ} (he : 0 < e) (hs : e ≤ 1) : Summable (fun v : Prim => ((Q e v)^2)⁻¹) := by
  have h := ((EisensteinSeries.summable_one_div_norm_rpow (by norm_num : (2:ℝ)<4)).subtype
    (fun v => Int.gcd (v 0) (v 1) = 1)).mul_left ((e^2)⁻¹)
  apply h.of_nonneg_of_le (fun v => inv_nonneg.mpr (sq_nonneg _))
  intro v
  have hv : v.1 ≠ 0 := by intro hz; have := v.2; simp [hz] at this
  have hpos : 0 < e*‖v.1‖^2 := mul_pos he (pow_pos (norm_pos_iff.mpr hv) _)
  have hlow := pow_le_pow_left₀ hpos.le (lower_Q he hs v) 2
  have hi := inv_anti₀ (pow_pos hpos 2) hlow
  apply hi.trans_eq
  change _ = (e^2)⁻¹ * ‖v.1‖^(-(4:ℝ))
  rw [Real.rpow_neg (norm_nonneg _), show (4:ℝ) = ↑(4:ℕ) by norm_num, Real.rpow_natCast]
  rw [mul_pow, ←pow_mul]; simp [mul_comm]

theorem zeta_lower {e : ℝ} (he : 0 < e) (hs : e ≤ 1) : (e^2)⁻¹/2 ≤ ‖zetaOne (form e) 2‖ := by
  let v0 : Prim := ⟨![1,0], by simp⟩
  have hv0 : Q e v0 = e := by simp [Q,v0]
  have hS := summable_Q he hs
  have hsum := hS.le_tsum v0 (fun v _ => inv_nonneg.mpr (sq_nonneg _))
  rw [hv0] at hsum
  have heq (v : Prim) : ((Q e v:ℂ)^(-(2:ℂ))) = (↑(((Q e v)^2)⁻¹):ℂ) := by
    rw [Complex.cpow_neg, show (2:ℂ) = ↑(2:ℕ) by norm_num, Complex.cpow_natCast]
    push_cast; rfl
  unfold zetaOne
  simp_rw [Q_eq, heq]
  rw [←Complex.ofReal_tsum, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (tsum_nonneg fun v => inv_nonneg.mpr (sq_nonneg _))]
  norm_num
  linarith

end PrimitiveLattice

open PrimitiveLattice OMA.S_mo_287800 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287800.main) := by
  intro h
  obtain ⟨C,α,hC⟩ := h 2 (by norm_num)
  let e := (2*|C|+2)⁻¹
  have hp : 0 < 2*|C|+2 := by positivity
  have he : 0 < e := inv_pos.mpr hp
  have hs : e ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg C])
  have hb := (zeta_lower he hs).trans (hC (form e) (form_pos he))
  rw [det_one he, Real.one_rpow, mul_one] at hb
  simp only [e, inv_pow, inv_inv] at hb
  nlinarith [le_abs_self C, sq_nonneg |C|, abs_nonneg C]
