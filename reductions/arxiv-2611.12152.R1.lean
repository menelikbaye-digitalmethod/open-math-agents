import OMAStatements.S_arxiv_2611_12152

namespace OMA.R_arxiv_2611_12152_R1

open Complex Real Set Filter Topology MeasureTheory Finset Asymptotics
open scoped Real
open OMA.S_arxiv_2611_12152

/-! ### Section 4: Unconditional eventual monotonicity, Sheth-Voo Theorems 1.4 & 1.6, and `main` -/

def H1 : Prop :=
  ∀ (N : ℕ) (hN : NeZero N),
    letI := hN
    ∀ χ : DirichletCharacter ℂ N,
      χ.IsPrimitive → χ ≠ 1 → χ * χ = 1 →
      DirichletCharacter.rootNumber χ = 1

def H2 : Prop :=
  ∀ (N : ℕ) (hN : NeZero N),
    letI := hN
    ∀ χ : DirichletCharacter ℂ N,
      χ.IsPrimitive → χ ≠ 1 → χ * χ = 1 → χ.Even →
      ¬ (∀ t : ℝ, 1 ≤ t →
        0 < ∑' m : ℕ, (χ (m + 1 : ℕ)).re *
          Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) →
      ∀ i j : ℕ, i < j →
        (∫ t : ℝ in Set.Ioi (1 : ℝ),
          (∑' m : ℕ, (χ (m + 1 : ℕ)).re *
            Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) *
          (Real.log t / 2) ^ (2 * i) * t ^ (-(3 / 4 : ℝ))) <
        (∫ t : ℝ in Set.Ioi (1 : ℝ),
          (∑' m : ℕ, (χ (m + 1 : ℕ)).re *
            Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) *
          (Real.log t / 2) ^ (2 * (i + 1)) * t ^ (-(3 / 4 : ℝ))) →
        (∫ t : ℝ in Set.Ioi (1 : ℝ),
          (∑' m : ℕ, (χ (m + 1 : ℕ)).re *
            Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) *
          (Real.log t / 2) ^ (2 * j) * t ^ (-(3 / 4 : ℝ))) ≤
        (∫ t : ℝ in Set.Ioi (1 : ℝ),
          (∑' m : ℕ, (χ (m + 1 : ℕ)).re *
            Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) *
          (Real.log t / 2) ^ (2 * (j + 1)) * t ^ (-(3 / 4 : ℝ)))

def H3 : Prop :=
  ∀ (N : ℕ) (hN : NeZero N),
    letI := hN
    ∀ χ : DirichletCharacter ℂ N,
      χ.IsPrimitive → χ ≠ 1 → χ * χ = 1 → χ.Odd →
      ¬ (∀ t : ℝ, 1 ≤ t →
        0 < ∑' m : ℕ, ((m + 1 : ℝ) * (χ (m + 1 : ℕ)).re) *
          Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) →
      ∀ i j : ℕ, i < j →
        (∫ t : ℝ in Set.Ioi (1 : ℝ),
          (∑' m : ℕ, ((m + 1 : ℝ) * (χ (m + 1 : ℕ)).re) *
            Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) *
          (Real.log t / 2) ^ (2 * i) * t ^ (-(1 / 4 : ℝ))) <
        (∫ t : ℝ in Set.Ioi (1 : ℝ),
          (∑' m : ℕ, ((m + 1 : ℝ) * (χ (m + 1 : ℕ)).re) *
            Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) *
          (Real.log t / 2) ^ (2 * (i + 1)) * t ^ (-(1 / 4 : ℝ))) →
        (∫ t : ℝ in Set.Ioi (1 : ℝ),
          (∑' m : ℕ, ((m + 1 : ℝ) * (χ (m + 1 : ℕ)).re) *
            Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) *
          (Real.log t / 2) ^ (2 * j) * t ^ (-(1 / 4 : ℝ))) ≤
        (∫ t : ℝ in Set.Ioi (1 : ℝ),
          (∑' m : ℕ, ((m + 1 : ℝ) * (χ (m + 1 : ℕ)).re) *
            Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) *
          (Real.log t / 2) ^ (2 * (j + 1)) * t ^ (-(1 / 4 : ℝ)))

/-! ### Section 1: Quadratic Dirichlet character algebra, Gauss sum square, and theta tail positivity -/

lemma ne_one_level {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hne : χ ≠ 1) : N ≠ 1 := by
  rintro rfl
  exact hne (DirichletCharacter.level_one χ)

lemma three_le_of_nontrivial {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hne : χ ≠ 1) :
    3 ≤ N := by
  have hN0 : N ≠ 0 := NeZero.ne N
  have hN1 : N ≠ 1 := ne_one_level hne
  by_contra hlt
  have hN2 : N = 2 := by omega
  subst hN2
  apply hne
  ext x
  have hx : (x : ZMod 2) = 1 := by
    fin_cases x
    rfl
  rw [hx, map_one, map_one]

lemma chi_zero_eq_zero {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hne : χ ≠ 1) :
    χ 0 = 0 :=
  χ.map_zero' (ne_one_level hne)

lemma chi_sum_eq_zero {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hne : χ ≠ 1) :
    ∑ j : ZMod N, χ j = 0 :=
  χ.sum_eq_zero_of_ne_one hne

lemma chi_mul_self_values {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hsq : χ * χ = 1) (x : ZMod N) :
    χ x = 0 ∨ χ x = 1 ∨ χ x = -1 := by
  by_cases hx : IsUnit x
  · right
    have h1 : (χ * χ) x = (1 : DirichletCharacter ℂ N) x := congrArg (fun φ => φ x) hsq
    rw [MulChar.mul_apply, MulChar.one_apply hx, ← sq] at h1
    exact sq_eq_one_iff.mp h1
  · left
    exact MulChar.map_nonunit χ hx

lemma chi_inv_eq_self {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hsq : χ * χ = 1) : χ⁻¹ = χ := by
  ext x
  rw [MulChar.inv_apply_eq_inv']
  rcases chi_mul_self_values hsq x with h0 | h1 | hm1
  · simp [h0]
  · simp [h1]
  · simp [hm1]

lemma chi_eq_ofReal_re {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hsq : χ * χ = 1) (x : ZMod N) :
    ((χ x).re : ℂ) = χ x := by
  rcases chi_mul_self_values hsq x with h0 | h1 | hm1
  · simp [h0]
  · simp [h1]
  · simp [hm1]

lemma chi_im_eq_zero {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hsq : χ * χ = 1) (x : ZMod N) :
    (χ x).im = 0 := by
  rcases chi_mul_self_values hsq x with h0 | h1 | hm1
  · simp [h0]
  · simp [h1]
  · simp [hm1]

lemma abs_chi_re_le_one {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hsq : χ * χ = 1) (x : ZMod N) :
    |(χ x).re| ≤ 1 := by
  rcases chi_mul_self_values hsq x with h0 | h1 | hm1
  · simp [h0]
  · simp [h1]
  · simp [hm1]

lemma chi_neg_one_sq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    χ (-1) * χ (-1) = 1 := by
  rw [← map_mul, neg_one_mul, neg_neg, map_one]

/-- For any primitive quadratic Dirichlet character modulo `N` (prime or composite),
the square of its Gauss sum with respect to `ZMod.stdAddChar` equals `χ (-1) * N`. -/
theorem gaussSum_sq_of_primitive_quadratic {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hsq : χ * χ = 1) :
    gaussSum χ ZMod.stdAddChar ^ 2 = χ (-1) * (N : ℂ) := by
  have hdft1 : ∀ k : ZMod N, ZMod.dft χ k = (χ (-1) * gaussSum χ ZMod.stdAddChar) * χ k := by
    intro k
    rw [hprim.fourierTransform_eq_inv_mul_gaussSum k, chi_inv_eq_self hsq,
      ← neg_one_mul k, map_mul]
    ring
  have hdft_fn : (ZMod.dft χ : ZMod N → ℂ) =
      fun k ↦ (χ (-1) * gaussSum χ ZMod.stdAddChar) * χ k := funext hdft1
  have h2 := congr_fun (ZMod.dft_dft χ) (-1 : ZMod N)
  rw [neg_neg, map_one, smul_eq_mul, mul_one] at h2
  rw [hdft_fn, ZMod.dft_const_mul] at h2
  dsimp only at h2
  rw [hdft1 (-1 : ZMod N)] at h2
  have h3 : χ (-1) * ((χ (-1) * gaussSum χ ZMod.stdAddChar) *
      ((χ (-1) * gaussSum χ ZMod.stdAddChar) * χ (-1))) = χ (-1) * (N : ℂ) :=
    congrArg (χ (-1) * ·) h2
  have hc : χ (-1) * χ (-1) = 1 := chi_neg_one_sq χ
  calc gaussSum χ ZMod.stdAddChar ^ 2
      = (χ (-1) * χ (-1)) * (χ (-1) * χ (-1)) * gaussSum χ ZMod.stdAddChar ^ 2 := by
          rw [hc]; ring
    _ = χ (-1) * ((χ (-1) * gaussSum χ ZMod.stdAddChar) *
          ((χ (-1) * gaussSum χ ZMod.stdAddChar) * χ (-1))) := by ring
    _ = χ (-1) * (N : ℂ) := h3

/-- The global root number of any primitive quadratic Dirichlet character satisfies
`rootNumber χ ^ 2 = 1`, hence equals `1` or `-1`. -/
theorem rootNumber_sq_eq_one {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hsq : χ * χ = 1) :
    DirichletCharacter.rootNumber χ ^ 2 = 1 := by
  classical
  unfold DirichletCharacter.rootNumber
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hNhalf_sq : ((N : ℂ) ^ (1 / 2 : ℂ)) ^ 2 = (N : ℂ) := by
    rw [sq, ← Complex.cpow_add _ _ hN_ne]
    norm_num
  rw [div_pow, div_pow, gaussSum_sq_of_primitive_quadratic hprim hsq, hNhalf_sq]
  rcases χ.even_or_odd with hev | hodd
  · have hI : (I ^ (if χ.Even then 0 else 1)) ^ 2 = 1 := by simp [hev]
    have hex : χ (-1) = 1 := hev
    rw [hI, hex, div_one, one_mul, div_self hN_ne]
  · have hnot : ¬ χ.Even := hodd.not_even
    have hI : (I ^ (if χ.Even then 0 else 1)) ^ 2 = -1 := by simp [hnot]
    have hex : χ (-1) = -1 := hodd
    rw [hI, hex]
    field_simp [hN_ne]

theorem rootNumber_eq_one_or_neg_one {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hsq : χ * χ = 1) :
    DirichletCharacter.rootNumber χ = 1 ∨ DirichletCharacter.rootNumber χ = -1 :=
  sq_eq_one_iff.mp (rootNumber_sq_eq_one hprim hsq)

/-- Functional equation for Sheth and Voo's conductor-completed L-function `completed χ`. -/
theorem completed_one_sub {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hsq : χ * χ = 1) (s : ℂ) :
    completed χ (1 - s) = DirichletCharacter.rootNumber χ * completed χ s := by
  unfold completed
  rw [hprim.completedLFunction_one_sub s, chi_inv_eq_self hsq]
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  calc (N : ℂ) ^ ((1 - s) / 2) * ((N : ℂ) ^ (s - 1 / 2) *
        DirichletCharacter.rootNumber χ * DirichletCharacter.completedLFunction χ s)
      = DirichletCharacter.rootNumber χ *
          (((N : ℂ) ^ ((1 - s) / 2) * (N : ℂ) ^ (s - 1 / 2)) *
            DirichletCharacter.completedLFunction χ s) := by ring
    _ = DirichletCharacter.rootNumber χ *
          ((N : ℂ) ^ (s / 2) * DirichletCharacter.completedLFunction χ s) := by
          rw [← Complex.cpow_add _ _ hN_ne]
          congr 3
          ring

/-- Summability of the even Dirichlet theta series for `t > 0`. -/
lemma summable_theta_even {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {t : ℝ} (ht : 0 < t) :
    Summable (fun m : ℕ ↦ (χ (m + 1 : ℕ)).re *
      Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hc : 0 < Real.pi * t / (N : ℝ) := div_pos (mul_pos Real.pi_pos ht) hN
  have hgeom : Summable (fun m : ℕ ↦ (Real.exp (-(Real.pi * t / (N : ℝ)))) ^ m) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  refine Summable.of_norm_bounded hgeom (fun m ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
  have habs : |(χ (m + 1 : ℕ)).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (DirichletCharacter.norm_le_one χ _)
  have hexp : Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ)) ≤
      Real.exp ((m : ℝ) * -(Real.pi * t / (N : ℝ))) := by
    apply Real.exp_le_exp.mpr
    have : -Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ) =
        -((Real.pi * t / (N : ℝ)) * ((m + 1 : ℝ) ^ 2)) := by ring
    rw [this]
    have hsq_ge : (m : ℝ) ≤ (m + 1 : ℝ) ^ 2 := by nlinarith
    nlinarith
  exact (mul_le_of_le_one_left (Real.exp_pos _).le habs).trans hexp

/-- Summability of the odd Dirichlet theta series for `t > 0`. -/
lemma summable_theta_odd {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {t : ℝ} (ht : 0 < t) :
    Summable (fun m : ℕ ↦ ((m + 1 : ℝ) * (χ (m + 1 : ℕ)).re) *
      Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  set c := Real.pi * t / (N : ℝ)
  have hc : 0 < c := div_pos (mul_pos Real.pi_pos ht) hN
  have hgeom : Summable (fun m : ℕ ↦ (2 / c) * (Real.exp (-(c / 2))) ^ m) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))).mul_left (2 / c)
  refine Summable.of_norm_bounded hgeom (fun m ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (m + 1 : ℝ)),
    abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
  have habs : |(χ (m + 1 : ℕ)).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (DirichletCharacter.norm_le_one χ _)
  have hlin : (m + 1 : ℝ) * (c / 2) ≤ Real.exp ((m + 1 : ℝ) * (c / 2)) := by
    linarith [Real.add_one_le_exp ((m + 1 : ℝ) * (c / 2))]
  have hm_le : (m + 1 : ℝ) ≤ (2 / c) * Real.exp ((m + 1 : ℝ) * (c / 2)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  have h1 : (m + 1 : ℝ) * |(χ (m + 1 : ℕ)).re| ≤ (m + 1 : ℝ) :=
    mul_le_of_le_one_right (by positivity) habs
  have h2 : -Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ) = -c * ((m + 1 : ℝ) ^ 2) := by
    simp [c]; ring
  rw [h2]
  calc (m + 1 : ℝ) * |(χ (m + 1 : ℕ)).re| * Real.exp (-c * ((m + 1 : ℝ) ^ 2))
      ≤ (m + 1 : ℝ) * Real.exp (-c * ((m + 1 : ℝ) ^ 2)) := by gcongr
    _ ≤ ((2 / c) * Real.exp ((m + 1 : ℝ) * (c / 2))) *
          Real.exp (-c * ((m + 1 : ℝ) ^ 2)) := by gcongr
    _ = (2 / c) * Real.exp ((m + 1 : ℝ) * (c / 2) + (-c * ((m + 1 : ℝ) ^ 2))) := by
          rw [mul_assoc, ← Real.exp_add]
    _ ≤ (2 / c) * Real.exp ((m : ℝ) * -(c / 2)) := by
          gcongr
          have hsq_ge : (m + 1 : ℝ) + (m : ℝ) ≤ (m + 1 : ℝ) ^ 2 := by nlinarith
          nlinarith

/-- Unconditional strict positivity of `θ_even(t, χ)` for all `t ≥ N`. -/
theorem theta_even_ge_half_exp_of_ge {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {t : ℝ} (htN : (N : ℝ) ≤ t) :
    (1 / 2 : ℝ) * Real.exp (-Real.pi * t / (N : ℝ)) ≤
      ∑' m : ℕ, (χ (m + 1 : ℕ)).re *
        Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ)) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have ht : 0 < t := hN.trans_le htN
  have hsum := (summable_theta_even χ ht).hasSum
  rw [← hasSum_nat_add_iff' 1] at hsum
  simp only [Finset.sum_range_one, zero_add, Nat.cast_zero, Nat.cast_one, map_one,
    Complex.one_re, one_pow, mul_one, one_mul] at hsum
  have hc_ge : 3 ≤ Real.pi * t / (N : ℝ) := by
    have hpi : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
    rw [le_div_iff₀ hN]
    nlinarith
  set c := Real.pi * t / (N : ℝ)
  let tailTerm : ℕ → ℝ := fun k ↦
    (χ (k + 1 + 1 : ℕ)).re * Real.exp (-Real.pi * t * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 / (N : ℝ))
  change HasSum tailTerm _ at hsum
  have htail_bound : ∀ k : ℕ, ‖tailTerm k‖ ≤ Real.exp (-c) * Real.exp (-3 * ((k : ℝ) + 1)) := by
    intro k
    rw [Real.norm_eq_abs]
    dsimp [tailTerm]
    rw [abs_mul, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    have habs : |(χ (k + 1 + 1 : ℕ)).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans (DirichletCharacter.norm_le_one χ _)
    refine (mul_le_of_le_one_left (Real.exp_pos _).le habs).trans (Real.exp_le_exp.mpr ?_)
    push_cast
    have heq : -Real.pi * t * ((k : ℝ) + 1 + 1) ^ 2 / (N : ℝ) =
        -c * (((k : ℝ) + 2) ^ 2) := by simp [c]; ring
    rw [heq]
    have hsq : 1 + 3 * ((k : ℝ) + 1) ≤ ((k : ℝ) + 2) ^ 2 := by nlinarith
    nlinarith
  have hgeom : HasSum (fun k : ℕ ↦ Real.exp (-c) * (Real.exp (-3) * (Real.exp (-3)) ^ k))
      (Real.exp (-c) * (Real.exp (-3) * (1 - Real.exp (-3))⁻¹)) :=
    ((hasSum_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left (Real.exp (-3))).mul_left (Real.exp (-c))
  have hgeom' : HasSum (fun k : ℕ ↦ Real.exp (-c) * Real.exp (-3 * ((k : ℝ) + 1)))
      (Real.exp (-c) * (Real.exp (-3) * (1 - Real.exp (-3))⁻¹)) := by
    refine hgeom.congr_fun (fun k ↦ ?_)
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hnorm_le := norm_tsum_le_tsum_norm hsum.summable.norm
  rw [hsum.tsum_eq, Real.norm_eq_abs] at hnorm_le
  have htsum_le : ∑' k : ℕ, ‖tailTerm k‖ ≤
      Real.exp (-c) * (Real.exp (-3) * (1 - Real.exp (-3))⁻¹) :=
    (Summable.tsum_le_tsum htail_bound hsum.summable.norm hgeom'.summable).trans hgeom'.tsum_eq.le
  have he3 : Real.exp (-3) ≤ 1 / 4 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 3) (by positivity)]
    linarith [Real.add_one_le_exp (3 : ℝ)]
  have hfrac : Real.exp (-3) * (1 - Real.exp (-3))⁻¹ ≤ 1 / 2 := by
    have hpos : 0 < 1 - Real.exp (-3) := by linarith
    rw [← div_eq_mul_inv, div_le_iff₀ hpos]
    linarith
  have hc_eq : -c = -Real.pi * t / (N : ℝ) := by simp [c]; ring
  have habs_le : |(∑' m : ℕ, (χ (m + 1 : ℕ)).re *
      Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) -
      Real.exp (-Real.pi * t / (N : ℝ))| ≤ (1 / 2) * Real.exp (-Real.pi * t / (N : ℝ)) := by
    calc _ ≤ Real.exp (-c) * (Real.exp (-3) * (1 - Real.exp (-3))⁻¹) := hnorm_le.trans htsum_le
      _ ≤ Real.exp (-c) * (1 / 2) :=
          mul_le_mul_of_nonneg_left hfrac (Real.exp_pos _).le
      _ = (1 / 2) * Real.exp (-Real.pi * t / (N : ℝ)) := by rw [hc_eq]; ring
  linarith [(abs_le.mp habs_le).1]

/-- Unconditional strict positivity of `θ_odd(t, χ)` for all `t ≥ N`. -/
theorem theta_odd_ge_half_exp_of_ge {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {t : ℝ} (htN : (N : ℝ) ≤ t) :
    (1 / 2 : ℝ) * Real.exp (-Real.pi * t / (N : ℝ)) ≤
      ∑' m : ℕ, ((m + 1 : ℝ) * (χ (m + 1 : ℕ)).re) *
        Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ)) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have ht : 0 < t := hN.trans_le htN
  have hsum := (summable_theta_odd χ ht).hasSum
  rw [← hasSum_nat_add_iff' 1] at hsum
  simp only [Finset.sum_range_one, zero_add, Nat.cast_zero, Nat.cast_one, map_one,
    Complex.one_re, one_pow, mul_one, one_mul] at hsum
  have hc_ge : 3 ≤ Real.pi * t / (N : ℝ) := by
    have hpi : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
    rw [le_div_iff₀ hN]
    nlinarith
  set c := Real.pi * t / (N : ℝ)
  let tailTerm : ℕ → ℝ := fun k ↦
    ((((k + 1 : ℕ) : ℝ) + 1) * (χ (k + 1 + 1 : ℕ)).re) *
      Real.exp (-Real.pi * t * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 / (N : ℝ))
  change HasSum tailTerm _ at hsum
  have htail_bound : ∀ k : ℕ, ‖tailTerm k‖ ≤ Real.exp (-c) * Real.exp (-8 * ((k : ℝ) + 1)) := by
    intro k
    rw [Real.norm_eq_abs]
    dsimp [tailTerm]
    rw [abs_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (((k + 1 : ℕ) : ℝ) + 1)), abs_of_pos (Real.exp_pos _)]
    have habs : |(χ (k + 1 + 1 : ℕ)).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans (DirichletCharacter.norm_le_one χ _)
    push_cast
    have hk_exp : (k : ℝ) + 1 + 1 ≤ Real.exp ((k : ℝ) + 1) := by
      linarith [Real.add_one_le_exp ((k : ℝ) + 1)]
    have habs' : |(χ ((k : ZMod N) + 1 + 1)).re| ≤ 1 := by
      simpa using habs
    have h1 : ((k : ℝ) + 1 + 1) * |(χ ((k : ZMod N) + 1 + 1)).re| ≤ Real.exp ((k : ℝ) + 1) :=
      (mul_le_of_le_one_right (by positivity) habs').trans hk_exp
    have heq : -Real.pi * t * ((k : ℝ) + 1 + 1) ^ 2 / (N : ℝ) =
        -c * (((k : ℝ) + 2) ^ 2) := by simp [c]; ring
    rw [heq]
    calc _ ≤ Real.exp ((k : ℝ) + 1) * Real.exp (-c * (((k : ℝ) + 2) ^ 2)) := by gcongr
      _ = Real.exp (((k : ℝ) + 1) + (-c * (((k : ℝ) + 2) ^ 2))) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-c + -8 * ((k : ℝ) + 1)) := by
            apply Real.exp_le_exp.mpr
            have hsq : 1 + 3 * ((k : ℝ) + 1) ≤ ((k : ℝ) + 2) ^ 2 := by nlinarith
            nlinarith
      _ = Real.exp (-c) * Real.exp (-8 * ((k : ℝ) + 1)) := Real.exp_add _ _
  have hgeom : HasSum (fun k : ℕ ↦ Real.exp (-c) * (Real.exp (-8) * (Real.exp (-8)) ^ k))
      (Real.exp (-c) * (Real.exp (-8) * (1 - Real.exp (-8))⁻¹)) :=
    ((hasSum_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left (Real.exp (-8))).mul_left (Real.exp (-c))
  have hgeom' : HasSum (fun k : ℕ ↦ Real.exp (-c) * Real.exp (-8 * ((k : ℝ) + 1)))
      (Real.exp (-c) * (Real.exp (-8) * (1 - Real.exp (-8))⁻¹)) := by
    refine hgeom.congr_fun (fun k ↦ ?_)
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hnorm_le := norm_tsum_le_tsum_norm hsum.summable.norm
  rw [hsum.tsum_eq, Real.norm_eq_abs] at hnorm_le
  have htsum_le : ∑' k : ℕ, ‖tailTerm k‖ ≤
      Real.exp (-c) * (Real.exp (-8) * (1 - Real.exp (-8))⁻¹) :=
    (Summable.tsum_le_tsum htail_bound hsum.summable.norm hgeom'.summable).trans hgeom'.tsum_eq.le
  have he8 : Real.exp (-8) ≤ 1 / 4 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 8) (by positivity)]
    linarith [Real.add_one_le_exp (8 : ℝ)]
  have hfrac : Real.exp (-8) * (1 - Real.exp (-8))⁻¹ ≤ 1 / 2 := by
    have hpos : 0 < 1 - Real.exp (-8) := by linarith
    rw [← div_eq_mul_inv, div_le_iff₀ hpos]
    linarith
  have hc_eq : -c = -Real.pi * t / (N : ℝ) := by simp [c]; ring
  have habs_le : |(∑' m : ℕ, ((m + 1 : ℝ) * (χ (m + 1 : ℕ)).re) *
      Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) -
      Real.exp (-Real.pi * t / (N : ℝ))| ≤ (1 / 2) * Real.exp (-Real.pi * t / (N : ℝ)) := by
    calc _ ≤ Real.exp (-c) * (Real.exp (-8) * (1 - Real.exp (-8))⁻¹) := hnorm_le.trans htsum_le
      _ ≤ Real.exp (-c) * (1 / 2) :=
          mul_le_mul_of_nonneg_left hfrac (Real.exp_pos _).le
      _ = (1 / 2) * Real.exp (-Real.pi * t / (N : ℝ)) := by rw [hc_eq]; ring
  linarith [(abs_le.mp habs_le).1]

/-! ### Section 2: Hurwitz-Jacobi kernel sums, Dirichlet theta bridge, and theta automorphy -/

lemma tsum_int_split {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {g : ℤ → E} {S : E} (hg : HasSum g S) :
    S = (∑' m : ℕ, g (m : ℤ)) + (∑' m : ℕ, g (-((m : ℤ) + 1))) := by
  have h1 : Summable (fun m : ℕ ↦ g (m : ℤ)) := by
    change Summable (g ∘ Int.ofNat)
    exact hg.summable.comp_injective (fun _ _ h ↦ Int.ofNat.inj h)
  have h2 : Summable (fun m : ℕ ↦ g (-((m : ℤ) + 1))) := by
    let emb : ℕ → ℤ := fun m ↦ -((m : ℤ) + 1)
    change Summable (g ∘ emb)
    exact hg.summable.comp_injective (fun a b (h : -((a : ℤ) + 1) = -((b : ℤ) + 1)) ↦ by omega)
  have h1' : HasSum (fun k : ℕ ↦ g ((k + 1 : ℕ) : ℤ)) ((∑' m : ℕ, g (m : ℤ)) - g 0) := by
    have hsh := (hasSum_nat_add_iff' 1).mpr h1.hasSum
    simpa only [Finset.sum_range_one, Nat.cast_zero] using hsh
  have h2' : HasSum (fun k : ℕ ↦ g (-(((k + 1 : ℕ) : ℤ)))) (∑' m : ℕ, g (-((m : ℤ) + 1))) := by
    refine h2.hasSum.congr_fun (fun k ↦ ?_)
    push_cast
    rfl
  have hcomb := h1'.add h2'
  have hnn : HasSum (fun k : ℕ ↦ g ((k + 1 : ℕ) : ℤ) + g (-(((k + 1 : ℕ) : ℤ))))
      ((S + g 0) - (g 0 + g 0)) := by
    have hsh := (hasSum_nat_add_iff' 1).mpr hg.nat_add_neg
    simpa only [Finset.sum_range_one, Nat.cast_zero, neg_zero] using hsh
  have heq := hcomb.unique hnn
  calc S = (S + g 0) - (g 0 + g 0) + g 0 := by abel
    _ = ((∑' m : ℕ, g (m : ℤ)) - g 0 + (∑' m : ℕ, g (-((m : ℤ) + 1)))) + g 0 := by rw [heq]
    _ = (∑' m : ℕ, g (m : ℤ)) + (∑' m : ℕ, g (-((m : ℤ) + 1))) := by abel

/-- Character-weighted finite sum of `HurwitzZeta.evenKernel` at `N * t` equals `2 * θ_even(t, χ)`. -/
theorem kernel_sum_even_eq_two_theta {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hne : χ ≠ 1) (hev : χ.Even) {t : ℝ} (ht : 0 < t) :
    (∑ j : ZMod N, (χ j).re * HurwitzZeta.evenKernel (ZMod.toAddCircle j) ((N : ℝ) * t)) =
      2 * ∑' m : ℕ, (χ (m + 1 : ℕ)).re *
        Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ)) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_ne : (N : ℝ) ≠ 0 := hN.ne'
  have hNt : 0 < (N : ℝ) * t := mul_pos hN ht
  let fNat : ℕ → ℝ := fun n ↦ (χ (n : ZMod N)).re *
    Real.exp (-Real.pi * t * ((n : ℝ) ^ 2) / (N : ℝ))
  have hf0 : fNat 0 = 0 := by
    simp [fNat, chi_zero_eq_zero hne]
  have hf_hasSum : HasSum fNat
      (∑' m : ℕ, (χ (m + 1 : ℕ)).re *
        Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, hf0, sub_zero]
    refine (summable_theta_even χ ht).hasSum.congr_fun (fun m ↦ ?_)
    dsimp [fNat]
    push_cast
    rfl
  have hres := Nat.sumByResidueClasses hf_hasSum.summable N
  rw [hf_hasSum.tsum_eq] at hres
  have hkern : ∀ j : ZMod N,
      (χ j).re * HurwitzZeta.evenKernel (ZMod.toAddCircle j) ((N : ℝ) * t) =
        (∑' m : ℕ, fNat (j.val + N * m)) +
        (∑' m : ℕ, (χ j).re * Real.exp (-Real.pi * ((-(m + 1 : ℝ)) + (j.val : ℝ) / (N : ℝ)) ^ 2 *
          ((N : ℝ) * t))) := by
    intro j
    rw [ZMod.toAddCircle_apply]
    have hj_int := (HurwitzZeta.hasSum_int_evenKernel ((j.val : ℝ) / (N : ℝ)) hNt).mul_left (χ j).re
    rw [tsum_int_split hj_int]
    congr 1
    · refine tsum_congr (fun m ↦ ?_)
      dsimp [fNat]
      have hcast : (((j.val + N * m : ℕ) : ZMod N)) = j := by simp
      rw [hcast]
      congr 2
      push_cast
      field_simp [hN_ne]
      ring
    · refine tsum_congr (fun m ↦ ?_)
      push_cast
      rfl
  simp_rw [hkern, Finset.sum_add_distrib, ← hres]
  suffices hneg_eq :
      (∑ j : ZMod N, ∑' m : ℕ, (χ j).re *
        Real.exp (-Real.pi * ((-(m + 1 : ℝ)) + (j.val : ℝ) / (N : ℝ)) ^ 2 * ((N : ℝ) * t))) =
      ∑ j : ZMod N, ∑' m : ℕ, fNat (j.val + N * m) by
    rw [hneg_eq, ← hres, two_mul]
  refine (Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ (fun j ↦ ?_)).symm
  simp only [Equiv.neg_apply]
  rcases eq_or_ne j 0 with rfl | hj
  · simp [fNat, chi_zero_eq_zero hne]
  · refine tsum_congr (fun m ↦ ?_)
    have hval_nat : (-j).val = N - j.val := by
      rw [ZMod.neg_val, if_neg hj]
    have hval : ((-j).val : ℝ) = (N : ℝ) - (j.val : ℝ) := by
      rw [hval_nat, Nat.cast_sub j.val_lt.le]
    have hchi : χ (-j) = χ j := hev.to_fun j
    dsimp [fNat]
    have hcast : (((j.val + N * m : ℕ) : ZMod N)) = j := by simp
    rw [hchi, hcast, hval]
    congr 2
    push_cast
    field_simp [hN_ne]
    ring

/-- Character-weighted finite sum of `HurwitzZeta.oddKernel` at `N * t` equals `(2 / N) * θ_odd(t, χ)`. -/
theorem kernel_sum_odd_eq_two_div_N_theta {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hne : χ ≠ 1) (hodd : χ.Odd) {t : ℝ} (ht : 0 < t) :
    (∑ j : ZMod N, (χ j).re * HurwitzZeta.oddKernel (ZMod.toAddCircle j) ((N : ℝ) * t)) =
      (2 / (N : ℝ)) * ∑' m : ℕ, ((m + 1 : ℝ) * (χ (m + 1 : ℕ)).re) *
        Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ)) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_ne : (N : ℝ) ≠ 0 := hN.ne'
  have hNt : 0 < (N : ℝ) * t := mul_pos hN ht
  let fNat : ℕ → ℝ := fun n ↦ (((n : ℝ) / (N : ℝ)) * (χ (n : ZMod N)).re) *
    Real.exp (-Real.pi * t * ((n : ℝ) ^ 2) / (N : ℝ))
  have hf0 : fNat 0 = 0 := by
    simp [fNat, chi_zero_eq_zero hne]
  have hf_hasSum : HasSum fNat
      ((1 / (N : ℝ)) * ∑' m : ℕ, ((m + 1 : ℝ) * (χ (m + 1 : ℕ)).re) *
        Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, hf0, sub_zero]
    refine ((summable_theta_odd χ ht).hasSum.mul_left (1 / (N : ℝ))).congr_fun (fun m ↦ ?_)
    dsimp [fNat]
    push_cast
    ring
  have hres := Nat.sumByResidueClasses hf_hasSum.summable N
  rw [hf_hasSum.tsum_eq] at hres
  have hkern : ∀ j : ZMod N,
      (χ j).re * HurwitzZeta.oddKernel (ZMod.toAddCircle j) ((N : ℝ) * t) =
        (∑' m : ℕ, fNat (j.val + N * m)) +
        (∑' m : ℕ, (χ j).re * ((-(m + 1 : ℝ) + (j.val : ℝ) / (N : ℝ)) *
          Real.exp (-Real.pi * ((-(m + 1 : ℝ)) + (j.val : ℝ) / (N : ℝ)) ^ 2 *
            ((N : ℝ) * t)))) := by
    intro j
    rw [ZMod.toAddCircle_apply]
    have hj_int := (HurwitzZeta.hasSum_int_oddKernel ((j.val : ℝ) / (N : ℝ)) hNt).mul_left (χ j).re
    rw [tsum_int_split hj_int]
    congr 1
    · refine tsum_congr (fun m ↦ ?_)
      dsimp [fNat]
      have hcast : (((j.val + N * m : ℕ) : ZMod N)) = j := by simp
      rw [hcast, Int.cast_natCast]
      have hexp_eq : -Real.pi * ((m : ℝ) + (j.val : ℝ) / (N : ℝ)) ^ 2 * ((N : ℝ) * t) =
          -Real.pi * t * (((j.val + N * m : ℕ) : ℝ) ^ 2) / (N : ℝ) := by
        push_cast
        field_simp [hN_ne]
        ring
      rw [hexp_eq]
      push_cast
      field_simp [hN_ne]
      ring
    · refine tsum_congr (fun m ↦ ?_)
      push_cast
      rfl
  simp_rw [hkern, Finset.sum_add_distrib, ← hres]
  suffices hneg_eq :
      (∑ j : ZMod N, ∑' m : ℕ, (χ j).re * ((-(m + 1 : ℝ) + (j.val : ℝ) / (N : ℝ)) *
        Real.exp (-Real.pi * ((-(m + 1 : ℝ)) + (j.val : ℝ) / (N : ℝ)) ^ 2 * ((N : ℝ) * t)))) =
      ∑ j : ZMod N, ∑' m : ℕ, fNat (j.val + N * m) by
    rw [hneg_eq, ← hres]
    ring
  refine (Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ (fun j ↦ ?_)).symm
  simp only [Equiv.neg_apply]
  rcases eq_or_ne j 0 with rfl | hj
  · simp [fNat, chi_zero_eq_zero hne]
  · refine tsum_congr (fun m ↦ ?_)
    have hval_nat : (-j).val = N - j.val := by
      rw [ZMod.neg_val, if_neg hj]
    have hval : ((-j).val : ℝ) = (N : ℝ) - (j.val : ℝ) := by
      rw [hval_nat, Nat.cast_sub j.val_lt.le]
    have hchi : (χ (-j)).re = -(χ j).re := by
      rw [hodd.to_fun j, Complex.neg_re]
    dsimp [fNat]
    have hcast : (((j.val + N * m : ℕ) : ZMod N)) = j := by simp
    rw [hchi, hcast, hval]
    have hexp_eq : -Real.pi * (-(m + 1 : ℝ) + ((N : ℝ) - (j.val : ℝ)) / (N : ℝ)) ^ 2 *
        ((N : ℝ) * t) = -Real.pi * t * (((j.val + N * m : ℕ) : ℝ) ^ 2) / (N : ℝ) := by
      push_cast
      field_simp [hN_ne]
      ring
    rw [hexp_eq]
    push_cast
    field_simp [hN_ne]
    ring

lemma dft_chi_exp_sum {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hprim : χ.IsPrimitive) (hsq : χ * χ = 1) (n : ℤ) :
    (∑ j : ZMod N, χ j * cexp (2 * ↑Real.pi * I * (((j.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * (n : ℂ))) =
      χ (n : ZMod N) * gaussSum χ ZMod.stdAddChar := by
  have hterm : ∀ j : ZMod N,
      χ j * cexp (2 * ↑Real.pi * I * (((j.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * (n : ℂ)) =
        ZMod.stdAddChar (-(j * (-n : ZMod N))) * χ j := by
    intro j
    have hcast : (-(j * (-n : ZMod N)) : ZMod N) = ((j.val : ℤ) * n : ℤ) := by simp
    rw [hcast, ZMod.stdAddChar_coe, mul_comm]
    congr 2
    push_cast
    ring
  simp_rw [hterm]
  have hdft : (∑ j : ZMod N, ZMod.stdAddChar (-(j * (-n : ZMod N))) * χ j) =
      ZMod.dft χ (-n : ZMod N) := by
    simp [ZMod.dft_apply]
  rw [hdft, hprim.fourierTransform_eq_inv_mul_gaussSum, chi_inv_eq_self hsq, neg_neg]

/-- Character-weighted sum of `HurwitzZeta.cosKernel` at `t / N` for a primitive even quadratic
Dirichlet character. -/
lemma cosKernel_sum_eq_theta_even {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hne : χ ≠ 1)
    (hsq : χ * χ = 1) (hev : χ.Even) {t : ℝ} (ht : 0 < t) :
    (∑ j : ZMod N, χ j * (HurwitzZeta.cosKernel (ZMod.toAddCircle j) (t / (N : ℝ)) : ℂ)) =
      2 * DirichletCharacter.rootNumber χ * (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        ((∑' m : ℕ, (χ (m + 1 : ℕ)).re *
          Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ)) : ℝ) : ℂ) := by
  classical
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have htN : 0 < t / (N : ℝ) := div_pos ht hN
  have hsum_all : HasSum (fun n : ℤ ↦ ∑ j : ZMod N,
      χ j * (cexp (2 * ↑Real.pi * I * (((j.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * (n : ℂ)) *
        (Real.exp (-Real.pi * (n : ℝ) ^ 2 * (t / (N : ℝ))) : ℂ)))
      (∑ j : ZMod N, χ j * (HurwitzZeta.cosKernel (ZMod.toAddCircle j) (t / (N : ℝ)) : ℂ)) := by
    refine hasSum_sum (fun j _ ↦ ?_)
    rw [ZMod.toAddCircle_apply]
    exact (HurwitzZeta.hasSum_int_cosKernel ((j.val : ℝ) / (N : ℝ)) htN).mul_left (χ j)
  let gInt : ℤ → ℂ := fun n ↦
    (χ (n : ZMod N) * gaussSum χ ZMod.stdAddChar) *
      (Real.exp (-Real.pi * (n : ℝ) ^ 2 * (t / (N : ℝ))) : ℂ)
  have hsum_dft : HasSum gInt
      (∑ j : ZMod N, χ j * (HurwitzZeta.cosKernel (ZMod.toAddCircle j) (t / (N : ℝ)) : ℂ)) := by
    refine hsum_all.congr_fun (fun n ↦ ?_)
    dsimp [gInt]
    simp_rw [← mul_assoc, ← Finset.sum_mul, dft_chi_exp_sum hprim hsq n]
  rw [tsum_int_split hsum_dft]
  have hgauss : gaussSum χ ZMod.stdAddChar =
      DirichletCharacter.rootNumber χ * (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    unfold DirichletCharacter.rootNumber
    simp only [hev, ↓reduceIte, pow_zero, div_one]
    have hcpow : (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) = (N : ℂ) ^ (1 / 2 : ℂ) := by
      rw [Complex.ofReal_cpow hN.le]
      norm_num
    rw [hcpow]
    have hNhalf_ne : (N : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by
      rw [← hcpow]
      exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hN _).ne'
    exact (div_mul_cancel₀ _ hNhalf_ne).symm
  have hpos_sum : (∑' m : ℕ, gInt (m : ℤ)) =
      gaussSum χ ZMod.stdAddChar *
        ((∑' m : ℕ, (χ (m + 1 : ℕ)).re *
          Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ)) : ℝ) : ℂ) := by
    have hsh : HasSum (fun m : ℕ ↦ gaussSum χ ZMod.stdAddChar *
        (((χ (m + 1 : ℕ)).re *
          Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ)) : ℝ) : ℂ))
        (gaussSum χ ZMod.stdAddChar *
          ((∑' m : ℕ, (χ (m + 1 : ℕ)).re *
            Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ)) : ℝ) : ℂ)) :=
      ((Complex.hasSum_ofReal.mpr (summable_theta_even χ ht).hasSum)).mul_left _
    have hf0_zero : gInt ((0 : ℕ) : ℤ) = 0 := by simp [gInt, chi_zero_eq_zero hne]
    have hf0_hasSum : HasSum (fun m : ℕ ↦ gInt (m : ℤ)) (gaussSum χ ZMod.stdAddChar *
        ((∑' m : ℕ, (χ (m + 1 : ℕ)).re *
          Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ)) : ℝ) : ℂ)) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, hf0_zero, sub_zero]
      refine hsh.congr_fun (fun m ↦ ?_)
      set posIdx : ℤ := (m : ℤ) + 1
      change gInt posIdx = _
      dsimp [gInt]
      rw [Complex.ofReal_mul, chi_eq_ofReal_re hsq]
      have hchi_eq : χ (posIdx : ZMod N) = χ (m + 1 : ℕ) := by simp [posIdx]
      have hexp : -Real.pi * (posIdx : ℝ) ^ 2 * (t / (N : ℝ)) =
          -Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ) := by
        simp only [posIdx]
        push_cast
        ring
      rw [hchi_eq, hexp]
      ring
    exact hf0_hasSum.tsum_eq
  have hneg_sum : (∑' m : ℕ, gInt (-((m : ℤ) + 1))) =
      gaussSum χ ZMod.stdAddChar *
        ((∑' m : ℕ, (χ (m + 1 : ℕ)).re *
          Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ)) : ℝ) : ℂ) := by
    have hsh : HasSum (fun m : ℕ ↦ gaussSum χ ZMod.stdAddChar *
        (((χ (m + 1 : ℕ)).re *
          Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ)) : ℝ) : ℂ))
        (gaussSum χ ZMod.stdAddChar *
          ((∑' m : ℕ, (χ (m + 1 : ℕ)).re *
            Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ)) : ℝ) : ℂ)) :=
      ((Complex.hasSum_ofReal.mpr (summable_theta_even χ ht).hasSum)).mul_left _
    refine (hsh.congr_fun (fun m ↦ ?_)).tsum_eq
    set negIdx : ℤ := -((m : ℤ) + 1)
    dsimp [gInt]
    rw [Complex.ofReal_mul, chi_eq_ofReal_re hsq]
    have hchi_neg : χ (negIdx : ZMod N) = χ (m + 1 : ℕ) := by
      have hcast : (negIdx : ZMod N) = -((m + 1 : ℕ) : ZMod N) := by simp [negIdx]
      rw [hcast, hev.to_fun]
    have hexp : -Real.pi * (negIdx : ℝ) ^ 2 * (t / (N : ℝ)) =
        -Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ) := by
      simp only [negIdx]
      push_cast
      ring
    rw [hchi_neg, hexp]
    ring
  rw [hpos_sum, hneg_sum, hgauss]
  ring

/-- Character-weighted sum of `HurwitzZeta.sinKernel` at `t / N` for a primitive odd quadratic
Dirichlet character. -/
lemma sinKernel_sum_eq_theta_odd {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hne : χ ≠ 1)
    (hsq : χ * χ = 1) (hodd : χ.Odd) {t : ℝ} (ht : 0 < t) :
    (∑ j : ZMod N, χ j * (HurwitzZeta.sinKernel (ZMod.toAddCircle j) (t / (N : ℝ)) : ℂ)) =
      2 * DirichletCharacter.rootNumber χ * (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        ((∑' m : ℕ, ((m + 1 : ℝ) * (χ (m + 1 : ℕ)).re) *
          Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ)) : ℝ) : ℂ) := by
  classical
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have htN : 0 < t / (N : ℝ) := div_pos ht hN
  have hsum_all : HasSum (fun n : ℤ ↦ ∑ j : ZMod N,
      χ j * (-I * (n : ℂ) * cexp (2 * ↑Real.pi * I * (((j.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * (n : ℂ)) *
        (Real.exp (-Real.pi * (n : ℝ) ^ 2 * (t / (N : ℝ))) : ℂ)))
      (∑ j : ZMod N, χ j * (HurwitzZeta.sinKernel (ZMod.toAddCircle j) (t / (N : ℝ)) : ℂ)) := by
    refine hasSum_sum (fun j _ ↦ ?_)
    rw [ZMod.toAddCircle_apply]
    exact (HurwitzZeta.hasSum_int_sinKernel ((j.val : ℝ) / (N : ℝ)) htN).mul_left (χ j)
  have hgauss : gaussSum χ ZMod.stdAddChar =
      I * DirichletCharacter.rootNumber χ * (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    unfold DirichletCharacter.rootNumber
    have hnot : ¬ χ.Even := hodd.not_even
    simp only [hnot, ↓reduceIte, pow_one]
    have hcpow : (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) = (N : ℂ) ^ (1 / 2 : ℂ) := by
      rw [Complex.ofReal_cpow hN.le]
      norm_num
    rw [hcpow]
    have hNhalf_ne : (N : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by
      rw [← hcpow]
      exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hN _).ne'
    field_simp [hNhalf_ne, I_ne_zero]
  set C : ℂ := DirichletCharacter.rootNumber χ * (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)
  let gInt : ℤ → ℂ := fun n ↦
    C * ((n : ℂ) * χ (n : ZMod N) *
      (Real.exp (-Real.pi * (n : ℝ) ^ 2 * (t / (N : ℝ))) : ℂ))
  have hsum_dft : HasSum gInt
      (∑ j : ZMod N, χ j * (HurwitzZeta.sinKernel (ZMod.toAddCircle j) (t / (N : ℝ)) : ℂ)) := by
    refine hsum_all.congr_fun (fun n ↦ ?_)
    have hpull : (∑ j : ZMod N,
        χ j * (-I * (n : ℂ) * cexp (2 * ↑Real.pi * I * (((j.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * (n : ℂ)) *
          (Real.exp (-Real.pi * (n : ℝ) ^ 2 * (t / (N : ℝ))) : ℂ))) =
        (-I * (n : ℂ)) * (∑ j : ZMod N,
          χ j * cexp (2 * ↑Real.pi * I * (((j.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * (n : ℂ))) *
          (Real.exp (-Real.pi * (n : ℝ) ^ 2 * (t / (N : ℝ))) : ℂ) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ ↦ by ring)
    rw [hpull, dft_chi_exp_sum hprim hsq n, hgauss]
    dsimp [gInt]
    have halg : (-I * (n : ℂ)) *
        (χ (n : ZMod N) * (I * DirichletCharacter.rootNumber χ * (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ))) *
        (Real.exp (-Real.pi * (n : ℝ) ^ 2 * (t / (N : ℝ))) : ℂ) =
        (-I * I) * (C * ((n : ℂ) * χ (n : ZMod N) *
          (Real.exp (-Real.pi * (n : ℝ) ^ 2 * (t / (N : ℝ))) : ℂ))) := by
      simp only [C]
      ring
    rw [halg]
    simp
  rw [tsum_int_split hsum_dft]
  have hpos_sum : (∑' m : ℕ, gInt (m : ℤ)) =
      C * ((∑' m : ℕ, ((m + 1 : ℝ) * (χ (m + 1 : ℕ)).re) *
        Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ)) : ℝ) : ℂ) := by
    have hsh : HasSum (fun m : ℕ ↦ C *
        ((((m + 1 : ℝ) * (χ (m + 1 : ℕ)).re) *
          Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ)) : ℝ) : ℂ))
        (C * ((∑' m : ℕ, ((m + 1 : ℝ) * (χ (m + 1 : ℕ)).re) *
          Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ)) : ℝ) : ℂ)) :=
      ((Complex.hasSum_ofReal.mpr (summable_theta_odd χ ht).hasSum)).mul_left C
    have hf0_zero : gInt ((0 : ℕ) : ℤ) = 0 := by simp [gInt, chi_zero_eq_zero hne]
    have hf0_hasSum : HasSum (fun m : ℕ ↦ gInt (m : ℤ))
        (C * ((∑' m : ℕ, ((m + 1 : ℝ) * (χ (m + 1 : ℕ)).re) *
          Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ)) : ℝ) : ℂ)) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, hf0_zero, sub_zero]
      refine hsh.congr_fun (fun m ↦ ?_)
      set posIdx : ℤ := (m : ℤ) + 1
      change gInt posIdx = _
      dsimp [gInt]
      rw [Complex.ofReal_mul, Complex.ofReal_mul, chi_eq_ofReal_re hsq]
      have hchi_eq : χ (posIdx : ZMod N) = χ (m + 1 : ℕ) := by simp [posIdx]
      have hm_c : (posIdx : ℂ) = ((m + 1 : ℝ) : ℂ) := by simp [posIdx]
      have hexp : -Real.pi * (posIdx : ℝ) ^ 2 * (t / (N : ℝ)) =
          -Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ) := by
        simp only [posIdx]
        push_cast
        ring
      rw [hchi_eq, hm_c, hexp]
    exact hf0_hasSum.tsum_eq
  have hneg_sum : (∑' m : ℕ, gInt (-((m : ℤ) + 1))) =
      C * ((∑' m : ℕ, ((m + 1 : ℝ) * (χ (m + 1 : ℕ)).re) *
        Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ)) : ℝ) : ℂ) := by
    have hsh : HasSum (fun m : ℕ ↦ C *
        ((((m + 1 : ℝ) * (χ (m + 1 : ℕ)).re) *
          Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ)) : ℝ) : ℂ))
        (C * ((∑' m : ℕ, ((m + 1 : ℝ) * (χ (m + 1 : ℕ)).re) *
          Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ)) : ℝ) : ℂ)) :=
      ((Complex.hasSum_ofReal.mpr (summable_theta_odd χ ht).hasSum)).mul_left C
    refine (hsh.congr_fun (fun m ↦ ?_)).tsum_eq
    set negIdx : ℤ := -((m : ℤ) + 1)
    dsimp [gInt]
    rw [Complex.ofReal_mul, Complex.ofReal_mul, chi_eq_ofReal_re hsq]
    have hchi_neg : χ (negIdx : ZMod N) = -χ (m + 1 : ℕ) := by
      have hcast : (negIdx : ZMod N) = -((m + 1 : ℕ) : ZMod N) := by simp [negIdx]
      rw [hcast, hodd.to_fun]
    have hm_c : (negIdx : ℂ) = -((m + 1 : ℝ) : ℂ) := by
      simp only [negIdx]
      push_cast
      ring
    have hexp : -Real.pi * (negIdx : ℝ) ^ 2 * (t / (N : ℝ)) =
        -Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ) := by
      simp only [negIdx]
      push_cast
      ring
    rw [hchi_neg, hm_c, hexp]
    ring
  rw [hpos_sum, hneg_sum]
  simp only [C]
  ring

/-- Automorphy relation for the even Dirichlet theta function of a primitive quadratic character:
`θ_even(1 / t, χ) = rootNumber χ * t^(1/2) * θ_even(t, χ)`. -/
theorem theta_even_automorphy {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hne : χ ≠ 1)
    (hsq : χ * χ = 1) (hev : χ.Even) {t : ℝ} (ht : 0 < t) :
    ((∑' m : ℕ, (χ (m + 1 : ℕ)).re *
        Real.exp (-Real.pi * (1 / t) * ((m + 1 : ℝ) ^ 2) / (N : ℝ)) : ℝ) : ℂ) =
      DirichletCharacter.rootNumber χ * ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        ((∑' m : ℕ, (χ (m + 1 : ℕ)).re *
          Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ)) : ℝ) : ℂ) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have ht_inv : 0 < 1 / t := one_div_pos.mpr ht
  have h1 := congrArg (fun r : ℝ ↦ ((r / 2 : ℝ) : ℂ))
    (kernel_sum_even_eq_two_theta hne hev ht_inv).symm
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
    mul_div_cancel_left₀ _ (two_ne_zero' ℂ)] at h1
  rw [h1, Complex.ofReal_sum]
  simp_rw [Complex.ofReal_mul, chi_eq_ofReal_re hsq]
  have hfe : ∀ j : ZMod N,
      (HurwitzZeta.evenKernel (ZMod.toAddCircle j) ((N : ℝ) * (1 / t)) : ℂ) =
        (((t / (N : ℝ)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          (HurwitzZeta.cosKernel (ZMod.toAddCircle j) (t / (N : ℝ)) : ℂ) := by
    intro j
    rw [HurwitzZeta.evenKernel_functional_equation]
    have hrec : 1 / ((N : ℝ) * (1 / t)) = t / (N : ℝ) := by field_simp [hN.ne', ht.ne']
    have hrpow : 1 / (((N : ℝ) * (1 / t)) ^ (1 / 2 : ℝ)) = (t / (N : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [one_div (_ ^ _), ← Real.inv_rpow (mul_pos hN ht_inv).le]
      congr 1
      field_simp [hN.ne', ht.ne']
    rw [Complex.ofReal_mul, hrec, hrpow]
  have hpull_even : (∑ j : ZMod N,
      χ j * (HurwitzZeta.evenKernel (ZMod.toAddCircle j) ((N : ℝ) * (1 / t)) : ℂ)) =
      (((t / (N : ℝ)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        (∑ j : ZMod N, χ j * (HurwitzZeta.cosKernel (ZMod.toAddCircle j) (t / (N : ℝ)) : ℂ)) := by
    simp_rw [hfe]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ ↦ by ring)
  rw [hpull_even, cosKernel_sum_eq_theta_even hprim hne hsq hev ht]
  have hNrpow : ((t / (N : ℝ)) ^ (1 / 2 : ℝ)) * ((N : ℝ) ^ (1 / 2 : ℝ)) = t ^ (1 / 2 : ℝ) := by
    rw [← Real.mul_rpow (div_nonneg ht.le hN.le) hN.le, div_mul_cancel₀ _ hN.ne']
  have hNrpow_c : (((t / (N : ℝ)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) =
      ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, hNrpow]
  linear_combination (DirichletCharacter.rootNumber χ *
    ((∑' m : ℕ, (χ (m + 1 : ℕ)).re *
      Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ)) : ℝ) : ℂ)) * hNrpow_c

/-- Automorphy relation for the odd Dirichlet theta function of a primitive quadratic character:
`θ_odd(1 / t, χ) = rootNumber χ * t^(3/2) * θ_odd(t, χ)`. -/
theorem theta_odd_automorphy {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hne : χ ≠ 1)
    (hsq : χ * χ = 1) (hodd : χ.Odd) {t : ℝ} (ht : 0 < t) :
    ((∑' m : ℕ, ((m + 1 : ℝ) * (χ (m + 1 : ℕ)).re) *
        Real.exp (-Real.pi * (1 / t) * ((m + 1 : ℝ) ^ 2) / (N : ℝ)) : ℝ) : ℂ) =
      DirichletCharacter.rootNumber χ * ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
        ((∑' m : ℕ, ((m + 1 : ℝ) * (χ (m + 1 : ℕ)).re) *
          Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ)) : ℝ) : ℂ) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have ht_inv : 0 < 1 / t := one_div_pos.mpr ht
  have h1 := congrArg (fun r : ℝ ↦ (((N : ℝ) / 2 * r : ℝ) : ℂ))
    (kernel_sum_odd_eq_two_div_N_theta hne hodd ht_inv).symm
  have hcancel : ((N : ℝ) / 2) * (2 / (N : ℝ)) = 1 := by field_simp [hN.ne']
  rw [← mul_assoc, hcancel, one_mul] at h1
  rw [h1, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_ofNat, Complex.ofReal_sum]
  simp_rw [Complex.ofReal_mul, chi_eq_ofReal_re hsq]
  have hfe : ∀ j : ZMod N,
      (HurwitzZeta.oddKernel (ZMod.toAddCircle j) ((N : ℝ) * (1 / t)) : ℂ) =
        (((t / (N : ℝ)) ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
          (HurwitzZeta.sinKernel (ZMod.toAddCircle j) (t / (N : ℝ)) : ℂ) := by
    intro j
    rw [HurwitzZeta.oddKernel_functional_equation]
    have hrec : 1 / ((N : ℝ) * (1 / t)) = t / (N : ℝ) := by field_simp [hN.ne', ht.ne']
    have hrpow : 1 / (((N : ℝ) * (1 / t)) ^ (3 / 2 : ℝ)) = (t / (N : ℝ)) ^ (3 / 2 : ℝ) := by
      rw [one_div (_ ^ _), ← Real.inv_rpow (mul_pos hN ht_inv).le]
      congr 1
      field_simp [hN.ne', ht.ne']
    rw [Complex.ofReal_mul, hrec, hrpow]
  have hpull_odd : (∑ j : ZMod N,
      χ j * (HurwitzZeta.oddKernel (ZMod.toAddCircle j) ((N : ℝ) * (1 / t)) : ℂ)) =
      (((t / (N : ℝ)) ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
        (∑ j : ZMod N, χ j * (HurwitzZeta.sinKernel (ZMod.toAddCircle j) (t / (N : ℝ)) : ℂ)) := by
    simp_rw [hfe]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ ↦ by ring)
  rw [hpull_odd, sinKernel_sum_eq_theta_odd hprim hne hsq hodd ht]
  have hNrpow : ((N : ℝ) / 2) * ((t / (N : ℝ)) ^ (3 / 2 : ℝ)) * (2 * ((N : ℝ) ^ (1 / 2 : ℝ))) =
      t ^ (3 / 2 : ℝ) := by
    rw [Real.div_rpow ht.le hN.le]
    have hN32 : (N : ℝ) ^ (3 / 2 : ℝ) = (N : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_one_add' hN.le (by norm_num)]
      norm_num
    rw [hN32]
    have hN12_ne : (N : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hN _).ne'
    field_simp [hN.ne', hN12_ne]
  have hNrpow_c : ((N : ℂ) / 2) * (((t / (N : ℝ)) ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
      (2 * (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) = ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
    have := congrArg (fun x : ℝ ↦ (x : ℂ)) hNrpow
    simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_ofNat] using this
  linear_combination (DirichletCharacter.rootNumber χ *
    ((∑' m : ℕ, ((m + 1 : ℝ) * (χ (m + 1 : ℕ)).re) *
      Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ)) : ℝ) : ℂ)) * hNrpow_c

/-- Unconditional root-number theorem on the `θ_even(1, χ) ≠ 0` locus. -/
theorem rootNumber_eq_one_of_theta_even_one_ne_zero {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hne : χ ≠ 1)
    (hsq : χ * χ = 1) (hev : χ.Even)
    (h1ne : (∑' m : ℕ, (χ (m + 1 : ℕ)).re *
      Real.exp (-Real.pi * 1 * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) ≠ 0) :
    DirichletCharacter.rootNumber χ = 1 := by
  have haut := theta_even_automorphy hprim hne hsq hev zero_lt_one
  simp only [div_one, Real.one_rpow, Complex.ofReal_one, mul_one] at haut
  have hc_ne : ((∑' m : ℕ, (χ (m + 1 : ℕ)).re *
      Real.exp (-Real.pi * 1 * ((m + 1 : ℝ) ^ 2) / (N : ℝ)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr h1ne
  exact mul_right_cancel₀ hc_ne (by simpa [one_mul] using haut.symm)

/-- Unconditional root-number theorem on the `θ_odd(1, χ) ≠ 0` locus. -/
theorem rootNumber_eq_one_of_theta_odd_one_ne_zero {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hne : χ ≠ 1)
    (hsq : χ * χ = 1) (hodd : χ.Odd)
    (h1ne : (∑' m : ℕ, ((m + 1 : ℝ) * (χ (m + 1 : ℕ)).re) *
      Real.exp (-Real.pi * 1 * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) ≠ 0) :
    DirichletCharacter.rootNumber χ = 1 := by
  have haut := theta_odd_automorphy hprim hne hsq hodd zero_lt_one
  simp only [div_one, Real.one_rpow, Complex.ofReal_one, mul_one] at haut
  have hc_ne : ((∑' m : ℕ, ((m + 1 : ℝ) * (χ (m + 1 : ℕ)).re) *
      Real.exp (-Real.pi * 1 * ((m + 1 : ℝ) ^ 2) / (N : ℝ)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr h1ne
  exact mul_right_cancel₀ hc_ne (by simpa [one_mul] using haut.symm)

/-! ### Section 3: Exact Mellin-theta integral formula for `completed` and `centralEvenDerivative` -/

lemma isBigO_comp_pos_mul_atTop {f : ℝ → ℂ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ r : ℝ, f =O[atTop] (· ^ r)) (r : ℝ) :
    (fun t : ℝ ↦ f (c * t)) =O[atTop] (· ^ r) := by
  have htend : Tendsto (fun t : ℝ ↦ c * t) atTop atTop :=
    Filter.tendsto_id.const_mul_atTop hc
  have h1 : (fun t : ℝ ↦ f (c * t)) =O[atTop] (fun t : ℝ ↦ (c * t) ^ r) :=
    (hf r).comp_tendsto htend
  have h2 : (fun t : ℝ ↦ (c * t) ^ r) =O[atTop] (fun t : ℝ ↦ t ^ r) := by
    have heq : (fun t : ℝ ↦ (c * t) ^ r) =ᶠ[atTop] (fun t : ℝ ↦ c ^ r * t ^ r) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact Real.mul_rpow hc.le ht.le
    exact heq.isBigO.trans ((isBigO_refl (fun t : ℝ ↦ t ^ r) atTop).const_mul_left (c ^ r))
  exact h1.trans h2

lemma isBigO_comp_pos_mul_nhdsGT {f : ℝ → ℂ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ r : ℝ, f =O[𝓝[>] (0 : ℝ)] (· ^ r)) (r : ℝ) :
    (fun t : ℝ ↦ f (c * t)) =O[𝓝[>] (0 : ℝ)] (· ^ r) := by
  have htend : Tendsto (fun t : ℝ ↦ c * t) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc0 : Continuous (fun t : ℝ ↦ c * t) := continuous_const.mul continuous_id
      simpa only [mul_zero] using (hc0.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t (ht : 0 < t) ↦ mul_pos hc ht)
  have h1 : (fun t : ℝ ↦ f (c * t)) =O[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ (c * t) ^ r) :=
    (hf r).comp_tendsto htend
  have h2 : (fun t : ℝ ↦ (c * t) ^ r) =O[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ r) := by
    have heq : (fun t : ℝ ↦ (c * t) ^ r) =ᶠ[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ c ^ r * t ^ r) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact Real.mul_rpow hc.le ht.le
    exact heq.isBigO.trans ((isBigO_refl (fun t : ℝ ↦ t ^ r) (𝓝[>] (0 : ℝ))).const_mul_left (c ^ r))
  exact h1.trans h2

/-- Iterated differentiation under the Mellin integral for rapidly decaying kernels along
`z ↦ (z + c) / 2`. -/
theorem iteratedDeriv_mellin_affine {F : ℝ → ℂ}
    (hF_loc : LocallyIntegrableOn F (Set.Ioi 0))
    (hF_top : ∀ r : ℝ, F =O[atTop] (· ^ r))
    (hF_bot : ∀ r : ℝ, F =O[𝓝[>] (0 : ℝ)] (· ^ r))
    (c : ℂ) (k : ℕ) (s : ℂ) :
    MellinConvergent (fun t : ℝ ↦ ((Real.log t / 2) ^ k : ℝ) • F t) ((s + c) / 2) ∧
      iteratedDeriv k (fun z : ℂ ↦ mellin F ((z + c) / 2)) s =
        mellin (fun t : ℝ ↦ ((Real.log t / 2) ^ k : ℝ) • F t) ((s + c) / 2) := by
  have hFk_loc : ∀ n : ℕ,
      LocallyIntegrableOn (fun t : ℝ ↦ ((Real.log t / 2) ^ n : ℝ) • F t) (Set.Ioi 0) := by
    intro n
    refine hF_loc.continuousOn_smul isOpen_Ioi.isLocallyClosed ?_
    exact ((continuousOn_log.mono (subset_compl_singleton_iff.mpr self_notMem_Ioi)).div_const 2).pow n
  have hFk_top : ∀ n : ℕ, ∀ r : ℝ,
      (fun t : ℝ ↦ ((Real.log t / 2) ^ n : ℝ) • F t) =O[atTop] (· ^ r) := by
    intro n
    induction n with
    | zero =>
      intro r
      simpa only [pow_zero, one_smul] using hF_top r
    | succ n ih =>
      intro r
      have hprev : (fun t : ℝ ↦ ((Real.log t / 2) ^ n : ℝ) • F t) =O[atTop] (· ^ (-(-r + 1))) := by
        simpa [show -(-r + 1) = r - 1 by ring] using ih (r - 1)
      have hlog := isBigO_rpow_top_log_smul (a := -r + 1) (b := -r) (by linarith) hprev
      have hsmul : ((1 / 2 : ℝ) • fun t : ℝ ↦ Real.log t • (((Real.log t / 2) ^ n : ℝ) • F t)) =O[atTop]
          (fun x : ℝ ↦ x ^ r) := by
        simpa only [neg_neg] using hlog.const_smul_left (1 / 2 : ℝ)
      refine hsmul.congr' ?_ .rfl
      refine Eventually.of_forall (fun t ↦ ?_)
      simp only [Pi.smul_apply, smul_smul, pow_succ']
      congr 1
      ring
  have hFk_bot : ∀ n : ℕ, ∀ r : ℝ,
      (fun t : ℝ ↦ ((Real.log t / 2) ^ n : ℝ) • F t) =O[𝓝[>] (0 : ℝ)] (· ^ r) := by
    intro n
    induction n with
    | zero =>
      intro r
      simpa only [pow_zero, one_smul] using hF_bot r
    | succ n ih =>
      intro r
      have hprev : (fun t : ℝ ↦ ((Real.log t / 2) ^ n : ℝ) • F t) =O[𝓝[>] (0 : ℝ)] (· ^ (-(-r - 1))) := by
        simpa [show -(-r - 1) = r + 1 by ring] using ih (r + 1)
      have hlog := isBigO_rpow_zero_log_smul (a := -r - 1) (b := -r) (by linarith) hprev
      have hsmul : ((1 / 2 : ℝ) • fun t : ℝ ↦ Real.log t • (((Real.log t / 2) ^ n : ℝ) • F t)) =O[𝓝[>] (0 : ℝ)]
          (fun x : ℝ ↦ x ^ r) := by
        simpa only [neg_neg] using hlog.const_smul_left (1 / 2 : ℝ)
      refine hsmul.congr' ?_ .rfl
      refine Eventually.of_forall (fun t ↦ ?_)
      simp only [Pi.smul_apply, smul_smul, pow_succ']
      congr 1
      ring
  have hconv : ∀ n : ℕ, ∀ w : ℂ,
      MellinConvergent (fun t : ℝ ↦ ((Real.log t / 2) ^ n : ℝ) • F t) w := by
    intro n w
    exact mellinConvergent_of_isBigO_rpow (hFk_loc n)
      (hFk_top n (-(w.re + 1))) (by linarith)
      (hFk_bot n (-(w.re - 1))) (by linarith)
  refine ⟨hconv k ((s + c) / 2), ?_⟩
  revert s
  induction k with
  | zero =>
    intro s
    simp [iteratedDeriv_zero]
  | succ n ih =>
    intro s
    rw [iteratedDeriv_succ, funext ih]
    set w := (s + c) / 2
    have hm := (mellin_hasDerivAt_of_isBigO_rpow (hFk_loc n)
      (hFk_top n (-(w.re + 1))) (by linarith)
      (hFk_bot n (-(w.re - 1))) (by linarith)).2
    have haff : HasDerivAt (fun z : ℂ ↦ (z + c) / 2) (1 / 2 : ℂ) s := by
      simpa using ((hasDerivAt_id s).add_const c).div_const (2 : ℂ)
    have hcomp : deriv (fun x : ℂ ↦ mellin (fun t : ℝ ↦ ((Real.log t / 2) ^ n : ℝ) • F t) ((x + c) / 2)) s =
        mellin (fun t : ℝ ↦ Real.log t • (((Real.log t / 2) ^ n : ℝ) • F t)) w * (1 / 2 : ℂ) := by
      simpa only [Function.comp_def] using (hm.comp s haff).deriv
    rw [hcomp]
    have hmul : mellin (fun t : ℝ ↦ Real.log t • (((Real.log t / 2) ^ n : ℝ) • F t)) w * (1 / 2 : ℂ) =
        ((1 / 2 : ℝ) : ℂ) * mellin (fun t : ℝ ↦ Real.log t • (((Real.log t / 2) ^ n : ℝ) • F t)) w := by
      push_cast; ring
    rw [hmul, ← smul_eq_mul, ← mellin_const_smul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ ?_)
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      Complex.ofReal_pow, smul_eq_mul]
    ring

/-- Rapid decay and Mellin representation of `completed χ` for an even nontrivial quadratic character. -/
theorem completed_even_mellin {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hne : χ ≠ 1) (hev : χ.Even) :
    let K : ℝ → ℂ := fun t ↦ (1 / 2 : ℂ) *
      ∑ j : ZMod N, χ j * (HurwitzZeta.evenKernel (ZMod.toAddCircle j) ((N : ℝ) * t) : ℂ)
    LocallyIntegrableOn K (Set.Ioi 0) ∧
      (∀ r : ℝ, K =O[atTop] (· ^ r)) ∧
      (∀ r : ℝ, K =O[𝓝[>] (0 : ℝ)] (· ^ r)) ∧
      ∀ s : ℂ, completed χ s = mellin K ((s + 0) / 2) := by
  intro K
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_c_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let G : ℝ → ℂ := fun x ↦ (1 / 2 : ℂ) *
    ∑ j : ZMod N, χ j * (HurwitzZeta.evenKernel (ZMod.toAddCircle j) x : ℂ)
  have hK_cont : ContinuousOn K (Set.Ioi 0) := by
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun j _ ↦ continuousOn_const.mul ?_)
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    exact (HurwitzZeta.continuousOn_evenKernel (ZMod.toAddCircle j)).comp
      (continuous_const.mul continuous_id).continuousOn
      (fun t (ht : 0 < t) ↦ mul_pos hN ht)
  have hG_top : ∀ r : ℝ, G =O[atTop] (· ^ r) := by
    intro r
    have hsum_f0 : ∑ j : ZMod N, χ j * (HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f₀ = 0 := by
      refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      change χ j * (if ZMod.toAddCircle j = 0 then (1 : ℂ) else 0) = 0
      simp only [ZMod.toAddCircle_eq_zero]
      rcases eq_or_ne j 0 with rfl | hj
      · simp [chi_zero_eq_zero hne]
      · simp [hj]
    have hG_eq : G = fun x ↦ (1 / 2 : ℂ) *
        (∑ j ∈ Finset.univ, fun y : ℝ ↦
          χ j * ((HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f y -
            (HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f₀)) x := by
      ext x
      simp only [G, Finset.sum_apply, mul_sub, Finset.sum_sub_distrib, hsum_f0, sub_zero]
      rfl
    rw [hG_eq]
    refine (IsBigO.sum (s := Finset.univ) fun j _ ↦ ?_).const_mul_left (1 / 2 : ℂ)
    exact ((HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).hf_top r).const_mul_left (χ j)
  have hG_bot : ∀ r : ℝ, G =O[𝓝[>] (0 : ℝ)] (· ^ r) := by
    intro r
    have hsum_g0 : ∀ x : ℝ, ∑ j : ZMod N, χ j *
        (((HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).ε *
          ↑(x ^ (-(HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).k))) •
          (HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).g₀) = 0 := by
      intro x
      change ∑ j : ZMod N, χ j * (((1 : ℂ) * ↑(x ^ (-(1 / 2 : ℝ)))) • (1 : ℂ)) = 0
      rw [← Finset.sum_mul, chi_sum_eq_zero hne, zero_mul]
    have hG_eq : G = fun x ↦ (1 / 2 : ℂ) *
        (∑ j ∈ Finset.univ, fun y : ℝ ↦
          χ j * ((HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f y -
            (((HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).ε *
              ↑(y ^ (-(HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).k))) •
              (HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).g₀))) x := by
      ext x
      simp only [G, Finset.sum_apply, mul_sub, Finset.sum_sub_distrib, hsum_g0 x, sub_zero]
      rfl
    rw [hG_eq]
    refine (IsBigO.sum (s := Finset.univ) fun j _ ↦ ?_).const_mul_left (1 / 2 : ℂ)
    exact ((HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).hf_zero r).const_mul_left (χ j)
  refine ⟨hK_cont.locallyIntegrableOn measurableSet_Ioi,
    isBigO_comp_pos_mul_atTop hN hG_top,
    isBigO_comp_pos_mul_nhdsGT hN hG_bot,
    fun s ↦ ?_⟩
  unfold completed DirichletCharacter.completedLFunction
  rw [ZMod.completedLFunction_def_even hev.to_fun s]
  have hpoles : ∑ j : ZMod N, χ j * HurwitzZeta.completedHurwitzZetaEven (ZMod.toAddCircle j) s =
      ∑ j : ZMod N, χ j * HurwitzZeta.completedHurwitzZetaEven₀ (ZMod.toAddCircle j) s := by
    simp_rw [HurwitzZeta.completedHurwitzZetaEven_eq, mul_sub, Finset.sum_sub_distrib]
    have hp1 : ∑ j : ZMod N, χ j * ((if ZMod.toAddCircle j = 0 then (1 : ℂ) else 0) / s) = 0 := by
      refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      simp only [ZMod.toAddCircle_eq_zero]
      rcases eq_or_ne j 0 with rfl | hj
      · simp [chi_zero_eq_zero hne]
      · simp [hj]
    have hp2 : ∑ j : ZMod N, χ j * (1 / (1 - s)) = 0 := by
      rw [← Finset.sum_mul, chi_sum_eq_zero hne, zero_mul]
    rw [hp1, hp2, sub_zero, sub_zero]
  rw [hpoles]
  have hsum_mellin : ∑ j : ZMod N, χ j * HurwitzZeta.completedHurwitzZetaEven₀ (ZMod.toAddCircle j) s =
      mellin G (s / 2) := by
    simp only [HurwitzZeta.completedHurwitzZetaEven₀, WeakFEPair.Λ₀]
    have hint_j : ∀ j : ZMod N,
        IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s / 2 - 1) •
          (χ j * ((HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f_modif x / 2))) (Set.Ioi 0) := by
      intro j
      have hmc : MellinConvergent (HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f_modif (s / 2) :=
        ((HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).isStrongFEPair_toStrongFEPair.hasMellin (s / 2)).1
      have hmc' := (hasMellin_const_smul hmc (χ j / 2)).1
      refine hmc'.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
      simp only [smul_eq_mul]
      ring
    have hpull : ∀ j : ZMod N,
        χ j * (mellin (HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f_modif (s / 2) / 2) =
          ∫ x : ℝ in Set.Ioi 0, (x : ℂ) ^ (s / 2 - 1) •
            (χ j * ((HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f_modif x / 2)) := by
      intro j
      simp only [mellin, smul_eq_mul]
      rw [← integral_div, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ by ring)
    simp_rw [hpull]
    rw [← integral_finsetSum _ (fun j _ ↦ hint_j j)]
    unfold mellin
    refine integral_congr_ae ((ae_restrict_iff' measurableSet_Ioi).mpr ?_)
    filter_upwards [compl_mem_ae_iff.mpr (Subsingleton.measure_zero (s := {(1 : ℝ)}) (by simp) _)]
      with x (hx1 : x ≠ 1) (hx0 : 0 < x)
    simp only [← smul_sum]
    congr 1
    rcases lt_trichotomy x 1 with hlt | rfl | hgt
    · have hmod : ∀ j : ZMod N,
          (HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f_modif x =
            (HurwitzZeta.evenKernel (ZMod.toAddCircle j) x : ℂ) -
              ((1 : ℂ) * ↑(x ^ (-(1 / 2 : ℝ)))) • (1 : ℂ) := by
        intro j
        have hn1 : x ∉ Set.Ioi (1 : ℝ) := Set.notMem_Ioi.mpr hlt.le
        have hm2 : x ∈ Set.Ioo (0 : ℝ) 1 := Set.mem_Ioo.mpr ⟨hx0, hlt⟩
        rw [WeakFEPair.f_modif, Pi.add_apply, Set.indicator_of_notMem hn1,
          Set.indicator_of_mem hm2, zero_add]
        rfl
      simp_rw [hmod, sub_div, mul_sub, Finset.sum_sub_distrib]
      have hzero : ∑ j : ZMod N, χ j * ((((1 : ℂ) * ↑(x ^ (-(1 / 2 : ℝ)))) • (1 : ℂ)) / 2) = 0 := by
        rw [← Finset.sum_mul, chi_sum_eq_zero hne, zero_mul]
      rw [hzero, sub_zero]
      simp only [G, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ ↦ by ring)
    · exact absurd rfl hx1
    · have hmod : ∀ j : ZMod N,
          (HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f_modif x =
            (HurwitzZeta.evenKernel (ZMod.toAddCircle j) x : ℂ) -
              (if ZMod.toAddCircle j = 0 then (1 : ℂ) else 0) := by
        intro j
        have hm1 : x ∈ Set.Ioi (1 : ℝ) := Set.mem_Ioi.mpr hgt
        have hn2 : x ∉ Set.Ioo (0 : ℝ) 1 := Set.notMem_Ioo_of_ge hgt.le
        rw [WeakFEPair.f_modif, Pi.add_apply, Set.indicator_of_mem hm1,
          Set.indicator_of_notMem hn2, add_zero]
        rfl
      simp_rw [hmod, sub_div, mul_sub, Finset.sum_sub_distrib]
      have hzero : ∑ j : ZMod N, χ j * ((if ZMod.toAddCircle j = 0 then (1 : ℂ) else 0) / 2) = 0 := by
        refine Finset.sum_eq_zero (fun j _ ↦ ?_)
        simp only [ZMod.toAddCircle_eq_zero]
        rcases eq_or_ne j 0 with rfl | hj
        · simp [chi_zero_eq_zero hne]
        · simp [hj]
      rw [hzero, sub_zero]
      simp only [G, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ ↦ by ring)
  rw [hsum_mellin, add_zero]
  have hscale := mellin_comp_mul_left G (s / 2) hN
  change mellin K (s / 2) = ((N : ℝ) : ℂ) ^ (-(s / 2)) • mellin G (s / 2) at hscale
  simp only [Complex.ofReal_natCast, smul_eq_mul] at hscale
  have hGK : mellin G (s / 2) = (N : ℂ) ^ (s / 2) * mellin K (s / 2) := by
    rw [hscale, ← mul_assoc, ← Complex.cpow_add _ _ hN_c_ne, add_neg_cancel, Complex.cpow_zero, one_mul]
  rw [hGK]
  calc (N : ℂ) ^ (s / 2) * ((N : ℂ) ^ (-s) * ((N : ℂ) ^ (s / 2) * mellin K (s / 2)))
      = (((N : ℂ) ^ (s / 2) * (N : ℂ) ^ (-s)) * (N : ℂ) ^ (s / 2)) * mellin K (s / 2) := by ring
    _ = mellin K (s / 2) := by
          rw [← Complex.cpow_add _ _ hN_c_ne, ← Complex.cpow_add _ _ hN_c_ne]
          have hz : s / 2 + -s + s / 2 = 0 := by ring
          rw [hz, Complex.cpow_zero, one_mul]

/-- Rapid decay and Mellin representation of `completed χ` for an odd nontrivial quadratic character. -/
theorem completed_odd_mellin {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (_hne : χ ≠ 1) (hodd : χ.Odd) :
    let K : ℝ → ℂ := fun t ↦ ((N : ℂ) / 2) *
      ∑ j : ZMod N, χ j * (HurwitzZeta.oddKernel (ZMod.toAddCircle j) ((N : ℝ) * t) : ℂ)
    LocallyIntegrableOn K (Set.Ioi 0) ∧
      (∀ r : ℝ, K =O[atTop] (· ^ r)) ∧
      (∀ r : ℝ, K =O[𝓝[>] (0 : ℝ)] (· ^ r)) ∧
      ∀ s : ℂ, completed χ s =
        (((N : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * mellin K ((s + 1) / 2) := by
  intro K
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_c_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let G : ℝ → ℂ := fun x ↦ ((N : ℂ) / 2) *
    ∑ j : ZMod N, χ j * (HurwitzZeta.oddKernel (ZMod.toAddCircle j) x : ℂ)
  have hK_cont : ContinuousOn K (Set.Ioi 0) := by
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun j _ ↦ continuousOn_const.mul ?_)
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    exact (HurwitzZeta.continuousOn_oddKernel (ZMod.toAddCircle j)).comp
      (continuous_const.mul continuous_id).continuousOn
      (fun t (ht : 0 < t) ↦ mul_pos hN ht)
  have hG_top : ∀ r : ℝ, G =O[atTop] (· ^ r) := by
    intro r
    have hG_eq : G = fun x ↦ ((N : ℂ) / 2) *
        (∑ j ∈ Finset.univ, fun y : ℝ ↦
          χ j * (HurwitzZeta.oddKernel (ZMod.toAddCircle j) y : ℂ)) x := by
      ext x
      simp only [G, Finset.sum_apply]
    rw [hG_eq]
    refine (IsBigO.sum (s := Finset.univ) fun j _ ↦ ?_).const_mul_left ((N : ℂ) / 2)
    exact ((HurwitzZeta.isStrong_hurwitzOddFEPair (ZMod.toAddCircle j)).hf_top r).const_mul_left (χ j)
  have hG_bot : ∀ r : ℝ, G =O[𝓝[>] (0 : ℝ)] (· ^ r) := by
    intro r
    have hG_eq : G = fun x ↦ ((N : ℂ) / 2) *
        (∑ j ∈ Finset.univ, fun y : ℝ ↦
          χ j * (HurwitzZeta.oddKernel (ZMod.toAddCircle j) y : ℂ)) x := by
      ext x
      simp only [G, Finset.sum_apply]
    rw [hG_eq]
    refine (IsBigO.sum (s := Finset.univ) fun j _ ↦ ?_).const_mul_left ((N : ℂ) / 2)
    exact ((HurwitzZeta.isStrong_hurwitzOddFEPair (ZMod.toAddCircle j)).hf_zero r).const_mul_left (χ j)
  refine ⟨hK_cont.locallyIntegrableOn measurableSet_Ioi,
    isBigO_comp_pos_mul_atTop hN hG_top,
    isBigO_comp_pos_mul_nhdsGT hN hG_bot,
    fun s ↦ ?_⟩
  unfold completed DirichletCharacter.completedLFunction
  rw [ZMod.completedLFunction_def_odd hodd.to_fun s]
  have hsum_mellin : ∑ j : ZMod N, χ j * HurwitzZeta.completedHurwitzZetaOdd (ZMod.toAddCircle j) s =
      (1 / (N : ℂ)) * mellin G ((s + 1) / 2) := by
    simp only [HurwitzZeta.completedHurwitzZetaOdd,
      (HurwitzZeta.isStrong_hurwitzOddFEPair _).Λ_eq]
    have hint_j : ∀ j : ZMod N,
        IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ ((s + 1) / 2 - 1) •
          (χ j * ((HurwitzZeta.hurwitzOddFEPair (ZMod.toAddCircle j)).f x / 2))) (Set.Ioi 0) := by
      intro j
      have hmc : MellinConvergent (HurwitzZeta.hurwitzOddFEPair (ZMod.toAddCircle j)).f ((s + 1) / 2) :=
        ((HurwitzZeta.isStrong_hurwitzOddFEPair (ZMod.toAddCircle j)).hasMellin ((s + 1) / 2)).1
      have hmc' := (hasMellin_const_smul hmc (χ j / 2)).1
      refine hmc'.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
      simp only [smul_eq_mul]
      ring
    have hpull : ∀ j : ZMod N,
        χ j * (mellin (HurwitzZeta.hurwitzOddFEPair (ZMod.toAddCircle j)).f ((s + 1) / 2) / 2) =
          ∫ x : ℝ in Set.Ioi 0, (x : ℂ) ^ ((s + 1) / 2 - 1) •
            (χ j * ((HurwitzZeta.hurwitzOddFEPair (ZMod.toAddCircle j)).f x / 2)) := by
      intro j
      simp only [mellin, smul_eq_mul]
      rw [← integral_div, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ by ring)
    simp_rw [hpull]
    rw [← integral_finsetSum _ (fun j _ ↦ hint_j j)]
    unfold mellin
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ ?_)
    simp only [smul_eq_mul, G, HurwitzZeta.hurwitzOddFEPair_f, Function.comp_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    field_simp [hN_c_ne]
  rw [hsum_mellin]
  have hscale := mellin_comp_mul_left G ((s + 1) / 2) hN
  change mellin K ((s + 1) / 2) = ((N : ℝ) : ℂ) ^ (-((s + 1) / 2)) • mellin G ((s + 1) / 2) at hscale
  simp only [Complex.ofReal_natCast, smul_eq_mul] at hscale
  have hGK : mellin G ((s + 1) / 2) = (N : ℂ) ^ ((s + 1) / 2) * mellin K ((s + 1) / 2) := by
    rw [hscale, ← mul_assoc, ← Complex.cpow_add _ _ hN_c_ne, add_neg_cancel, Complex.cpow_zero, one_mul]
  rw [hGK]
  have hN_inv : (1 / (N : ℂ)) = (N : ℂ) ^ (-1 : ℂ) := by
    rw [one_div, Complex.cpow_neg_one]
  have hN_rpow : (((N : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = (N : ℂ) ^ (-(1 / 2 : ℂ)) := by
    rw [Complex.ofReal_cpow hN.le]
    norm_num
  rw [hN_inv, hN_rpow]
  calc (N : ℂ) ^ (s / 2) * ((N : ℂ) ^ (-s) * ((N : ℂ) ^ (-1 : ℂ) *
        ((N : ℂ) ^ ((s + 1) / 2) * mellin K ((s + 1) / 2))))
      = ((((N : ℂ) ^ (s / 2) * (N : ℂ) ^ (-s)) * (N : ℂ) ^ (-1 : ℂ)) * (N : ℂ) ^ ((s + 1) / 2)) *
          mellin K ((s + 1) / 2) := by ring
    _ = (N : ℂ) ^ (-(1 / 2 : ℂ)) * mellin K ((s + 1) / 2) := by
          rw [← Complex.cpow_add _ _ hN_c_ne, ← Complex.cpow_add _ _ hN_c_ne,
            ← Complex.cpow_add _ _ hN_c_ne]
          congr 2
          ring

/-- Unified folding of `(0, ∞)` Mellin even-log moments into `2 * ∫_{t > 1}` under automorphy
`θ(1 / t) = t^(2w) * θ(t)` for `t > 0`. -/
lemma mellin_fold_Ioi_one {θ : ℝ → ℝ} {w : ℝ} {m : ℕ}
    (hconv : MellinConvergent (fun t : ℝ ↦ ((Real.log t / 2) ^ (2 * m) : ℝ) • (θ t : ℂ)) (w : ℂ))
    (haut : ∀ t : ℝ, 0 < t → θ (1 / t) = (t ^ (2 * w)) * θ t) :
    IntegrableOn (fun t : ℝ ↦ θ t * (Real.log t / 2) ^ (2 * m) * t ^ (w - 1)) (Set.Ioi 1) ∧
      mellin (fun t : ℝ ↦ ((Real.log t / 2) ^ (2 * m) : ℝ) • (θ t : ℂ)) (w : ℂ) =
        ((2 * ∫ t : ℝ in Set.Ioi 1, θ t * (Real.log t / 2) ^ (2 * m) * t ^ (w - 1) : ℝ) : ℂ) := by
  have hint_c_Ioi0 : IntegrableOn (fun t : ℝ ↦
      (t : ℂ) ^ ((w : ℂ) - 1) • (((Real.log t / 2) ^ (2 * m) : ℝ) • (θ t : ℂ))) (Set.Ioi 0) := hconv
  have hint_c_eq : Set.EqOn (fun t : ℝ ↦
      (t : ℂ) ^ ((w : ℂ) - 1) • (((Real.log t / 2) ^ (2 * m) : ℝ) • (θ t : ℂ)))
      (fun t : ℝ ↦ ((θ t * (Real.log t / 2) ^ (2 * m) * t ^ (w - 1) : ℝ) : ℂ)) (Set.Ioi 0) := by
    intro t (ht : 0 < t)
    have hcpow : (t : ℂ) ^ ((w : ℂ) - 1) = ((t ^ (w - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow ht.le]
      push_cast
      rfl
    simp only [hcpow, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  have hint_c_real : IntegrableOn (fun t : ℝ ↦
      ((θ t * (Real.log t / 2) ^ (2 * m) * t ^ (w - 1) : ℝ) : ℂ)) (Set.Ioi 0) :=
    hint_c_Ioi0.congr_fun hint_c_eq measurableSet_Ioi
  have hint_r_Ioi0 : IntegrableOn (fun t : ℝ ↦
      θ t * (Real.log t / 2) ^ (2 * m) * t ^ (w - 1)) (Set.Ioi 0) :=
    hint_c_real.re
  have hint_r_Ioi1 : IntegrableOn (fun t : ℝ ↦
      θ t * (Real.log t / 2) ^ (2 * m) * t ^ (w - 1)) (Set.Ioi 1) :=
    hint_r_Ioi0.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  refine ⟨hint_r_Ioi1, ?_⟩
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    ext x
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hx
      exact (le_or_gt x 1).imp_left (fun h ↦ ⟨hx, h⟩)
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · exact zero_lt_one.trans hx
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) := Set.Ioc_disjoint_Ioi le_rfl
  unfold mellin
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
    (hint_c_Ioi0.mono_set Set.Ioc_subset_Ioi_self)
    (hint_c_Ioi0.mono_set (Set.Ioi_subset_Ioi zero_le_one)),
    integral_Ioc_eq_integral_Ioo]
  let hInd : ℝ → ℂ := (Set.Ioo (0 : ℝ) 1).indicator
    (fun u : ℝ ↦ ((Real.log u / 2) ^ (2 * m) : ℝ) • (θ u : ℂ))
  have hIoo_eq : (∫ u : ℝ in Set.Ioo 0 1,
      (u : ℂ) ^ ((w : ℂ) - 1) • (((Real.log u / 2) ^ (2 * m) : ℝ) • (θ u : ℂ))) =
      mellin hInd (w : ℂ) := by
    unfold mellin
    simp only [hInd, ← Set.indicator_smul, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self]
  have hinv := (mellin_comp_inv hInd (-(w : ℂ))).symm
  rw [neg_neg] at hinv
  have hLHS_eq : mellin (fun t : ℝ ↦ hInd t⁻¹) (-(w : ℂ)) =
      ∫ t : ℝ in Set.Ioi 1, (t : ℂ) ^ ((w : ℂ) - 1) •
        (((Real.log t / 2) ^ (2 * m) : ℝ) • (θ t : ℂ)) := by
    unfold mellin
    have hpt : Set.EqOn (fun t : ℝ ↦ (t : ℂ) ^ (-(w : ℂ) - 1) • hInd t⁻¹)
        ((Set.Ioi (1 : ℝ)).indicator (fun t : ℝ ↦ (t : ℂ) ^ ((w : ℂ) - 1) •
          (((Real.log t / 2) ^ (2 * m) : ℝ) • (θ t : ℂ)))) (Set.Ioi 0) := by
      intro t (ht : 0 < t)
      rcases le_or_gt t 1 with hle | hgt
      · have hnot1 : t ∉ Set.Ioi (1 : ℝ) := Set.notMem_Ioi.mpr hle
        have hnot2 : t⁻¹ ∉ Set.Ioo (0 : ℝ) 1 := by
          intro hmem
          have : 1 < t := (inv_lt_one₀ ht).mp hmem.2
          linarith
        simp [hInd, Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
      · have hmem1 : t ∈ Set.Ioi (1 : ℝ) := hgt
        have hmem2 : t⁻¹ ∈ Set.Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr ht, (inv_lt_one₀ ht).mpr hgt⟩
        simp only [hInd, Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2]
        have hrec : t⁻¹ = 1 / t := (one_div t).symm
        have hth : (θ t⁻¹ : ℂ) = ((t ^ (2 * w) : ℝ) : ℂ) * (θ t : ℂ) := by
          rw [hrec, haut t ht, Complex.ofReal_mul]
        have hlog : (Real.log t⁻¹ / 2) ^ (2 * m) = (Real.log t / 2) ^ (2 * m) := by
          rw [Real.log_inv, neg_div, pow_mul, pow_mul, neg_sq]
        have hcpow_nw : (t : ℂ) ^ (-(w : ℂ) - 1) * ((t ^ (2 * w) : ℝ) : ℂ) =
            (t : ℂ) ^ ((w : ℂ) - 1) := by
          rw [Complex.ofReal_cpow ht.le, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne')]
          congr 1
          push_cast
          ring
        rw [hlog, hth]
        simp only [Complex.real_smul, smul_eq_mul]
        linear_combination (((Real.log t / 2) ^ (2 * m) : ℝ) : ℂ) * (θ t : ℂ) * hcpow_nw
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi zero_le_one)]
  rw [hIoo_eq, hinv, hLHS_eq]
  have hint_eq1 : (∫ t : ℝ in Set.Ioi 1,
      (t : ℂ) ^ ((w : ℂ) - 1) • (((Real.log t / 2) ^ (2 * m) : ℝ) • (θ t : ℂ))) =
      ((∫ t : ℝ in Set.Ioi 1, θ t * (Real.log t / 2) ^ (2 * m) * t ^ (w - 1) : ℝ) : ℂ) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (hint_c_eq.mono (Set.Ioi_subset_Ioi zero_le_one)),
      integral_complex_ofReal]
  rw [hint_eq1]
  push_cast
  ring

/-- Exact Mellin-theta integral formula (Sheth and Voo Equation (2.3)) for `centralEvenDerivative`
of an even primitive quadratic Dirichlet character with `rootNumber χ = 1`. -/
theorem centralEvenDerivative_eq_theta_integral_even {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hne : χ ≠ 1)
    (hsq : χ * χ = 1) (hev : χ.Even) (hroot : DirichletCharacter.rootNumber χ = 1) (m : ℕ) :
    IntegrableOn (fun t : ℝ ↦
      (∑' k : ℕ, (χ (k + 1 : ℕ)).re * Real.exp (-Real.pi * t * ((k + 1 : ℝ) ^ 2) / (N : ℝ))) *
        (Real.log t / 2) ^ (2 * m) * t ^ (-(3 / 4 : ℝ))) (Set.Ioi 1) ∧
    centralEvenDerivative χ m =
      2 * ∫ t : ℝ in Set.Ioi (1 : ℝ),
        (∑' k : ℕ, (χ (k + 1 : ℕ)).re * Real.exp (-Real.pi * t * ((k + 1 : ℝ) ^ 2) / (N : ℝ))) *
          (Real.log t / 2) ^ (2 * m) * t ^ (-(3 / 4 : ℝ)) := by
  let K : ℝ → ℂ := fun t ↦ (1 / 2 : ℂ) *
    ∑ j : ZMod N, χ j * (HurwitzZeta.evenKernel (ZMod.toAddCircle j) ((N : ℝ) * t) : ℂ)
  have hcm : LocallyIntegrableOn K (Set.Ioi 0) ∧
      (∀ r : ℝ, K =O[atTop] (· ^ r)) ∧
      (∀ r : ℝ, K =O[𝓝[>] (0 : ℝ)] (· ^ r)) ∧
      ∀ s : ℂ, completed χ s = mellin K ((s + 0) / 2) := completed_even_mellin hne hev
  rcases hcm with ⟨hK_loc, hK_top, hK_bot, hcomp_eq⟩
  let θ : ℝ → ℝ := fun t ↦ if 0 < t then
    ∑' k : ℕ, (χ (k + 1 : ℕ)).re * Real.exp (-Real.pi * t * ((k + 1 : ℝ) ^ 2) / (N : ℝ))
  else 0
  have hKθ : ∀ t : ℝ, 0 < t → K t = (θ t : ℂ) := by
    intro t ht
    simp only [K, θ, if_pos ht]
    have h := congrArg (fun r : ℝ ↦ ((r / 2 : ℝ) : ℂ)) (kernel_sum_even_eq_two_theta hne hev ht)
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
      mul_div_cancel_left₀ _ (two_ne_zero' ℂ)] at h
    rw [← h, Complex.ofReal_sum]
    simp_rw [Complex.ofReal_mul, chi_eq_ofReal_re hsq]
    ring
  have hdiff := iteratedDeriv_mellin_affine hK_loc hK_top hK_bot 0 (2 * m) (1 / 2 : ℂ)
  have hw : ((1 / 2 : ℂ) + 0) / 2 = ((1 / 4 : ℝ) : ℂ) := by push_cast; norm_num
  have hconv_θ : MellinConvergent
      (fun t : ℝ ↦ ((Real.log t / 2) ^ (2 * m) : ℝ) • (θ t : ℂ)) ((1 / 4 : ℝ) : ℂ) := by
    have hc := hdiff.1
    rw [hw] at hc
    refine hc.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [hKθ t ht]
  have haut_θ : ∀ t : ℝ, 0 < t → θ (1 / t) = (t ^ (2 * (1 / 4 : ℝ))) * θ t := by
    intro t ht
    simp only [θ, if_pos ht, if_pos (one_div_pos.mpr ht)]
    have hc := theta_even_automorphy hprim hne hsq hev ht
    rw [hroot, one_mul, ← Complex.ofReal_mul] at hc
    have hr := Complex.ofReal_injective hc
    rw [hr]
    congr 2
    norm_num
  rcases mellin_fold_Ioi_one hconv_θ haut_θ with ⟨hint1, hfold⟩
  have hw_sub : (1 / 4 : ℝ) - 1 = -(3 / 4 : ℝ) := by norm_num
  have hint_final : IntegrableOn (fun t : ℝ ↦
      (∑' k : ℕ, (χ (k + 1 : ℕ)).re * Real.exp (-Real.pi * t * ((k + 1 : ℝ) ^ 2) / (N : ℝ))) *
        (Real.log t / 2) ^ (2 * m) * t ^ (-(3 / 4 : ℝ))) (Set.Ioi 1) := by
    refine hint1.congr_fun (fun t (ht : 1 < t) ↦ ?_) measurableSet_Ioi
    simp only [θ, if_pos (zero_lt_one.trans ht), hw_sub]
  refine ⟨hint_final, ?_⟩
  unfold centralEvenDerivative
  rw [funext hcomp_eq, hdiff.2, hw]
  have hmellin_eq : mellin (fun t : ℝ ↦ ((Real.log t / 2) ^ (2 * m) : ℝ) • K t) ((1 / 4 : ℝ) : ℂ) =
      mellin (fun t : ℝ ↦ ((Real.log t / 2) ^ (2 * m) : ℝ) • (θ t : ℂ)) ((1 / 4 : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t (ht : 0 < t) ↦ ?_)
    dsimp only
    rw [hKθ t ht]
  rw [hmellin_eq, hfold, Complex.ofReal_re]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi (fun t (ht : 1 < t) ↦ ?_)
  simp only [θ, if_pos (zero_lt_one.trans ht), hw_sub]

/-- Exact Mellin-theta integral formula (Sheth and Voo Equation (2.4)) for `centralEvenDerivative`
of an odd primitive quadratic Dirichlet character with `rootNumber χ = 1`. -/
theorem centralEvenDerivative_eq_theta_integral_odd {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hne : χ ≠ 1)
    (hsq : χ * χ = 1) (hodd : χ.Odd) (hroot : DirichletCharacter.rootNumber χ = 1) (m : ℕ) :
    IntegrableOn (fun t : ℝ ↦
      (∑' k : ℕ, ((k + 1 : ℝ) * (χ (k + 1 : ℕ)).re) *
        Real.exp (-Real.pi * t * ((k + 1 : ℝ) ^ 2) / (N : ℝ))) *
        (Real.log t / 2) ^ (2 * m) * t ^ (-(1 / 4 : ℝ))) (Set.Ioi 1) ∧
    centralEvenDerivative χ m =
      2 * ((N : ℝ) ^ (-(1 / 2 : ℝ))) * ∫ t : ℝ in Set.Ioi (1 : ℝ),
        (∑' k : ℕ, ((k + 1 : ℝ) * (χ (k + 1 : ℕ)).re) *
          Real.exp (-Real.pi * t * ((k + 1 : ℝ) ^ 2) / (N : ℝ))) *
          (Real.log t / 2) ^ (2 * m) * t ^ (-(1 / 4 : ℝ)) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  let K : ℝ → ℂ := fun t ↦ ((N : ℂ) / 2) *
    ∑ j : ZMod N, χ j * (HurwitzZeta.oddKernel (ZMod.toAddCircle j) ((N : ℝ) * t) : ℂ)
  have hcm : LocallyIntegrableOn K (Set.Ioi 0) ∧
      (∀ r : ℝ, K =O[atTop] (· ^ r)) ∧
      (∀ r : ℝ, K =O[𝓝[>] (0 : ℝ)] (· ^ r)) ∧
      ∀ s : ℂ, completed χ s =
        (((N : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * mellin K ((s + 1) / 2) :=
    completed_odd_mellin hne hodd
  rcases hcm with ⟨hK_loc, hK_top, hK_bot, hcomp_eq⟩
  let θ : ℝ → ℝ := fun t ↦ if 0 < t then
    ∑' k : ℕ, ((k + 1 : ℝ) * (χ (k + 1 : ℕ)).re) *
      Real.exp (-Real.pi * t * ((k + 1 : ℝ) ^ 2) / (N : ℝ))
  else 0
  have hKθ : ∀ t : ℝ, 0 < t → K t = (θ t : ℂ) := by
    intro t ht
    simp only [K, θ, if_pos ht]
    have h := congrArg (fun r : ℝ ↦ (((N : ℝ) / 2 * r : ℝ) : ℂ))
      (kernel_sum_odd_eq_two_div_N_theta hne hodd ht)
    have hcancel : ((N : ℝ) / 2) * (2 / (N : ℝ)) = 1 := by field_simp [hN.ne']
    rw [← mul_assoc, hcancel, one_mul] at h
    rw [← h, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_ofNat, Complex.ofReal_sum]
    simp_rw [Complex.ofReal_mul, chi_eq_ofReal_re hsq]
  have hdiff := iteratedDeriv_mellin_affine hK_loc hK_top hK_bot 1 (2 * m) (1 / 2 : ℂ)
  have hw : ((1 / 2 : ℂ) + 1) / 2 = ((3 / 4 : ℝ) : ℂ) := by push_cast; norm_num
  have hconv_θ : MellinConvergent
      (fun t : ℝ ↦ ((Real.log t / 2) ^ (2 * m) : ℝ) • (θ t : ℂ)) ((3 / 4 : ℝ) : ℂ) := by
    have hc := hdiff.1
    rw [hw] at hc
    refine hc.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [hKθ t ht]
  have haut_θ : ∀ t : ℝ, 0 < t → θ (1 / t) = (t ^ (2 * (3 / 4 : ℝ))) * θ t := by
    intro t ht
    simp only [θ, if_pos ht, if_pos (one_div_pos.mpr ht)]
    have hc := theta_odd_automorphy hprim hne hsq hodd ht
    rw [hroot, one_mul, ← Complex.ofReal_mul] at hc
    have hr := Complex.ofReal_injective hc
    rw [hr]
    congr 2
    norm_num
  rcases mellin_fold_Ioi_one hconv_θ haut_θ with ⟨hint1, hfold⟩
  have hw_sub : (3 / 4 : ℝ) - 1 = -(1 / 4 : ℝ) := by norm_num
  have hint_final : IntegrableOn (fun t : ℝ ↦
      (∑' k : ℕ, ((k + 1 : ℝ) * (χ (k + 1 : ℕ)).re) *
        Real.exp (-Real.pi * t * ((k + 1 : ℝ) ^ 2) / (N : ℝ))) *
        (Real.log t / 2) ^ (2 * m) * t ^ (-(1 / 4 : ℝ))) (Set.Ioi 1) := by
    refine hint1.congr_fun (fun t (ht : 1 < t) ↦ ?_) measurableSet_Ioi
    simp only [θ, if_pos (zero_lt_one.trans ht), hw_sub]
  refine ⟨hint_final, ?_⟩
  unfold centralEvenDerivative
  rw [funext hcomp_eq, iteratedDeriv_const_mul_field, hdiff.2, hw]
  have hmellin_eq : mellin (fun t : ℝ ↦ ((Real.log t / 2) ^ (2 * m) : ℝ) • K t) ((3 / 4 : ℝ) : ℂ) =
      mellin (fun t : ℝ ↦ ((Real.log t / 2) ^ (2 * m) : ℝ) • (θ t : ℂ)) ((3 / 4 : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t (ht : 0 < t) ↦ ?_)
    dsimp only
    rw [hKθ t ht]
  rw [hmellin_eq, hfold, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hint_eq : (∫ t : ℝ in Set.Ioi 1, θ t * (Real.log t / 2) ^ (2 * m) * t ^ ((3 / 4 : ℝ) - 1)) =
      ∫ t : ℝ in Set.Ioi 1,
        (∑' k : ℕ, ((k + 1 : ℝ) * (χ (k + 1 : ℕ)).re) *
          Real.exp (-Real.pi * t * ((k + 1 : ℝ) ^ 2) / (N : ℝ))) *
          (Real.log t / 2) ^ (2 * m) * t ^ (-(1 / 4 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t (ht : 1 < t) ↦ ?_)
    simp only [θ, if_pos (zero_lt_one.trans ht), hw_sub]
  rw [hint_eq]
  ring

/-- Discrete convexity of logarithmic moments `I m = ∫_{t > 1} W(t) (log t / 2)^(2m)` for any
nonnegative integrable weight `W ≥ 0` on `(1, ∞)`: the second differences equal
`∫_{t > 1} W(t) (log t / 2)^(2m) ((log t / 2)^2 - 1)^2 ≥ 0`, so first differences are monotone
and at most one turning point occurs. -/
theorem moment_at_most_one_turn_of_nonneg {W : ℝ → ℝ}
    (hint : ∀ m : ℕ, IntegrableOn (fun t : ℝ ↦ W t * (Real.log t / 2) ^ (2 * m)) (Ioi 1))
    (hnonneg : ∀ t : ℝ, 1 < t → 0 ≤ W t) :
    ∀ i j : ℕ, i < j →
      (∫ t : ℝ in Ioi 1, W t * (Real.log t / 2) ^ (2 * i)) <
        (∫ t : ℝ in Ioi 1, W t * (Real.log t / 2) ^ (2 * (i + 1))) →
      (∫ t : ℝ in Ioi 1, W t * (Real.log t / 2) ^ (2 * j)) ≤
        (∫ t : ℝ in Ioi 1, W t * (Real.log t / 2) ^ (2 * (j + 1))) := by
  let a : ℕ → ℝ := fun m ↦ ∫ t : ℝ in Ioi 1, W t * (Real.log t / 2) ^ (2 * m)
  let Δ : ℕ → ℝ := fun m ↦ a (m + 1) - a m
  have hmono : Monotone Δ := by
    refine monotone_nat_of_le_succ (fun m ↦ ?_)
    suffices hdiff_nonneg : 0 ≤ Δ (m + 1) - Δ m by linarith
    have hcalc : Δ (m + 1) - Δ m =
        ∫ t : ℝ in Ioi 1,
          W t * (Real.log t / 2) ^ (2 * m) * ((Real.log t / 2) ^ 2 - 1) ^ 2 := by
      dsimp [Δ, a]
      have hd1 : IntegrableOn (fun t : ℝ ↦
          W t * (Real.log t / 2) ^ (2 * (m + 2)) - W t * (Real.log t / 2) ^ (2 * (m + 1))) (Ioi 1) :=
        (hint (m + 2)).sub (hint (m + 1))
      have hd2 : IntegrableOn (fun t : ℝ ↦
          W t * (Real.log t / 2) ^ (2 * (m + 1)) - W t * (Real.log t / 2) ^ (2 * m)) (Ioi 1) :=
        (hint (m + 1)).sub (hint m)
      rw [← integral_sub (hint (m + 2)) (hint (m + 1)),
        ← integral_sub (hint (m + 1)) (hint m),
        ← integral_sub hd1 hd2]
      refine setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ ?_)
      have hp1 : (Real.log t / 2) ^ (2 * (m + 1)) =
          (Real.log t / 2) ^ (2 * m) * (Real.log t / 2) ^ 2 := by
        rw [← pow_add]; rfl
      have hp2 : (Real.log t / 2) ^ (2 * (m + 2)) =
          (Real.log t / 2) ^ (2 * m) * ((Real.log t / 2) ^ 2) ^ 2 := by
        rw [← pow_mul, ← pow_add]; rfl
      rw [hp1, hp2]
      ring
    rw [hcalc]
    refine setIntegral_nonneg measurableSet_Ioi (fun t (ht : 1 < t) ↦ ?_)
    exact mul_nonneg (mul_nonneg (hnonneg t ht) (pow_nonneg (by
      exact div_nonneg (Real.log_nonneg ht.le) zero_le_two) _)) (sq_nonneg _)
  intro i j hij hinc
  have hΔi : 0 < Δ i := sub_pos.mpr hinc
  have hΔj : 0 ≤ Δ j := hΔi.le.trans (hmono hij.le)
  exact sub_nonneg.mp hΔj

/-- Eventual strict increase (`∃ M, ∀ m ≥ M, I m < I (m + 1)`) for logarithmic moments of ANY
continuous weight `W` on `(0, ∞)` that is nonnegative for `t ≥ T ≥ e^2` and bounded below by
`c₀ > 0` on `[e^2 * T, e^4 * T]`, regardless of negative oscillations of `W` on `[1, T]`. -/
theorem moment_eventually_strictly_increasing {W : ℝ → ℝ} {T c₀ : ℝ}
    (hint : ∀ m : ℕ, IntegrableOn (fun t : ℝ ↦ W t * (Real.log t / 2) ^ (2 * m)) (Ioi 1))
    (hW_cont : ContinuousOn W (Ioi 0))
    (hT_ge : Real.exp 2 ≤ T)
    (hW_tail : ∀ t : ℝ, T ≤ t → 0 ≤ W t)
    (hc₀_pos : 0 < c₀)
    (hW_box : ∀ t : ℝ, Real.exp 2 * T ≤ t → t ≤ Real.exp 4 * T → c₀ ≤ W t) :
    ∃ M : ℕ, ∀ m ≥ M,
      (∫ t : ℝ in Ioi 1, W t * (Real.log t / 2) ^ (2 * m)) <
        (∫ t : ℝ in Ioi 1, W t * (Real.log t / 2) ^ (2 * (m + 1))) := by
  have he2_gt1 : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.mpr zero_lt_two
  have hT_gt1 : (1 : ℝ) < T := he2_gt1.trans_le hT_ge
  have hT_pos : (0 : ℝ) < T := zero_lt_one.trans hT_gt1
  -- Compactness bound on Icc 1 T ⊆ Ioi 0
  have hsub_Icc : Set.Icc (1 : ℝ) T ⊆ Set.Ioi 0 := fun t ht ↦ zero_lt_one.trans_le ht.1
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hW_cont.mono hsub_Icc)
  let B' : ℝ := max B 0
  have hB'_nonneg : 0 ≤ B' := le_max_right B 0
  have hW_le_B' : ∀ t ∈ Set.Ioc (1 : ℝ) T, ‖W t‖ ≤ B' := fun t ht ↦
    (hB t ⟨ht.1.le, ht.2⟩).trans (le_max_left B 0)
  set U₀ : ℝ := Real.log T / 2
  have hU₀_ge1 : 1 ≤ U₀ := by
    dsimp [U₀]
    have hlogT : 2 ≤ Real.log T := by
      rw [← Real.log_exp 2]
      exact Real.log_le_log (Real.exp_pos 2) hT_ge
    linarith
  have hU₀_pos : 0 < U₀ := zero_lt_one.trans_le hU₀_ge1
  set U₁ : ℝ := U₀ + 1
  have hU₁_ge2 : 2 ≤ U₁ := by linarith
  have hratio_gt1 : 1 < (U₁ ^ 2) / (U₀ ^ 2) := by
    rw [one_lt_div (sq_pos_of_pos hU₀_pos)]
    nlinarith
  have he2T_lt_e4T : Real.exp 2 * T < Real.exp 4 * T := by
    have : Real.exp 2 < Real.exp 4 := Real.exp_lt_exp.mpr (by norm_num)
    exact mul_lt_mul_of_pos_right this hT_pos
  have hT_lt_e2T : T < Real.exp 2 * T := lt_mul_of_one_lt_left hT_pos he2_gt1
  set C_pos : ℝ := (Real.exp 4 * T - Real.exp 2 * T) * (3 * c₀)
  have hC_pos : 0 < C_pos := by
    dsimp [C_pos]
    have hlen : 0 < Real.exp 4 * T - Real.exp 2 * T := sub_pos.mpr he2T_lt_e4T
    positivity
  set C_neg : ℝ := B' * (U₀ ^ 2 + 1) * (T - 1) + 1
  have hC_neg_pos : 0 < C_neg := by
    have h1 : 0 ≤ B' * (U₀ ^ 2 + 1) * (T - 1) :=
      mul_nonneg (mul_nonneg hB'_nonneg (by positivity)) (sub_nonneg.mpr hT_gt1.le)
    linarith
  -- Choose M so ((U₁^2 / U₀^2) ^ m) > C_neg / C_pos for all m ≥ M
  have htend := tendsto_pow_atTop_atTop_of_one_lt hratio_gt1
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp htend (C_neg / C_pos))
  refine ⟨M, fun m hm ↦ ?_⟩
  suffices hdiff_pos : 0 < (∫ t : ℝ in Ioi 1, W t * (Real.log t / 2) ^ (2 * (m + 1))) -
      (∫ t : ℝ in Ioi 1, W t * (Real.log t / 2) ^ (2 * m)) by linarith
  let gm : ℝ → ℝ := fun t ↦
    W t * ((Real.log t / 2) ^ (2 * (m + 1)) - (Real.log t / 2) ^ (2 * m))
  have hgm_int : IntegrableOn gm (Ioi 1) := by
    have hsub := (hint (m + 1)).sub (hint m)
    refine hsub.congr_fun (fun t _ ↦ by dsimp [gm]; ring) measurableSet_Ioi
  have hint_sub : (∫ t : ℝ in Ioi 1, W t * (Real.log t / 2) ^ (2 * (m + 1))) -
      (∫ t : ℝ in Ioi 1, W t * (Real.log t / 2) ^ (2 * m)) = ∫ t : ℝ in Ioi 1, gm t := by
    rw [← integral_sub (hint (m + 1)) (hint m)]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ by dsimp [gm]; ring)
  rw [hint_sub]
  have hsplit : Set.Ioi (1 : ℝ) = Set.Ioc 1 T ∪ Set.Ioi T := by
    ext x
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hx
      exact (le_or_gt x T).imp_left (fun h ↦ ⟨hx, h⟩)
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · exact hT_gt1.trans hx
  have hdisj : Disjoint (Set.Ioc (1 : ℝ) T) (Set.Ioi T) := Set.Ioc_disjoint_Ioi le_rfl
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
    (hgm_int.mono_set Set.Ioc_subset_Ioi_self)
    (hgm_int.mono_set (Set.Ioi_subset_Ioi hT_gt1.le))]
  -- Bound 1: |∫_{Ioc 1 T} gm| ≤ B' * (U₀^2 + 1) * (U₀^2)^m * (T - 1)
  have hhead_norm : ‖∫ t : ℝ in Set.Ioc 1 T, gm t‖ ≤
      B' * (U₀ ^ 2 + 1) * (U₀ ^ 2) ^ m * (T - 1) := by
    have hpt : ∀ t ∈ Set.Ioc (1 : ℝ) T,
        ‖gm t‖ ≤ B' * (U₀ ^ 2 + 1) * (U₀ ^ 2) ^ m := by
      intro t ht
      rw [Real.norm_eq_abs]
      dsimp only [gm]
      rw [abs_mul]
      have hw_le : |W t| ≤ B' := by simpa [Real.norm_eq_abs] using hW_le_B' t ht
      have hu_nonneg : 0 ≤ Real.log t / 2 := div_nonneg (Real.log_nonneg ht.1.le) zero_le_two
      have hu_le : Real.log t / 2 ≤ U₀ := by
        dsimp [U₀]
        exact div_le_div_of_nonneg_right (Real.log_le_log (zero_lt_one.trans ht.1) ht.2) zero_le_two
      have hpow_m : (Real.log t / 2) ^ (2 * m) ≤ (U₀ ^ 2) ^ m := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hu_nonneg hu_le 2) m
      have hpow_m1 : (Real.log t / 2) ^ (2 * (m + 1)) ≤ U₀ ^ 2 * (U₀ ^ 2) ^ m := by
        have h1 : (Real.log t / 2) ^ (2 * (m + 1)) =
            (Real.log t / 2) ^ 2 * (Real.log t / 2) ^ (2 * m) := by
          rw [← pow_add]; congr 1; omega
        rw [h1]
        exact mul_le_mul (pow_le_pow_left₀ hu_nonneg hu_le 2) hpow_m
          (pow_nonneg hu_nonneg _) (sq_nonneg U₀)
      have habs_diff : |(Real.log t / 2) ^ (2 * (m + 1)) - (Real.log t / 2) ^ (2 * m)| ≤
          (U₀ ^ 2 + 1) * (U₀ ^ 2) ^ m := by
        have h1 := abs_sub ((Real.log t / 2) ^ (2 * (m + 1))) ((Real.log t / 2) ^ (2 * m))
        rw [abs_of_nonneg (pow_nonneg hu_nonneg _), abs_of_nonneg (pow_nonneg hu_nonneg _)] at h1
        linarith
      calc |W t| * |(Real.log t / 2) ^ (2 * (m + 1)) - (Real.log t / 2) ^ (2 * m)|
          ≤ B' * ((U₀ ^ 2 + 1) * (U₀ ^ 2) ^ m) :=
            mul_le_mul hw_le habs_diff (abs_nonneg _) hB'_nonneg
        _ = B' * (U₀ ^ 2 + 1) * (U₀ ^ 2) ^ m := by ring
    have hvol : volume.real (Set.Ioc (1 : ℝ) T) = T - 1 := Real.volume_real_Ioc_of_le hT_gt1.le
    calc ‖∫ t : ℝ in Set.Ioc 1 T, gm t‖
        ≤ (B' * (U₀ ^ 2 + 1) * (U₀ ^ 2) ^ m) * volume.real (Set.Ioc (1 : ℝ) T) :=
          norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top hpt
      _ = B' * (U₀ ^ 2 + 1) * (U₀ ^ 2) ^ m * (T - 1) := by rw [hvol]
  have hhead_ge : -(B' * (U₀ ^ 2 + 1) * (U₀ ^ 2) ^ m * (T - 1)) ≤ ∫ t : ℝ in Set.Ioc 1 T, gm t := by
    rw [Real.norm_eq_abs] at hhead_norm
    exact (abs_le.mp hhead_norm).1
  -- Bound 2: ∫_{Ioi T} gm ≥ ∫_{Ioc (e^2 T) (e^4 T)} gm ≥ C_pos * (U₁^2)^m
  have hgm_nonneg_tail : ∀ t ∈ Set.Ioi T, 0 ≤ gm t := by
    intro t (ht : T < t)
    dsimp [gm]
    have hu_ge1 : 1 ≤ Real.log t / 2 := by
      have : U₀ ≤ Real.log t / 2 :=
        div_le_div_of_nonneg_right (Real.log_le_log hT_pos ht.le) zero_le_two
      exact hU₀_ge1.trans this
    have hfac : (Real.log t / 2) ^ (2 * (m + 1)) - (Real.log t / 2) ^ (2 * m) =
        (Real.log t / 2) ^ (2 * m) * ((Real.log t / 2) ^ 2 - 1) := by
      have hp : (Real.log t / 2) ^ (2 * (m + 1)) =
          (Real.log t / 2) ^ (2 * m) * (Real.log t / 2) ^ 2 := by
        rw [← pow_add]; rfl
      rw [hp]; ring
    rw [hfac]
    have hsq_ge1 : 0 ≤ (Real.log t / 2) ^ 2 - 1 := by nlinarith
    exact mul_nonneg (hW_tail t ht.le) (mul_nonneg (pow_nonneg (by linarith) _) hsq_ge1)
  have hbox_sub : Set.Ioc (Real.exp 2 * T) (Real.exp 4 * T) ⊆ Set.Ioi T :=
    fun t ht ↦ hT_lt_e2T.trans ht.1
  have htail_ge_box : (∫ t : ℝ in Set.Ioc (Real.exp 2 * T) (Real.exp 4 * T), gm t) ≤
      ∫ t : ℝ in Set.Ioi T, gm t := by
    refine setIntegral_mono_set (hgm_int.mono_set (Set.Ioi_subset_Ioi hT_gt1.le)) ?_ hbox_sub.eventuallyLE
    exact (ae_restrict_mem measurableSet_Ioi).mono hgm_nonneg_tail
  have hbox_ge_const : C_pos * (U₁ ^ 2) ^ m ≤
      ∫ t : ℝ in Set.Ioc (Real.exp 2 * T) (Real.exp 4 * T), gm t := by
    have hpt_box : ∀ t ∈ Set.Ioc (Real.exp 2 * T) (Real.exp 4 * T),
        (3 * c₀) * (U₁ ^ 2) ^ m ≤ gm t := by
      intro t ht
      dsimp [gm]
      have hw_ge : c₀ ≤ W t := hW_box t ht.1.le ht.2
      have hu_ge_U1 : U₁ ≤ Real.log t / 2 := by
        have hlog_e2T : Real.log (Real.exp 2 * T) / 2 = U₁ := by
          rw [Real.log_mul (Real.exp_pos 2).ne' hT_pos.ne', Real.log_exp]
          dsimp [U₁, U₀]; ring
        rw [← hlog_e2T]
        exact div_le_div_of_nonneg_right
          (Real.log_le_log (mul_pos (Real.exp_pos 2) hT_pos) ht.1.le) zero_le_two
      have hfac : (Real.log t / 2) ^ (2 * (m + 1)) - (Real.log t / 2) ^ (2 * m) =
          (Real.log t / 2) ^ (2 * m) * ((Real.log t / 2) ^ 2 - 1) := by
        have hp : (Real.log t / 2) ^ (2 * (m + 1)) =
            (Real.log t / 2) ^ (2 * m) * (Real.log t / 2) ^ 2 := by
          rw [← pow_add]; rfl
        rw [hp]; ring
      rw [hfac]
      have hsq_ge3 : 3 ≤ (Real.log t / 2) ^ 2 - 1 := by nlinarith
      have hpow_ge : (U₁ ^ 2) ^ m ≤ (Real.log t / 2) ^ (2 * m) := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (sq_nonneg _)
          (pow_le_pow_left₀ (by linarith) hu_ge_U1 2) m
      calc (3 * c₀) * (U₁ ^ 2) ^ m
          = c₀ * ((U₁ ^ 2) ^ m * 3) := by ring
        _ ≤ W t * ((Real.log t / 2) ^ (2 * m) * ((Real.log t / 2) ^ 2 - 1)) := by
            refine mul_le_mul hw_ge (mul_le_mul hpow_ge hsq_ge3 zero_le_three
              (pow_nonneg (by linarith) _)) (by positivity) (hc₀_pos.le.trans hw_ge)
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ (3 * c₀) * (U₁ ^ 2) ^ m)
        (Set.Ioc (Real.exp 2 * T) (Real.exp 4 * T)) :=
      integrableOn_const measure_Ioc_lt_top.ne
    have hmono := setIntegral_mono_on hconst_int
      (hgm_int.mono_set (hbox_sub.trans (Set.Ioi_subset_Ioi hT_gt1.le)))
      measurableSet_Ioc hpt_box
    rw [setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le he2T_lt_e4T.le] at hmono
    calc C_pos * (U₁ ^ 2) ^ m
        = (Real.exp 4 * T - Real.exp 2 * T) * ((3 * c₀) * (U₁ ^ 2) ^ m) := by
          dsimp [C_pos]; ring
      _ ≤ ∫ t : ℝ in Set.Ioc (Real.exp 2 * T) (Real.exp 4 * T), gm t := hmono
  -- Combine head and tail using m ≥ M
  have hM_ineq : C_neg / C_pos ≤ ((U₁ ^ 2) / (U₀ ^ 2)) ^ m := hM m hm
  rw [div_pow, div_le_div_iff₀ hC_pos (pow_pos (sq_pos_of_pos hU₀_pos) m)] at hM_ineq
  have hstrict : B' * (U₀ ^ 2 + 1) * (U₀ ^ 2) ^ m * (T - 1) < C_pos * (U₁ ^ 2) ^ m := by
    have h1 : B' * (U₀ ^ 2 + 1) * (U₀ ^ 2) ^ m * (T - 1) < C_neg * (U₀ ^ 2) ^ m := by
      have hp : 0 < (U₀ ^ 2) ^ m := pow_pos (sq_pos_of_pos hU₀_pos) m
      dsimp [C_neg]
      nlinarith
    linarith
  linarith [hhead_ge, htail_ge_box, hbox_ge_const, hstrict]

lemma continuousOn_theta_even {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hne : χ ≠ 1) (hev : χ.Even) :
    ContinuousOn (fun t : ℝ ↦
      ∑' m : ℕ, (χ (m + 1 : ℕ)).re * Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ)))
      (Ioi 0) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hcont_kern : ContinuousOn (fun t : ℝ ↦ (1 / 2 : ℝ) *
      ∑ j : ZMod N, (χ j).re * HurwitzZeta.evenKernel (ZMod.toAddCircle j) ((N : ℝ) * t)) (Ioi 0) := by
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun j _ ↦ continuousOn_const.mul ?_)
    exact (HurwitzZeta.continuousOn_evenKernel (ZMod.toAddCircle j)).comp
      (continuous_const.mul continuous_id).continuousOn
      (fun t (ht : 0 < t) ↦ mul_pos hN ht)
  refine hcont_kern.congr (fun t (ht : 0 < t) ↦ ?_)
  dsimp only
  rw [kernel_sum_even_eq_two_theta hne hev ht]
  ring

lemma continuousOn_theta_odd {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hne : χ ≠ 1) (hodd : χ.Odd) :
    ContinuousOn (fun t : ℝ ↦
      ∑' m : ℕ, ((m + 1 : ℝ) * (χ (m + 1 : ℕ)).re) *
        Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) (Ioi 0) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hcont_kern : ContinuousOn (fun t : ℝ ↦ ((N : ℝ) / 2) *
      ∑ j : ZMod N, (χ j).re * HurwitzZeta.oddKernel (ZMod.toAddCircle j) ((N : ℝ) * t)) (Ioi 0) := by
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun j _ ↦ continuousOn_const.mul ?_)
    exact (HurwitzZeta.continuousOn_oddKernel (ZMod.toAddCircle j)).comp
      (continuous_const.mul continuous_id).continuousOn
      (fun t (ht : 0 < t) ↦ mul_pos hN ht)
  refine hcont_kern.congr (fun t (ht : 0 < t) ↦ ?_)
  dsimp only
  have hc : ((N : ℝ) / 2) * (2 / (N : ℝ)) = 1 := by field_simp [hN.ne']
  rw [kernel_sum_odd_eq_two_div_N_theta hne hodd ht, ← mul_assoc, hc, one_mul]

/-- **Sheth and Voo Conjecture 1.5(1) globally**: for EVERY primitive quadratic Dirichlet character
with `rootNumber χ = 1` (with NO positivity assumption on `θ(t, χ)`), the sequence of central even
derivatives `centralEvenDerivative χ` is eventually strictly increasing. -/
theorem centralEvenDerivative_eventually_increasing_of_rootNumber_one {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hne : χ ≠ 1)
    (hsq : χ * χ = 1) (hroot : DirichletCharacter.rootNumber χ = 1) :
    ∃ M : ℕ, ∀ m ≥ M, centralEvenDerivative χ m < centralEvenDerivative χ (m + 1) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  set T : ℝ := max (Real.exp 2) (N : ℝ)
  have hT_e2 : Real.exp 2 ≤ T := le_max_left _ _
  have hT_N : (N : ℝ) ≤ T := le_max_right _ _
  have hT_pos : 0 < T := (Real.exp_pos 2).trans_le hT_e2
  have he4T_pos : 0 < Real.exp 4 * T := mul_pos (Real.exp_pos 4) hT_pos
  rcases χ.even_or_odd with hev | hodd
  · -- Even character
    let W : ℝ → ℝ := fun t ↦
      (∑' k : ℕ, (χ (k + 1 : ℕ)).re * Real.exp (-Real.pi * t * ((k + 1 : ℝ) ^ 2) / (N : ℝ))) *
        t ^ (-(3 / 4 : ℝ))
    have hint : ∀ m : ℕ, IntegrableOn (fun t : ℝ ↦ W t * (Real.log t / 2) ^ (2 * m)) (Ioi 1) := by
      intro m
      refine (centralEvenDerivative_eq_theta_integral_even hprim hne hsq hev hroot m).1.congr_fun
        (fun t _ ↦ by dsimp [W]; ring) measurableSet_Ioi
    have hW_cont : ContinuousOn W (Ioi 0) :=
      (continuousOn_theta_even hne hev).mul
        (continuousOn_of_forall_continuousAt fun t (ht : 0 < t) ↦
          continuousAt_rpow_const t _ (Or.inl ht.ne'))
    have hW_tail : ∀ t : ℝ, T ≤ t → 0 ≤ W t := by
      intro t htT
      have hth := theta_even_ge_half_exp_of_ge χ (hT_N.trans htT)
      have hth_pos : 0 ≤ ∑' k : ℕ, (χ (k + 1 : ℕ)).re *
          Real.exp (-Real.pi * t * ((k + 1 : ℝ) ^ 2) / (N : ℝ)) :=
        (by positivity : (0 : ℝ) ≤ (1 / 2) * Real.exp (-Real.pi * t / (N : ℝ))).trans hth
      exact mul_nonneg hth_pos (Real.rpow_nonneg (hT_pos.trans_le htT).le _)
    let c₀ : ℝ := (1 / 2) * Real.exp (-Real.pi * (Real.exp 4 * T) / (N : ℝ)) *
      (Real.exp 4 * T) ^ (-(3 / 4 : ℝ))
    have hc₀_pos : 0 < c₀ := by
      dsimp [c₀]
      exact mul_pos (mul_pos (by positivity) (Real.exp_pos _))
        (Real.rpow_pos_of_pos he4T_pos _)
    have hW_box : ∀ t : ℝ, Real.exp 2 * T ≤ t → t ≤ Real.exp 4 * T → c₀ ≤ W t := by
      intro t ht1 ht2
      have htT : T ≤ t := (le_mul_of_one_le_left hT_pos.le
        (Real.one_lt_exp_iff.mpr zero_lt_two).le).trans ht1
      have ht_pos : 0 < t := hT_pos.trans_le htT
      have hth := theta_even_ge_half_exp_of_ge χ (hT_N.trans htT)
      have hexp_le : Real.exp (-Real.pi * (Real.exp 4 * T) / (N : ℝ)) ≤
          Real.exp (-Real.pi * t / (N : ℝ)) := by
        apply Real.exp_le_exp.mpr
        rw [div_le_div_iff_of_pos_right hN]
        nlinarith [Real.pi_pos]
      have hrpow_le : (Real.exp 4 * T) ^ (-(3 / 4 : ℝ)) ≤ t ^ (-(3 / 4 : ℝ)) := by
        rw [Real.rpow_neg he4T_pos.le, Real.rpow_neg ht_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos ht_pos _)
          (Real.rpow_le_rpow ht_pos.le ht2 (by norm_num))
      dsimp [c₀, W]
      refine mul_le_mul ((mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans hth)
        hrpow_le (Real.rpow_nonneg he4T_pos.le _) ?_
      exact (by positivity : (0 : ℝ) ≤ (1 / 2) * Real.exp (-Real.pi * t / (N : ℝ))).trans hth
    obtain ⟨M, hM⟩ := moment_eventually_strictly_increasing hint hW_cont hT_e2 hW_tail hc₀_pos hW_box
    refine ⟨M, fun m hm ↦ ?_⟩
    rw [(centralEvenDerivative_eq_theta_integral_even hprim hne hsq hev hroot m).2,
      (centralEvenDerivative_eq_theta_integral_even hprim hne hsq hev hroot (m + 1)).2]
    have heq_int : ∀ n : ℕ,
        (∫ t : ℝ in Ioi 1,
          (∑' k : ℕ, (χ (k + 1 : ℕ)).re * Real.exp (-Real.pi * t * ((k + 1 : ℝ) ^ 2) / (N : ℝ))) *
            (Real.log t / 2) ^ (2 * n) * t ^ (-(3 / 4 : ℝ))) =
        ∫ t : ℝ in Ioi 1, W t * (Real.log t / 2) ^ (2 * n) := fun n ↦
      setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ by dsimp [W]; ring)
    rw [heq_int m, heq_int (m + 1)]
    linarith [hM m hm]
  · -- Odd character
    let W : ℝ → ℝ := fun t ↦
      (∑' k : ℕ, ((k + 1 : ℝ) * (χ (k + 1 : ℕ)).re) *
        Real.exp (-Real.pi * t * ((k + 1 : ℝ) ^ 2) / (N : ℝ))) *
        t ^ (-(1 / 4 : ℝ))
    have hint : ∀ m : ℕ, IntegrableOn (fun t : ℝ ↦ W t * (Real.log t / 2) ^ (2 * m)) (Ioi 1) := by
      intro m
      refine (centralEvenDerivative_eq_theta_integral_odd hprim hne hsq hodd hroot m).1.congr_fun
        (fun t _ ↦ by dsimp [W]; ring) measurableSet_Ioi
    have hW_cont : ContinuousOn W (Ioi 0) :=
      (continuousOn_theta_odd hne hodd).mul
        (continuousOn_of_forall_continuousAt fun t (ht : 0 < t) ↦
          continuousAt_rpow_const t _ (Or.inl ht.ne'))
    have hW_tail : ∀ t : ℝ, T ≤ t → 0 ≤ W t := by
      intro t htT
      have hth := theta_odd_ge_half_exp_of_ge χ (hT_N.trans htT)
      have hth_pos : 0 ≤ ∑' k : ℕ, ((k + 1 : ℝ) * (χ (k + 1 : ℕ)).re) *
          Real.exp (-Real.pi * t * ((k + 1 : ℝ) ^ 2) / (N : ℝ)) :=
        (by positivity : (0 : ℝ) ≤ (1 / 2) * Real.exp (-Real.pi * t / (N : ℝ))).trans hth
      exact mul_nonneg hth_pos (Real.rpow_nonneg (hT_pos.trans_le htT).le _)
    let c₀ : ℝ := (1 / 2) * Real.exp (-Real.pi * (Real.exp 4 * T) / (N : ℝ)) *
      (Real.exp 4 * T) ^ (-(1 / 4 : ℝ))
    have hc₀_pos : 0 < c₀ := by
      dsimp [c₀]
      exact mul_pos (mul_pos (by positivity) (Real.exp_pos _))
        (Real.rpow_pos_of_pos he4T_pos _)
    have hW_box : ∀ t : ℝ, Real.exp 2 * T ≤ t → t ≤ Real.exp 4 * T → c₀ ≤ W t := by
      intro t ht1 ht2
      have htT : T ≤ t := (le_mul_of_one_le_left hT_pos.le
        (Real.one_lt_exp_iff.mpr zero_lt_two).le).trans ht1
      have ht_pos : 0 < t := hT_pos.trans_le htT
      have hth := theta_odd_ge_half_exp_of_ge χ (hT_N.trans htT)
      have hexp_le : Real.exp (-Real.pi * (Real.exp 4 * T) / (N : ℝ)) ≤
          Real.exp (-Real.pi * t / (N : ℝ)) := by
        apply Real.exp_le_exp.mpr
        rw [div_le_div_iff_of_pos_right hN]
        nlinarith [Real.pi_pos]
      have hrpow_le : (Real.exp 4 * T) ^ (-(1 / 4 : ℝ)) ≤ t ^ (-(1 / 4 : ℝ)) := by
        rw [Real.rpow_neg he4T_pos.le, Real.rpow_neg ht_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos ht_pos _)
          (Real.rpow_le_rpow ht_pos.le ht2 (by norm_num))
      dsimp [c₀, W]
      refine mul_le_mul ((mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans hth)
        hrpow_le (Real.rpow_nonneg he4T_pos.le _) ?_
      exact (by positivity : (0 : ℝ) ≤ (1 / 2) * Real.exp (-Real.pi * t / (N : ℝ))).trans hth
    obtain ⟨M, hM⟩ := moment_eventually_strictly_increasing hint hW_cont hT_e2 hW_tail hc₀_pos hW_box
    refine ⟨M, fun m hm ↦ ?_⟩
    rw [(centralEvenDerivative_eq_theta_integral_odd hprim hne hsq hodd hroot m).2,
      (centralEvenDerivative_eq_theta_integral_odd hprim hne hsq hodd hroot (m + 1)).2]
    have heq_int : ∀ n : ℕ,
        (∫ t : ℝ in Ioi 1,
          (∑' k : ℕ, ((k + 1 : ℝ) * (χ (k + 1 : ℕ)).re) *
            Real.exp (-Real.pi * t * ((k + 1 : ℝ) ^ 2) / (N : ℝ))) *
            (Real.log t / 2) ^ (2 * n) * t ^ (-(1 / 4 : ℝ))) =
        ∫ t : ℝ in Ioi 1, W t * (Real.log t / 2) ^ (2 * n) := fun n ↦
      setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ by dsimp [W]; ring)
    rw [heq_int m, heq_int (m + 1)]
    have hscale_pos : 0 < 2 * ((N : ℝ) ^ (-(1 / 2 : ℝ))) :=
      mul_pos two_pos (Real.rpow_pos_of_pos hN _)
    exact mul_lt_mul_of_pos_left (hM m hm) hscale_pos

/-- **Sheth and Voo Theorem 1.4 & Theorem 1.6 (even case, completely unconditional)**:
whenever `θ_even(t, χ) > 0` for all `t ≥ 1` (requiring NO hypothesis `H1`, `H2`, or `H3`),
`rootNumber χ = 1`, `0 ≤ centralEvenDerivative χ m` for all `m`, and
`HasOneTurn (centralEvenDerivative χ)` holds. -/
theorem hasOneTurn_of_theta_pos_even {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hne : χ ≠ 1)
    (hsq : χ * χ = 1) (hev : χ.Even)
    (hpos : ∀ t : ℝ, 1 ≤ t →
      0 < ∑' m : ℕ, (χ (m + 1 : ℕ)).re *
        Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) :
    (∀ m : ℕ, 0 ≤ centralEvenDerivative χ m) ∧ HasOneTurn (centralEvenDerivative χ) := by
  have hroot : DirichletCharacter.rootNumber χ = 1 :=
    rootNumber_eq_one_of_theta_even_one_ne_zero hprim hne hsq hev (hpos 1 le_rfl).ne'
  have hsuper : ∀ m : ℕ, 0 ≤ centralEvenDerivative χ m := by
    intro m
    rw [(centralEvenDerivative_eq_theta_integral_even hprim hne hsq hev hroot m).2]
    refine mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_)
    exact mul_nonneg (mul_nonneg (hpos t ht.le).le
      (pow_nonneg (div_nonneg (Real.log_nonneg ht.le) zero_le_two) _))
      (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
  refine ⟨hsuper, centralEvenDerivative_eventually_increasing_of_rootNumber_one hprim hne hsq hroot, ?_⟩
  let W : ℝ → ℝ := fun t ↦
    (∑' k : ℕ, (χ (k + 1 : ℕ)).re * Real.exp (-Real.pi * t * ((k + 1 : ℝ) ^ 2) / (N : ℝ))) *
      t ^ (-(3 / 4 : ℝ))
  have hint : ∀ m : ℕ, IntegrableOn (fun t : ℝ ↦ W t * (Real.log t / 2) ^ (2 * m)) (Ioi 1) := by
    intro m
    refine (centralEvenDerivative_eq_theta_integral_even hprim hne hsq hev hroot m).1.congr_fun
      (fun t _ ↦ by dsimp [W]; ring) measurableSet_Ioi
  have hnonneg : ∀ t : ℝ, 1 < t → 0 ≤ W t := fun t ht ↦
    mul_nonneg (hpos t ht.le).le (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
  have heq_int : ∀ n : ℕ, centralEvenDerivative χ n =
      2 * ∫ t : ℝ in Ioi 1, W t * (Real.log t / 2) ^ (2 * n) := by
    intro n
    rw [(centralEvenDerivative_eq_theta_integral_even hprim hne hsq hev hroot n).2]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ by dsimp [W]; ring)
  intro i j hij hinc
  rw [heq_int i, heq_int (i + 1)] at hinc
  rw [heq_int j, heq_int (j + 1)]
  have hinc' : (∫ t : ℝ in Ioi 1, W t * (Real.log t / 2) ^ (2 * i)) <
      (∫ t : ℝ in Ioi 1, W t * (Real.log t / 2) ^ (2 * (i + 1))) := by linarith
  have hle := moment_at_most_one_turn_of_nonneg hint hnonneg i j hij hinc'
  linarith

/-- **Sheth and Voo Theorem 1.4 & Theorem 1.6 (odd case, completely unconditional)**:
whenever `θ_odd(t, χ) > 0` for all `t ≥ 1`, `rootNumber χ = 1`,
`0 ≤ centralEvenDerivative χ m` for all `m`, and `HasOneTurn (centralEvenDerivative χ)` holds. -/
theorem hasOneTurn_of_theta_pos_odd {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hne : χ ≠ 1)
    (hsq : χ * χ = 1) (hodd : χ.Odd)
    (hpos : ∀ t : ℝ, 1 ≤ t →
      0 < ∑' m : ℕ, ((m + 1 : ℝ) * (χ (m + 1 : ℕ)).re) *
        Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) :
    (∀ m : ℕ, 0 ≤ centralEvenDerivative χ m) ∧ HasOneTurn (centralEvenDerivative χ) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hscale_pos : 0 < 2 * ((N : ℝ) ^ (-(1 / 2 : ℝ))) :=
    mul_pos two_pos (Real.rpow_pos_of_pos hN _)
  have hroot : DirichletCharacter.rootNumber χ = 1 :=
    rootNumber_eq_one_of_theta_odd_one_ne_zero hprim hne hsq hodd (hpos 1 le_rfl).ne'
  have hsuper : ∀ m : ℕ, 0 ≤ centralEvenDerivative χ m := by
    intro m
    rw [(centralEvenDerivative_eq_theta_integral_odd hprim hne hsq hodd hroot m).2]
    refine mul_nonneg hscale_pos.le (setIntegral_nonneg measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_)
    exact mul_nonneg (mul_nonneg (hpos t ht.le).le
      (pow_nonneg (div_nonneg (Real.log_nonneg ht.le) zero_le_two) _))
      (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
  refine ⟨hsuper, centralEvenDerivative_eventually_increasing_of_rootNumber_one hprim hne hsq hroot, ?_⟩
  let W : ℝ → ℝ := fun t ↦
    (∑' k : ℕ, ((k + 1 : ℝ) * (χ (k + 1 : ℕ)).re) *
      Real.exp (-Real.pi * t * ((k + 1 : ℝ) ^ 2) / (N : ℝ))) *
      t ^ (-(1 / 4 : ℝ))
  have hint : ∀ m : ℕ, IntegrableOn (fun t : ℝ ↦ W t * (Real.log t / 2) ^ (2 * m)) (Ioi 1) := by
    intro m
    refine (centralEvenDerivative_eq_theta_integral_odd hprim hne hsq hodd hroot m).1.congr_fun
      (fun t _ ↦ by dsimp [W]; ring) measurableSet_Ioi
  have hnonneg : ∀ t : ℝ, 1 < t → 0 ≤ W t := fun t ht ↦
    mul_nonneg (hpos t ht.le).le (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
  have heq_int : ∀ n : ℕ, centralEvenDerivative χ n =
      (2 * ((N : ℝ) ^ (-(1 / 2 : ℝ)))) * ∫ t : ℝ in Ioi 1, W t * (Real.log t / 2) ^ (2 * n) := by
    intro n
    rw [(centralEvenDerivative_eq_theta_integral_odd hprim hne hsq hodd hroot n).2]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ by dsimp [W]; ring)
  intro i j hij hinc
  rw [heq_int i, heq_int (i + 1)] at hinc
  rw [heq_int j, heq_int (j + 1)]
  have hinc' : (∫ t : ℝ in Ioi 1, W t * (Real.log t / 2) ^ (2 * i)) <
      (∫ t : ℝ in Ioi 1, W t * (Real.log t / 2) ^ (2 * (i + 1))) :=
    (mul_lt_mul_iff_right₀ hscale_pos).mp hinc
  have hle := moment_at_most_one_turn_of_nonneg hint hnonneg i j hij hinc'
  exact mul_le_mul_of_nonneg_left hle hscale_pos.le

/-- Main reduction of `OMA.S_arxiv_2611_12152.main` to `H1`, `H2`, and `H3`. -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2611_12152.main := by
  intro h1 h2 h3 N hN χ hprim hne hsq
  have hroot : DirichletCharacter.rootNumber χ = 1 := h1 N hN χ hprim hne hsq
  rcases χ.even_or_odd with hev | hodd
  · by_cases hpos : ∀ t : ℝ, 1 ≤ t →
        0 < ∑' m : ℕ, (χ (m + 1 : ℕ)).re *
          Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))
    · exact (hasOneTurn_of_theta_pos_even hprim hne hsq hev hpos).2
    · refine ⟨centralEvenDerivative_eventually_increasing_of_rootNumber_one hprim hne hsq hroot, ?_⟩
      intro i j hij hinc
      rw [(centralEvenDerivative_eq_theta_integral_even hprim hne hsq hev hroot i).2,
        (centralEvenDerivative_eq_theta_integral_even hprim hne hsq hev hroot (i + 1)).2] at hinc
      rw [(centralEvenDerivative_eq_theta_integral_even hprim hne hsq hev hroot j).2,
        (centralEvenDerivative_eq_theta_integral_even hprim hne hsq hev hroot (j + 1)).2]
      have hinc' :
          (∫ t : ℝ in Set.Ioi (1 : ℝ),
            (∑' m : ℕ, (χ (m + 1 : ℕ)).re *
              Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) *
            (Real.log t / 2) ^ (2 * i) * t ^ (-(3 / 4 : ℝ))) <
          (∫ t : ℝ in Set.Ioi (1 : ℝ),
            (∑' m : ℕ, (χ (m + 1 : ℕ)).re *
              Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) *
            (Real.log t / 2) ^ (2 * (i + 1)) * t ^ (-(3 / 4 : ℝ))) := by linarith
      have hle := h2 N hN χ hprim hne hsq hev hpos i j hij hinc'
      linarith
  · by_cases hpos : ∀ t : ℝ, 1 ≤ t →
        0 < ∑' m : ℕ, ((m + 1 : ℝ) * (χ (m + 1 : ℕ)).re) *
          Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))
    · exact (hasOneTurn_of_theta_pos_odd hprim hne hsq hodd hpos).2
    · refine ⟨centralEvenDerivative_eventually_increasing_of_rootNumber_one hprim hne hsq hroot, ?_⟩
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
      have hscale_pos : 0 < 2 * ((N : ℝ) ^ (-(1 / 2 : ℝ))) :=
        mul_pos two_pos (Real.rpow_pos_of_pos hNpos _)
      intro i j hij hinc
      rw [(centralEvenDerivative_eq_theta_integral_odd hprim hne hsq hodd hroot i).2,
        (centralEvenDerivative_eq_theta_integral_odd hprim hne hsq hodd hroot (i + 1)).2] at hinc
      rw [(centralEvenDerivative_eq_theta_integral_odd hprim hne hsq hodd hroot j).2,
        (centralEvenDerivative_eq_theta_integral_odd hprim hne hsq hodd hroot (j + 1)).2]
      have hinc' := (mul_lt_mul_iff_right₀ hscale_pos).mp hinc
      have hle := h3 N hN χ hprim hne hsq hodd hpos i j hij hinc'
      exact mul_le_mul_of_nonneg_left hle hscale_pos.le

end OMA.R_arxiv_2611_12152_R1
