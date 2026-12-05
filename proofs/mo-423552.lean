import OMAStatements.S_mo_423552
import Mathlib

open Real
open OMA.S_mo_423552

theorem OMA.energy_eq (y : Fin 4 → ℝ × ℝ) : energy y =
    (euclidDist (y 0) (y 1))⁻¹ + (euclidDist (y 0) (y 2))⁻¹ + (euclidDist (y 0) (y 3))⁻¹ +
    (euclidDist (y 1) (y 2))⁻¹ + (euclidDist (y 1) (y 3))⁻¹ + (euclidDist (y 2) (y 3))⁻¹ := by
  simp [energy, Fin.sum_univ_four]
  ring

theorem OMA.dist_comm (p q : ℝ × ℝ) : euclidDist p q = euclidDist q p := by
  unfold euclidDist; congr 1; ring

noncomputable def OMA.G (p q : ℝ × ℝ) : ℝ := (p.1 * q.2 - p.2 * q.1) / (euclidDist p q) ^ 3

theorem OMA.G_self (p : ℝ × ℝ) : OMA.G p p = 0 := by
  unfold OMA.G; rw [show p.1 * p.2 - p.2 * p.1 = 0 by ring, zero_div]

theorem OMA.hd (p q : ℝ × ℝ) (h : p ≠ q) :
    HasDerivAt (fun t => (euclidDist (rotate t p) q)⁻¹) (OMA.G p q) 0 := by
  have hs : HasDerivAt (fun t => (Real.cos t * p.1 - Real.sin t * p.2 - q.1) ^ 2 +
      (Real.sin t * p.1 + Real.cos t * p.2 - q.2) ^ 2) (2 * (p.2 * q.1 - p.1 * q.2)) 0 := by
    have h1 := ((((Real.hasDerivAt_cos 0).mul_const p.1).sub
      ((Real.hasDerivAt_sin 0).mul_const p.2)).sub_const q.1).pow 2
    have h2 := ((((Real.hasDerivAt_sin 0).mul_const p.1).add
      ((Real.hasDerivAt_cos 0).mul_const p.2)).sub_const q.2).pow 2
    refine (h1.add h2).congr_deriv ?_
    simp
    ring
  have hpos : 0 < (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
    rcases p with ⟨a, b⟩
    rcases q with ⟨c, d⟩
    by_contra hc
    apply h
    have h1 : (a - c) ^ 2 = 0 := by nlinarith [sq_nonneg (a - c), sq_nonneg (b - d)]
    have h2 : (b - d) ^ 2 = 0 := by nlinarith [sq_nonneg (a - c), sq_nonneg (b - d)]
    have : a = c := by nlinarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.mp h1]
    have : b = d := by nlinarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.mp h2]
    simp_all
  have hs0 : (Real.cos 0 * p.1 - Real.sin 0 * p.2 - q.1) ^ 2 +
      (Real.sin 0 * p.1 + Real.cos 0 * p.2 - q.2) ^ 2 ≠ 0 := by
    simp; exact hpos.ne'
  have h3 := (hs.sqrt hs0)
  have hD : Real.sqrt ((Real.cos 0 * p.1 - Real.sin 0 * p.2 - q.1) ^ 2 +
      (Real.sin 0 * p.1 + Real.cos 0 * p.2 - q.2) ^ 2) ≠ 0 := by
    simp; exact Real.sqrt_ne_zero'.mpr hpos
  have h4 := h3.inv hD
  show HasDerivAt (fun t => (Real.sqrt ((Real.cos t * p.1 - Real.sin t * p.2 - q.1) ^ 2 +
      (Real.sin t * p.1 + Real.cos t * p.2 - q.2) ^ 2))⁻¹) _ 0
  refine h4.congr_deriv ?_
  simp only [Real.cos_zero, Real.sin_zero, one_mul, zero_mul, sub_zero, zero_add]
  unfold OMA.G euclidDist
  have hq : Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  generalize Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) = D at hq ⊢
  field_simp
  ring

theorem OMA.hd2 (p q : ℝ × ℝ) (h : p ≠ q) :
    HasDerivAt (fun t => (euclidDist q (rotate t p))⁻¹) (OMA.G p q) 0 := by
  have e : (fun t => (euclidDist q (rotate t p))⁻¹) = (fun t => (euclidDist (rotate t p) q)⁻¹) := by
    funext t; rw [OMA.dist_comm]
  rw [e]; exact OMA.hd p q h

theorem OMA.crit0 (x : Fin 4 → ℝ × ℝ) (hinj : Function.Injective x)
    (h : HasDerivAt (fun t => energy (Function.update x 0 (rotate t (x 0)))) 0 0) :
    ∑ j, OMA.G (x 0) (x j) = 0 := by
  have e : (fun t => energy (Function.update x 0 (rotate t (x 0)))) = fun t =>
      (euclidDist (rotate t (x 0)) (x 1))⁻¹ + (euclidDist (rotate t (x 0)) (x 2))⁻¹ +
      (euclidDist (rotate t (x 0)) (x 3))⁻¹ + ((euclidDist (x 1) (x 2))⁻¹ +
      (euclidDist (x 1) (x 3))⁻¹ + (euclidDist (x 2) (x 3))⁻¹) := by
    funext t; rw [OMA.energy_eq]; simp [Function.update]; ring
  have h2 := (((OMA.hd (x 0) (x 1) (hinj.ne (by decide))).add
    (OMA.hd (x 0) (x 2) (hinj.ne (by decide)))).add
    (OMA.hd (x 0) (x 3) (hinj.ne (by decide)))).add_const
    ((euclidDist (x 1) (x 2))⁻¹ + (euclidDist (x 1) (x 3))⁻¹ + (euclidDist (x 2) (x 3))⁻¹)
  rw [e] at h
  have := h.unique h2
  simp only [Fin.sum_univ_four, OMA.G_self]
  linarith

theorem OMA.crit1 (x : Fin 4 → ℝ × ℝ) (hinj : Function.Injective x)
    (h : HasDerivAt (fun t => energy (Function.update x 1 (rotate t (x 1)))) 0 0) :
    ∑ j, OMA.G (x 1) (x j) = 0 := by
  have e : (fun t => energy (Function.update x 1 (rotate t (x 1)))) = fun t =>
      (euclidDist (x 0) (rotate t (x 1)))⁻¹ + (euclidDist (rotate t (x 1)) (x 2))⁻¹ +
      (euclidDist (rotate t (x 1)) (x 3))⁻¹ + ((euclidDist (x 0) (x 2))⁻¹ +
      (euclidDist (x 0) (x 3))⁻¹ + (euclidDist (x 2) (x 3))⁻¹) := by
    funext t; rw [OMA.energy_eq]; simp [Function.update]; ring
  have h2 := (((OMA.hd2 (x 1) (x 0) (hinj.ne (by decide))).add
    (OMA.hd (x 1) (x 2) (hinj.ne (by decide)))).add
    (OMA.hd (x 1) (x 3) (hinj.ne (by decide)))).add_const
    ((euclidDist (x 0) (x 2))⁻¹ + (euclidDist (x 0) (x 3))⁻¹ + (euclidDist (x 2) (x 3))⁻¹)
  rw [e] at h
  have := h.unique h2
  simp only [Fin.sum_univ_four, OMA.G_self]
  linarith

theorem OMA.crit2 (x : Fin 4 → ℝ × ℝ) (hinj : Function.Injective x)
    (h : HasDerivAt (fun t => energy (Function.update x 2 (rotate t (x 2)))) 0 0) :
    ∑ j, OMA.G (x 2) (x j) = 0 := by
  have e : (fun t => energy (Function.update x 2 (rotate t (x 2)))) = fun t =>
      (euclidDist (x 0) (rotate t (x 2)))⁻¹ + (euclidDist (x 1) (rotate t (x 2)))⁻¹ +
      (euclidDist (rotate t (x 2)) (x 3))⁻¹ + ((euclidDist (x 0) (x 1))⁻¹ +
      (euclidDist (x 0) (x 3))⁻¹ + (euclidDist (x 1) (x 3))⁻¹) := by
    funext t; rw [OMA.energy_eq]; simp [Function.update]; ring
  have h2 := (((OMA.hd2 (x 2) (x 0) (hinj.ne (by decide))).add
    (OMA.hd2 (x 2) (x 1) (hinj.ne (by decide)))).add
    (OMA.hd (x 2) (x 3) (hinj.ne (by decide)))).add_const
    ((euclidDist (x 0) (x 1))⁻¹ + (euclidDist (x 0) (x 3))⁻¹ + (euclidDist (x 1) (x 3))⁻¹)
  rw [e] at h
  have := h.unique h2
  simp only [Fin.sum_univ_four, OMA.G_self]
  linarith

theorem OMA.crit3 (x : Fin 4 → ℝ × ℝ) (hinj : Function.Injective x)
    (h : HasDerivAt (fun t => energy (Function.update x 3 (rotate t (x 3)))) 0 0) :
    ∑ j, OMA.G (x 3) (x j) = 0 := by
  have e : (fun t => energy (Function.update x 3 (rotate t (x 3)))) = fun t =>
      (euclidDist (x 0) (rotate t (x 3)))⁻¹ + (euclidDist (x 1) (rotate t (x 3)))⁻¹ +
      (euclidDist (x 2) (rotate t (x 3)))⁻¹ + ((euclidDist (x 0) (x 1))⁻¹ +
      (euclidDist (x 0) (x 2))⁻¹ + (euclidDist (x 1) (x 2))⁻¹) := by
    funext t; rw [OMA.energy_eq]; simp [Function.update]; ring
  have h2 := (((OMA.hd2 (x 3) (x 0) (hinj.ne (by decide))).add
    (OMA.hd2 (x 3) (x 1) (hinj.ne (by decide)))).add
    (OMA.hd2 (x 3) (x 2) (hinj.ne (by decide)))).add_const
    ((euclidDist (x 0) (x 1))⁻¹ + (euclidDist (x 0) (x 2))⁻¹ + (euclidDist (x 1) (x 2))⁻¹)
  rw [e] at h
  have := h.unique h2
  simp only [Fin.sum_univ_four, OMA.G_self]
  linarith

noncomputable def OMA.Fm (θ : ℝ) : ℝ := Real.sin θ / (Real.sqrt (2 - 2 * Real.cos θ)) ^ 3

theorem OMA.F_neg (θ : ℝ) : OMA.Fm (-θ) = -OMA.Fm θ := by
  simp [OMA.Fm, Real.sin_neg, Real.cos_neg, neg_div]

theorem OMA.F_two_pi_sub (θ : ℝ) : OMA.Fm (2 * π - θ) = -OMA.Fm θ := by
  simp [OMA.Fm, Real.sin_two_pi_sub, Real.cos_two_pi_sub, neg_div]

theorem OMA.F_zero : OMA.Fm 0 = 0 := by simp [OMA.Fm]

theorem OMA.F_pi : OMA.Fm π = 0 := by simp [OMA.Fm]

theorem OMA.F_half (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 2 * π) :
    OMA.Fm θ = Real.cos (θ / 2) / (4 * Real.sin (θ / 2) ^ 2) := by
  obtain ⟨s, rfl⟩ : ∃ s, θ = 2 * s := ⟨θ / 2, by ring⟩
  have e : 2 * s / 2 = s := by ring
  rw [e]
  have hs : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsq : Real.sqrt (2 - 2 * Real.cos (2 * s)) = 2 * Real.sin s := by
    rw [Real.cos_two_mul]
    have : 2 - 2 * (2 * Real.cos s ^ 2 - 1) = (2 * Real.sin s) ^ 2 := by
      linear_combination (-4 : ℝ) * Real.sin_sq_add_cos_sq s
    rw [this, Real.sqrt_sq (by positivity)]
  unfold OMA.Fm
  rw [hsq, Real.sin_two_mul]
  field_simp
  ring

theorem OMA.F_anti : StrictAntiOn OMA.Fm (Set.Ioo 0 (2 * π)) := by
  intro a ha b hb hab
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hb0, hb1⟩ := hb
  rw [OMA.F_half a ha0 ha1, OMA.F_half b hb0 hb1]
  have hsa : 0 < Real.sin (a / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsb : 0 < Real.sin (b / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : Real.cos (b / 2) < Real.cos (a / 2) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have sa := Real.sin_sq_add_cos_sq (a / 2)
  have sb := Real.sin_sq_add_cos_sq (b / 2)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 < 1 + Real.cos (a / 2) * Real.cos (b / 2) := by
    nlinarith [sq_nonneg (Real.cos (a / 2) + Real.cos (b / 2)), mul_pos hsa hsa, mul_pos hsb hsb]
  nlinarith [mul_pos (sub_pos.mpr hc) h1]

theorem OMA.angle (p : ℝ × ℝ) (hp : p.1 ^ 2 + p.2 ^ 2 = 1) :
    ∃ a : ℝ, -π < a ∧ a ≤ π ∧ p = (Real.cos a, Real.sin a) := by
  set z : ℂ := ⟨p.1, p.2⟩ with hzdef
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [hzdef]
    nlinarith [hp]
  have hz0 : z ≠ 0 := by
    intro h; rw [h] at hz; simp at hz
  refine ⟨Complex.arg z, Complex.neg_pi_lt_arg z, Complex.arg_le_pi z, ?_⟩
  rw [Complex.cos_arg hz0, Complex.sin_arg, hz]
  simp [hzdef]

theorem OMA.G_angle (a c : ℝ) :
    OMA.G (Real.cos a, Real.sin a) (Real.cos c, Real.sin c) = OMA.Fm (c - a) := by
  unfold OMA.G OMA.Fm euclidDist
  simp only
  rw [Real.sin_sub, Real.cos_sub]
  have : (Real.cos a - Real.cos c) ^ 2 + (Real.sin a - Real.sin c) ^ 2 =
      2 - 2 * (Real.cos c * Real.cos a + Real.sin c * Real.sin a) := by
    linear_combination (Real.sin_sq_add_cos_sq a) + (Real.sin_sq_add_cos_sq c)
  rw [this]
  ring

theorem OMA.Fr (p q : ℝ) : OMA.Fm (p - q) = -OMA.Fm (q - p) := by
  rw [← OMA.F_neg, neg_sub]

theorem OMA.comb (b : Fin 4 → ℝ) (hb : StrictMono b) (hw : b 3 - b 0 < 2 * π)
    (E : ∀ k : Fin 4, OMA.Fm (b 0 - b k) + OMA.Fm (b 1 - b k) + OMA.Fm (b 2 - b k) +
      OMA.Fm (b 3 - b k) = 0) :
    ∀ k : Fin 4, b k = b 0 + ((k : ℕ) : ℝ) * (π / 2) := by
  have h01 : b 0 < b 1 := hb (by decide)
  have h12 : b 1 < b 2 := hb (by decide)
  have h23 : b 2 < b 3 := hb (by decide)
  have hpi : 0 < π := Real.pi_pos
  have E0 := E 0
  have E1 := E 1
  have E2 := E 2
  have E3 := E 3
  simp only [sub_self, OMA.F_zero] at E0 E1 E2 E3
  rw [OMA.Fr (b 0) (b 1)] at E1
  rw [OMA.Fr (b 0) (b 2), OMA.Fr (b 1) (b 2)] at E2
  rw [OMA.Fr (b 0) (b 3), OMA.Fr (b 1) (b 3), OMA.Fr (b 2) (b 3)] at E3
  have hg : OMA.Fm (b 3 - b 0) = -OMA.Fm (2 * π - (b 3 - b 0)) := by
    rw [OMA.F_two_pi_sub, neg_neg]
  rw [hg] at E0 E3
  have mem : ∀ t, 0 < t → t < 2 * π → t ∈ Set.Ioo 0 (2 * π) := fun t h1 h2 => ⟨h1, h2⟩
  have hF : StrictAntiOn OMA.Fm (Set.Ioo 0 (2 * π)) := OMA.F_anti
  have m10 := mem (b 1 - b 0) (by linarith) (by linarith)
  have m21 := mem (b 2 - b 1) (by linarith) (by linarith)
  have m32 := mem (b 3 - b 2) (by linarith) (by linarith)
  have m20 := mem (b 2 - b 0) (by linarith) (by linarith)
  have m31 := mem (b 3 - b 1) (by linarith) (by linarith)
  have mg := mem (2 * π - (b 3 - b 0)) (by linarith) (by linarith)
  have mpi := mem π hpi (by linarith)
  have key1 : b 2 - b 0 = π := by
    rcases lt_trichotomy (b 2 - b 0) π with h | h | h
    · exfalso
      have f1 : OMA.Fm π < OMA.Fm (b 2 - b 0) := (hF.lt_iff_gt mpi m20).mpr h
      rw [OMA.F_pi] at f1
      have f2 : OMA.Fm (b 1 - b 0) < OMA.Fm (2 * π - (b 3 - b 0)) := by linarith
      have o2 := (hF.lt_iff_gt m10 mg).mp f2
      have f3 : OMA.Fm (b 2 - b 1) < OMA.Fm (b 3 - b 2) := by linarith
      have o3 := (hF.lt_iff_gt m21 m32).mp f3
      linarith
    · exact h
    · exfalso
      have f1 : OMA.Fm (b 2 - b 0) < OMA.Fm π := (hF.lt_iff_gt m20 mpi).mpr h
      rw [OMA.F_pi] at f1
      have f2 : OMA.Fm (2 * π - (b 3 - b 0)) < OMA.Fm (b 1 - b 0) := by linarith
      have o2 := (hF.lt_iff_gt mg m10).mp f2
      have f3 : OMA.Fm (b 3 - b 2) < OMA.Fm (b 2 - b 1) := by linarith
      have o3 := (hF.lt_iff_gt m32 m21).mp f3
      linarith
  have key2 : b 3 - b 1 = π := by
    rcases lt_trichotomy (b 3 - b 1) π with h | h | h
    · exfalso
      have f1 : OMA.Fm π < OMA.Fm (b 3 - b 1) := (hF.lt_iff_gt mpi m31).mpr h
      rw [OMA.F_pi] at f1
      have f2 : OMA.Fm (b 2 - b 1) < OMA.Fm (b 1 - b 0) := by linarith
      have o2 := (hF.lt_iff_gt m21 m10).mp f2
      have f3 : OMA.Fm (b 3 - b 2) < OMA.Fm (2 * π - (b 3 - b 0)) := by linarith
      have o3 := (hF.lt_iff_gt m32 mg).mp f3
      linarith
    · exact h
    · exfalso
      have f1 : OMA.Fm (b 3 - b 1) < OMA.Fm π := (hF.lt_iff_gt m31 mpi).mpr h
      rw [OMA.F_pi] at f1
      have f2 : OMA.Fm (b 1 - b 0) < OMA.Fm (b 2 - b 1) := by linarith
      have o2 := (hF.lt_iff_gt m10 m21).mp f2
      have f3 : OMA.Fm (2 * π - (b 3 - b 0)) < OMA.Fm (b 3 - b 2) := by linarith
      have o3 := (hF.lt_iff_gt mg m32).mp f3
      linarith
  have e20 : OMA.Fm (b 2 - b 0) = 0 := by rw [key1, OMA.F_pi]
  have e31 : OMA.Fm (b 3 - b 1) = 0 := by rw [key2, OMA.F_pi]
  have q1 : OMA.Fm (b 2 - b 1) = OMA.Fm (b 1 - b 0) := by linarith
  have q2 := hF.injOn m21 m10 q1
  intro k
  fin_cases k <;> simp <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_423552.main := by
  intro x hx
  obtain ⟨hcirc, hinj, hder⟩ := hx
  have heq : ∀ i, ∑ j, OMA.G (x i) (x j) = 0 := by
    intro i
    fin_cases i
    · exact OMA.crit0 x hinj (hder 0)
    · exact OMA.crit1 x hinj (hder 1)
    · exact OMA.crit2 x hinj (hder 2)
    · exact OMA.crit3 x hinj (hder 3)
  choose a ha1 ha2 ha3 using fun i => OMA.angle (x i) (hcirc i)
  have hainj : Function.Injective a := by
    intro i j hij; apply hinj; rw [ha3 i, ha3 j, hij]
  have hmono : Monotone (a ∘ Tuple.sort a) := Tuple.monotone_sort a
  have hsm : StrictMono (a ∘ Tuple.sort a) :=
    hmono.strictMono_of_injective (hainj.comp (Tuple.sort a).injective)
  have E : ∀ k : Fin 4, OMA.Fm ((a ∘ Tuple.sort a) 0 - (a ∘ Tuple.sort a) k) +
      OMA.Fm ((a ∘ Tuple.sort a) 1 - (a ∘ Tuple.sort a) k) +
      OMA.Fm ((a ∘ Tuple.sort a) 2 - (a ∘ Tuple.sort a) k) +
      OMA.Fm ((a ∘ Tuple.sort a) 3 - (a ∘ Tuple.sort a) k) = 0 := by
    intro k
    have h := heq (Tuple.sort a k)
    rw [← Equiv.sum_comp (Tuple.sort a)] at h
    simp only [Fin.sum_univ_four, ha3, OMA.G_angle] at h
    simpa only [Function.comp] using h
  have hw : (a ∘ Tuple.sort a) 3 - (a ∘ Tuple.sort a) 0 < 2 * π := by
    have := ha2 (Tuple.sort a 3)
    have := ha1 (Tuple.sort a 0)
    simp only [Function.comp]
    linarith
  have hres := OMA.comb (a ∘ Tuple.sort a) hsm hw E
  refine ⟨Tuple.sort a, a (Tuple.sort a 0), fun k => ?_⟩
  rw [ha3 (Tuple.sort a k)]
  have hk := hres k
  simp only [Function.comp] at hk
  rw [hk]
