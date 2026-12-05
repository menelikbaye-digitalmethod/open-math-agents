import OMAStatements.S_mo_443520

open scoped BigOperators InnerProductSpace

namespace OMA.P443520
open Complex


noncomputable def kk (s : ℂ) : ℝ := 2 * ((1 - s)⁻¹).re - 1

noncomputable def dir (h : ℝ) (t : ℂ) : ℝ :=
  -kk ((0:ℝ) * t) + 3 * kk ((h:ℝ) * t) - 3 * kk ((2*h:ℝ) * t) + kk ((3*h:ℝ) * t)

noncomputable def U (h : ℝ) (x y : ℂ) : ℝ := dir h (x + y) - dir h (x - y) - 2 * dir h y

lemma kk_real (r : ℝ) : kk (r : ℂ) = 2 * (1 - r)⁻¹ - 1 := by
  unfold kk
  rw [show (1:ℂ) - r = ((1 - r : ℝ) : ℂ) by push_cast; ring, ← ofReal_inv, ofReal_re]

lemma key_id (u : ℂ) (h1 : 1 - u ≠ 0) (h2 : 1 - 2 * u ≠ 0) (h3 : 1 - 3 * u ≠ 0) :
    -(1:ℂ) + 3 * (1 - u)⁻¹ - 3 * (1 - 2 * u)⁻¹ + (1 - 3 * u)⁻¹
      = 6 * (u ^ 3 / ((1 - u) * (1 - 2 * u) * (1 - 3 * u))) := by
  have h2' : 1 - u * 2 ≠ 0 := by rwa [mul_comm]
  have h3' : 1 - u * 3 ≠ 0 := by rwa [mul_comm]
  field_simp
  ring

lemma dir_eq (h : ℝ) (t : ℂ) (h1 : (1:ℂ) - h * t ≠ 0) (h2 : (1:ℂ) - 2 * (h * t) ≠ 0)
    (h3 : (1:ℂ) - 3 * (h * t) ≠ 0) :
    dir h t = 12 * h ^ 3 * (t ^ 3 / ((1 - h * t) * (1 - 2 * (h * t)) * (1 - 3 * (h * t)))).re := by
  have key := key_id ((h:ℂ) * t) h1 h2 h3
  have e : (6:ℂ) * (((h:ℂ) * t) ^ 3 / ((1 - h * t) * (1 - 2 * (h * t)) * (1 - 3 * (h * t))))
      = ((6 * h ^ 3 : ℝ) : ℂ) * (t ^ 3 / ((1 - h * t) * (1 - 2 * (h * t)) * (1 - 3 * (h * t)))) := by
    push_cast; ring
  rw [e] at key
  have k2 := congrArg Complex.re key
  rw [re_ofReal_mul] at k2
  simp only [add_re, sub_re, neg_re, one_re] at k2
  unfold dir kk
  push_cast
  simp only [zero_mul, sub_zero, inv_one, one_re]
  rw [show (2:ℂ) * h * t = 2 * (h * t) by ring, show (3:ℂ) * h * t = 3 * (h * t) by ring]
  have r3 : ∀ w : ℂ, ((3:ℂ) * w).re = 3 * w.re := fun w => by simp
  rw [r3, r3] at k2
  linarith

-- error bound for one direction
lemma dir_err (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1 / 10000) (t : ℂ) (ht : ‖t‖ ≤ 2) :
    ‖t ^ 3 / ((1 - h * t) * (1 - 2 * h * t) * (1 - 3 * h * t)) - t ^ 3‖ ≤ 2 / 100 := by
  set u : ℂ := h * t with hu
  have hun : ‖u‖ ≤ 2 * h := by
    rw [hu, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]; nlinarith [norm_nonneg t]
  set P : ℂ := (1 - u) * (1 - 2 * u) * (1 - 3 * u) with hP
  have hPe : (1 - h * t) * (1 - 2 * h * t) * (1 - 3 * h * t) = P := by rw [hP, hu]; ring
  rw [hPe]
  have h1P : ‖1 - P‖ ≤ 6 * ‖u‖ + 11 * ‖u‖ ^ 2 + 6 * ‖u‖ ^ 3 := by
    have : 1 - P = 6 * u - 11 * u ^ 2 + 6 * u ^ 3 := by rw [hP]; ring
    rw [this]
    calc ‖6 * u - 11 * u ^ 2 + 6 * u ^ 3‖ ≤ ‖6 * u - 11 * u ^ 2‖ + ‖6 * u ^ 3‖ := norm_add_le _ _
      _ ≤ ‖6 * u‖ + ‖11 * u ^ 2‖ + ‖6 * u ^ 3‖ := by gcongr; exact norm_sub_le _ _
      _ = 6 * ‖u‖ + 11 * ‖u‖ ^ 2 + 6 * ‖u‖ ^ 3 := by simp [norm_pow]
  have hu0 := norm_nonneg u
  have hsmall : ‖1 - P‖ ≤ 1 / 500 := by
    have : ‖u‖ ≤ 1 / 5000 := by linarith
    nlinarith [pow_le_pow_left₀ hu0 this 2, pow_le_pow_left₀ hu0 this 3]
  have hPn : 1 - 1 / 500 ≤ ‖P‖ := by
    have := norm_sub_norm_le (1:ℂ) P
    simp at this; linarith
  have hP0 : P ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hPn; norm_num at hPn
  have ht3 : ‖t ^ 3‖ ≤ 8 := by
    rw [norm_pow]; nlinarith [norm_nonneg t, pow_le_pow_left₀ (norm_nonneg t) ht 3]
  have : t ^ 3 / P - t ^ 3 = t ^ 3 * (1 - P) / P := by field_simp
  rw [this, norm_div, norm_mul, div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg (t ^ 3), norm_nonneg (1 - P), mul_le_mul ht3 hsmall (norm_nonneg _) (by norm_num)]


lemma ne_of_small (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1 / 10000) (t : ℂ) (ht : ‖t‖ ≤ 2) (c : ℝ)
    (hc : 0 ≤ c) (hc3 : c ≤ 3) : (1:ℂ) - c * (h * t) ≠ 0 := by
  intro h0
  have : (1:ℂ) = c * (h * t) := by linear_combination h0
  have hn := congrArg norm this
  rw [norm_one, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg hc, abs_of_pos hh] at hn
  nlinarith [norm_nonneg t, mul_nonneg hc hh.le]

lemma U_bound (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1 / 10000) (x y : ℂ)
    (hxy : ‖x‖ ^ 2 + ‖y‖ ^ 2 < 1) : |U h x y| ≤ 12 * h ^ 3 * (239 / 100) := by
  have hx : ‖x‖ < 1 := by nlinarith [norm_nonneg x, norm_nonneg y]
  have hy : ‖y‖ < 1 := by nlinarith [norm_nonneg x, norm_nonneg y]
  have n1 : ‖x + y‖ ≤ 2 := by linarith [norm_add_le x y]
  have n2 : ‖x - y‖ ≤ 2 := by linarith [norm_sub_le x y]
  have n3 : ‖y‖ ≤ 2 := by linarith
  have hd : ∀ t : ℂ, ‖t‖ ≤ 2 → dir h t = 12 * h ^ 3 *
      (t ^ 3 / ((1 - h * t) * (1 - 2 * (h * t)) * (1 - 3 * (h * t)))).re := by
    intro t ht
    apply dir_eq
    · simpa using ne_of_small h hh hh1 t ht 1 (by norm_num) (by norm_num)
    · exact_mod_cast ne_of_small h hh hh1 t ht 2 (by norm_num) (by norm_num)
    · exact_mod_cast ne_of_small h hh hh1 t ht 3 (by norm_num) (by norm_num)
  have he : ∀ t : ℂ, ‖t‖ ≤ 2 → ‖t ^ 3 / ((1 - h * t) * (1 - 2 * (h * t)) * (1 - 3 * (h * t)))
      - t ^ 3‖ ≤ 2 / 100 := by
    intro t ht
    have := dir_err h hh hh1 t ht
    rwa [show (2:ℂ) * h * t = 2 * (h * t) by ring, show (3:ℂ) * h * t = 3 * (h * t) by ring] at this
  set Q : ℂ → ℂ := fun t => t ^ 3 / ((1 - h * t) * (1 - 2 * (h * t)) * (1 - 3 * (h * t))) with hQ
  have hU : U h x y = 12 * h ^ 3 * (Q (x + y) - Q (x - y) - 2 * Q y).re := by
    unfold U
    rw [hd _ n1, hd _ n2, hd _ n3]
    simp only [hQ, sub_re, mul_re]
    norm_num
    ring
  have hsplit : Q (x + y) - Q (x - y) - 2 * Q y = 6 * (x ^ 2 * y)
      + ((Q (x + y) - (x + y) ^ 3) - (Q (x - y) - (x - y) ^ 3) - 2 * (Q y - y ^ 3)) := by ring
  have hm : ‖x ^ 2 * y‖ ≤ 385 / 1000 := by
    rw [norm_mul, norm_pow]
    have hy0 := norm_nonneg y
    have hxx : ‖x‖ ^ 2 ≤ 1 - ‖y‖ ^ 2 := by linarith
    calc ‖x‖ ^ 2 * ‖y‖ ≤ (1 - ‖y‖ ^ 2) * ‖y‖ := mul_le_mul_of_nonneg_right hxx hy0
      _ ≤ 385 / 1000 := by nlinarith [sq_nonneg (‖y‖ - 57735 / 100000), mul_nonneg hy0 (sq_nonneg (‖y‖ - 57735 / 100000))]
  have hnorm : ‖Q (x + y) - Q (x - y) - 2 * Q y‖ ≤ 239 / 100 := by
    rw [hsplit]
    have e1 := he _ n1
    have e2 := he _ n2
    have e3 := he _ n3
    calc ‖6 * (x ^ 2 * y) + ((Q (x + y) - (x + y) ^ 3) - (Q (x - y) - (x - y) ^ 3) - 2 * (Q y - y ^ 3))‖
        ≤ ‖6 * (x ^ 2 * y)‖ + (‖Q (x + y) - (x + y) ^ 3‖ + ‖Q (x - y) - (x - y) ^ 3‖
            + ‖2 * (Q y - y ^ 3)‖) := by
          refine (norm_add_le _ _).trans ?_
          gcongr
          refine (norm_sub_le _ _).trans ?_
          gcongr
          exact norm_sub_le _ _
      _ ≤ 239 / 100 := by
          rw [norm_mul, norm_mul]
          simp only [hQ] at e1 e2 e3 ⊢
          have hm' : ‖x‖ ^ 2 * ‖y‖ ≤ 385 / 1000 := by simpa [norm_mul, norm_pow] using hm
          norm_num
          linarith
  rw [hU, abs_mul, abs_of_pos (by positivity)]
  gcongr
  exact (abs_re_le_norm _).trans hnorm


open OMA.S_mo_443520
open scoped InnerProductSpace

section
variable {d : ℕ} (hd : 2 ≤ d)

def i0 : Fin d := ⟨0, by omega⟩
def i1 : Fin d := ⟨1, by omega⟩

lemma i01 : i0 hd ≠ i1 hd := by simp [i0, i1, Fin.ext_iff]

noncomputable def vec (a b : ℝ) : Space d :=
  EuclideanSpace.single (i0 hd) (a:ℂ) + EuclideanSpace.single (i1 hd) (b:ℂ)

lemma inner_vec (a b : ℝ) (z : Space d) :
    inner ℂ (vec hd a b) z = a * z (i0 hd) + b * z (i1 hd) := by
  simp [vec, EuclideanSpace.inner_single_left]

lemma vec0 (a b : ℝ) : vec hd a b (i0 hd) = a := by
  simp [vec, (i01 hd).symm]

lemma vec1 (a b : ℝ) : vec hd a b (i1 hd) = b := by
  simp [vec, i01 hd]

lemma norm_vec (a b : ℝ) : ‖vec hd a b‖ ≤ |a| + |b| :=
  (norm_add_le _ _).trans (by simp)

noncomputable def ptT (a b : ℝ) : Ball d :=
  if hab : |a| + |b| < 1 then ⟨vec hd a b, lt_of_le_of_lt (norm_vec hd a b) hab⟩ else ⟨0, by simp⟩

lemma ptT_val (a b : ℝ) (hab : |a| + |b| < 1) : (ptT hd a b).1 = vec hd a b := by
  simp [ptT, hab]

lemma coords (z : Space d) : ‖z (i0 hd)‖ ^ 2 + ‖z (i1 hd)‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => ‖z i‖ ^ 2)
    (Finset.subset_univ {i0 hd, i1 hd}) (fun _ _ _ => by positivity)
  rwa [Finset.sum_pair (i01 hd)] at this

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Ball d) ℝ]

noncomputable def Kf (w : Ball d) : H := RKHS.kerFun H w (1:ℝ)

noncomputable def Dir (h s1 s2 : ℝ) : H :=
  -Kf (ptT hd 0 0) + (3:ℝ) • Kf (ptT hd (h * s1) (h * s2)) - (3:ℝ) • Kf (ptT hd (2 * h * s1) (2 * h * s2))
    + Kf (ptT hd (3 * h * s1) (3 * h * s2))

noncomputable def uu (h : ℝ) : H := Dir (H := H) hd h 1 1 - Dir hd h 1 (-1) - (2:ℝ) • Dir hd h 0 1

variable (hk : ∀ z w : Ball d, RKHS.kernel H z w 1 = harmonicKernel z w)
include hk

lemma kval (w z : Ball d) : (Kf (H := H) w) z = kk (inner ℂ w.1 z.1) := by
  simp only [Kf, RKHS.kerFun_apply, hk, harmonicKernel, kk]

lemma kval' (a b : ℝ) (hab : |a| + |b| < 1) (z : Ball d) :
    (Kf (H := H) (ptT hd a b)) z = kk (a * z.1 (i0 hd) + b * z.1 (i1 hd)) := by
  rw [kval hk, ptT_val hd a b hab, inner_vec]

lemma dval (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1 / 10000) (s1 s2 : ℝ) (hs1 : |s1| ≤ 1) (hs2 : |s2| ≤ 1)
    (z : Ball d) : (Dir (H := H) hd h s1 s2) z = dir h (s1 * z.1 (i0 hd) + s2 * z.1 (i1 hd)) := by
  have hb : ∀ c : ℝ, 0 ≤ c → c ≤ 3 → |c * h * s1| + |c * h * s2| < 1 := by
    intro c c0 c3
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg c0, abs_of_nonneg h0]
    nlinarith [abs_nonneg s1, abs_nonneg s2, mul_nonneg c0 h0]
  have e1 := kval' hd hk (H := H) (h * s1) (h * s2) (by simpa using hb 1 (by norm_num) (by norm_num)) z
  have e2 := kval' hd hk (H := H) (2 * h * s1) (2 * h * s2) (hb 2 (by norm_num) (by norm_num)) z
  have e3 := kval' hd hk (H := H) (3 * h * s1) (3 * h * s2) (hb 3 (by norm_num) (by norm_num)) z
  have e0 := kval' hd hk (H := H) 0 0 (by norm_num) z
  simp only [Dir, RKHS.coe_add, RKHS.coe_sub, RKHS.coe_neg, RKHS.coe_smul, Pi.add_apply,
    Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, e0, e1, e2, e3]
  unfold dir
  push_cast
  ring_nf

lemma uu_apply (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1 / 10000) (z : Ball d) :
    (uu (H := H) hd h) z = U h (z.1 (i0 hd)) (z.1 (i1 hd)) := by
  simp only [uu, RKHS.coe_sub, RKHS.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [dval hd hk h h0 h1 1 1 (by norm_num) (by norm_num), dval hd hk h h0 h1 1 (-1) (by norm_num) (by norm_num),
    dval hd hk h h0 h1 0 1 (by norm_num) (by norm_num)]
  unfold U
  push_cast
  ring_nf

omit hk in
lemma kin (w : Ball d) (f : H) : inner ℝ (Kf (H := H) w) f = f w := by
  simp [Kf]

omit hk in
lemma dirin (h s1 s2 : ℝ) (f : H) : inner ℝ (Dir (H := H) hd h s1 s2) f =
    -f (ptT hd 0 0) + 3 * f (ptT hd (h * s1) (h * s2)) - 3 * f (ptT hd (2 * h * s1) (2 * h * s2))
      + f (ptT hd (3 * h * s1) (3 * h * s2)) := by
  simp only [Dir, inner_add_left, inner_sub_left, inner_neg_left, real_inner_smul_left, kin]

omit hk in
lemma uuin (h : ℝ) (f : H) : inner ℝ (uu (H := H) hd h) f =
    inner ℝ (Dir (H := H) hd h 1 1) f - inner ℝ (Dir (H := H) hd h 1 (-1)) f
      - 2 * inner ℝ (Dir (H := H) hd h 0 1) f := by
  simp only [uu, inner_sub_left, real_inner_smul_left]

end

noncomputable def dirR (h t : ℝ) : ℝ :=
  -(2 * (1 - 0 * t)⁻¹ - 1) + 3 * (2 * (1 - h * t)⁻¹ - 1) - 3 * (2 * (1 - (2 * h) * t)⁻¹ - 1)
    + (2 * (1 - (3 * h) * t)⁻¹ - 1)

noncomputable def UR (h a b : ℝ) : ℝ := dirR h (a + b) - dirR h (a - b) - 2 * dirR h b

lemma dir_ofReal (h t : ℝ) : dir h (t : ℂ) = dirR h t := by
  unfold dir dirR
  simp only [← ofReal_mul, kk_real]

lemma U_ofReal (h a b : ℝ) : U h (a : ℂ) (b : ℂ) = UR h a b := by
  unfold U UR
  rw [← ofReal_add, ← ofReal_sub, dir_ofReal, dir_ofReal, dir_ofReal]

section
variable {d : ℕ} (hd : 2 ≤ d)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Ball d) ℝ]
variable (hk : ∀ z w : Ball d, RKHS.kernel H z w 1 = harmonicKernel z w)
include hk

lemma uu_at (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1 / 10000) (a b : ℝ) (hab : |a| + |b| < 1) :
    (uu (H := H) hd h) (ptT hd a b) = UR h a b := by
  rw [uu_apply hd hk h h0 h1, ptT_val hd a b hab, vec0, vec1, U_ofReal]

lemma uu_norm : 860 * (1 / 10000 : ℝ) ^ 6 < inner ℝ (uu (H := H) hd (1 / 10000)) (uu hd (1 / 10000)) := by
  rw [uuin, dirin, dirin, dirin]
  have hu := uu_at (H := H) hd hk (1 / 10000) (by norm_num) le_rfl
  rw [hu 0 0 (by norm_num)]
  rw [hu _ _ (by norm_num [abs_of_pos]), hu _ _ (by norm_num [abs_of_pos]), hu _ _ (by norm_num [abs_of_pos]),
    hu _ _ (by norm_num [abs_of_pos, abs_of_neg]), hu _ _ (by norm_num [abs_of_pos, abs_of_neg]),
    hu _ _ (by norm_num [abs_of_pos, abs_of_neg]),
    hu _ _ (by norm_num [abs_of_pos]), hu _ _ (by norm_num [abs_of_pos]), hu _ _ (by norm_num [abs_of_pos])]
  norm_num [UR, dirR]

end

end OMA.P443520

open OMA.P443520 in
theorem OMA.solution : type_of% @OMA.S_mo_443520.main := by
  intro d hd H _ _ _ _ hk
  set C : ℝ := 10 ^ 12 / (288 / 10) with hC
  have hC0 : 0 < C := by rw [hC]; norm_num
  set u : H := uu hd (1 / 10000) with hu
  set K0 : H := Kf (ptT hd 0 0) with hK0
  have k0v : ∀ z : OMA.S_mo_443520.Ball d, K0 z = 1 := fun z => by
    rw [hK0, kval' hd hk 0 0 (by norm_num) z]; norm_num [kk]
  have ub : ∀ z : OMA.S_mo_443520.Ball d, |C * u z| < 1 := fun z => by
    rw [hu, uu_apply hd hk _ (by norm_num) le_rfl]
    have hz := coords hd z.1
    have z2 : ‖z.1‖ ^ 2 < 1 := by nlinarith [z.2, norm_nonneg z.1]
    have hb := U_bound (1 / 10000) (by norm_num) le_rfl _ _ (lt_of_le_of_lt hz z2)
    rw [abs_mul, abs_of_pos hC0]
    calc C * |U (1 / 10000) (z.1 (i0 hd)) (z.1 (i1 hd))| ≤ C * (12 * (1 / 10000) ^ 3 * (239 / 100)) := by
          gcongr
      _ < 1 := by rw [hC]; norm_num
  refine ⟨K0 + C • u, K0 - C • u, ?_, ?_, ?_⟩
  · intro z
    have := ub z
    rw [abs_lt] at this
    simp only [RKHS.coe_add, RKHS.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, k0v]
    linarith
  · intro z
    have := ub z
    rw [abs_lt] at this
    simp only [RKHS.coe_sub, RKHS.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, k0v]
    linarith
  · have hn : 860 * (1 / 10000 : ℝ) ^ 6 < inner ℝ u u := uu_norm hd hk
    have h00 : inner ℝ K0 K0 = 1 := by rw [hK0, kin, ← hK0, k0v]
    rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, h00, real_inner_comm K0 u]
    have h2 : C * (C * (860 * (1 / 10000 : ℝ) ^ 6)) < C * (C * inner ℝ u u) := by
      gcongr
    have h3 : 1 < C * (C * (860 * (1 / 10000 : ℝ) ^ 6)) := by rw [hC]; norm_num
    have h4 : 1 < C * (C * inner ℝ u u) := lt_trans h3 h2
    ring_nf
    ring_nf at h4
    linarith
