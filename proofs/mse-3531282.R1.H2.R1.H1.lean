import OMAReductions.R_mse_3531282_R1_H2_R1

/-!
The translated polar image fits through 0.56067994782 and throughout the
remaining interval where its maximum transverse half-width is below one.
The initial estimates below cover the range through 14/25. For small angles, bound the
cosine of the original angle from above by its degree-four Taylor polynomial
and the cosine of the enlarged angle from below by its degree-ten polynomial.
On each rational parameter interval, certify the remaining degree-seven
polynomial by an interval substitution with nonnegative coefficients.
-/

open Real Set
namespace PolarBoundary

private lemma integrate_nonneg {f g : ℝ → ℝ} (at_zero : 0 ≤ f 0)
    (hf : Differentiable ℝ f) (hg : ∀ x, deriv f x = g x) (hgpos : ∀ x, 0 ≤ x → 0 ≤ g x) :
    ∀ x, 0 ≤ x → 0 ≤ f x := by
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ)) hf.continuous.continuousOn hf.differentiableOn
    (fun x hx => by rw [hg]; exact hgpos x (interior_subset hx))
  exact fun x hx => at_zero.trans (hm (by simp) hx hx)

private theorem t0 (x : ℝ) (_ : 0 ≤ x) : 0 ≤ 1-cos x := sub_nonneg.mpr (cos_le_one _)

private theorem t1 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (x) - sin x := by
  apply integrate_nonneg (f := fun x : ℝ => (x) - sin x) (g := fun x : ℝ => (1) - cos x)
  · norm_num
  · fun_prop
  · intro x
    simp (disch := fun_prop) [deriv_fun_sub]
    all_goals ring
  · exact t0

private theorem t2 : ∀ x : ℝ, 0 ≤ x → 0 ≤ cos x - (1 - x^2/2) := by
  apply integrate_nonneg (f := fun x : ℝ => cos x - (1 - x^2/2)) (g := fun x : ℝ => (x) - sin x)
  · norm_num
  · fun_prop
  · intro x
    simp (disch := fun_prop) [deriv_fun_sub, deriv_fun_pow, div_eq_mul_inv]
    all_goals ring
  · exact t1

private theorem t3 : ∀ x : ℝ, 0 ≤ x → 0 ≤ sin x - (x - x^3/6) := by
  apply integrate_nonneg (f := fun x : ℝ => sin x - (x - x^3/6)) (g := fun x : ℝ => cos x - (1 - x^2/2))
  · norm_num
  · fun_prop
  · intro x
    simp (disch := fun_prop) [deriv_fun_sub, deriv_fun_add, deriv_fun_pow, div_eq_mul_inv]
    all_goals ring
  · exact t2

private theorem t4 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (1 - x^2/2 + x^4/24) - cos x := by
  apply integrate_nonneg (f := fun x : ℝ => (1 - x^2/2 + x^4/24) - cos x) (g := fun x : ℝ => sin x - (x - x^3/6))
  · norm_num
  · fun_prop
  · intro x
    simp (disch := fun_prop) [deriv_fun_sub, deriv_fun_add, deriv_fun_pow, div_eq_mul_inv]
    all_goals ring
  · exact t3

private theorem t5 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (x - x^3/6 + x^5/120) - sin x := by
  apply integrate_nonneg (f := fun x : ℝ => (x - x^3/6 + x^5/120) - sin x) (g := fun x : ℝ => (1 - x^2/2 + x^4/24) - cos x)
  · norm_num
  · fun_prop
  · intro x
    simp (disch := fun_prop) [deriv_fun_sub, deriv_fun_add, deriv_fun_pow, div_eq_mul_inv]
    all_goals ring
  · exact t4

private theorem t6 : ∀ x : ℝ, 0 ≤ x → 0 ≤ cos x - (1 - x^2/2 + x^4/24 - x^6/720) := by
  apply integrate_nonneg (f := fun x : ℝ => cos x - (1 - x^2/2 + x^4/24 - x^6/720)) (g := fun x : ℝ => (x - x^3/6 + x^5/120) - sin x)
  · norm_num
  · fun_prop
  · intro x
    simp (disch := fun_prop) [deriv_fun_sub, deriv_fun_add, deriv_fun_pow, div_eq_mul_inv]
    all_goals ring
  · exact t5

private theorem t7 : ∀ x : ℝ, 0 ≤ x → 0 ≤ sin x - (x - x^3/6 + x^5/120 - x^7/5040) := by
  apply integrate_nonneg (f := fun x : ℝ => sin x - (x - x^3/6 + x^5/120 - x^7/5040)) (g := fun x : ℝ => cos x - (1 - x^2/2 + x^4/24 - x^6/720))
  · norm_num
  · fun_prop
  · intro x
    simp (disch := fun_prop) [deriv_fun_sub, deriv_fun_add, deriv_fun_pow, div_eq_mul_inv]
    all_goals ring
  · exact t6

private theorem t8 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320) - cos x := by
  apply integrate_nonneg (f := fun x : ℝ => (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320) - cos x) (g := fun x : ℝ => sin x - (x - x^3/6 + x^5/120 - x^7/5040))
  · norm_num
  · fun_prop
  · intro x
    simp (disch := fun_prop) [deriv_fun_sub, deriv_fun_add, deriv_fun_pow, div_eq_mul_inv]
    all_goals ring
  · exact t7

private theorem t9 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880) - sin x := by
  apply integrate_nonneg (f := fun x : ℝ => (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880) - sin x) (g := fun x : ℝ => (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320) - cos x)
  · norm_num
  · fun_prop
  · intro x
    simp (disch := fun_prop) [deriv_fun_sub, deriv_fun_add, deriv_fun_pow, div_eq_mul_inv]
    all_goals ring
  · exact t8

private theorem t10 : ∀ x : ℝ, 0 ≤ x → 0 ≤ cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800) := by
  apply integrate_nonneg (f := fun x : ℝ => cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800)) (g := fun x : ℝ => (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880) - sin x)
  · norm_num
  · fun_prop
  · intro x
    simp (disch := fun_prop) [deriv_fun_sub, deriv_fun_add, deriv_fun_pow, div_eq_mul_inv]
    all_goals ring
  · exact t9

private noncomputable def upRadius (b x : ℝ) := 2*b*(1000001/1000000)*(1-x/2+x^2/24)
private noncomputable def lowCos (k x : ℝ) :=
  let w := k^2*x
  1-w/2+w^2/24-w^3/720+w^4/40320-w^5/3628800
private noncomputable def slack (b k d x : ℝ) :=
  let u := upRadius b x
  1-u^2+2*d*u*lowCos k x-d^2
private theorem parameterize {a b x : ℝ} (ha : a ≤ x) (hb : x < b) :
    ∃ y : ℝ, 0 ≤ y ∧ x = (a+b*y)/(1+y) := by
  let y := (x-a)/(b-x)
  have h : 0 ≤ y := div_nonneg (sub_nonneg.mpr ha) (sub_pos.mpr hb).le
  refine ⟨y,h,?_⟩
  apply (eq_div_iff (show 1+y ≠ 0 by positivity)).2
  have hrel : y*(b-x) = x-a := by dsimp [y]; field_simp [(sub_pos.mpr hb).ne']
  linarith only [hrel]

private theorem b1c0 {x : ℝ} (hl : 0 ≤ x) (hh : x < (63/200)) : 0 ≤ slack (109/200) (10000/2809) (13/100) x := by
  obtain ⟨y,hy,rfl⟩ := parameterize hl hh
  have hp : 0 < 1+y := by positivity
  unfold slack upRadius lowCos
  dsimp only
  field_simp
  ring_nf
  positivity

private theorem b1c1 {x : ℝ} (hl : (63/200) ≤ x) (hh : x < (63/100)) : 0 ≤ slack (109/200) (10000/2809) (13/100) x := by
  obtain ⟨y,hy,rfl⟩ := parameterize hl hh
  have hp : 0 < 1+y := by positivity
  unfold slack upRadius lowCos
  dsimp only
  field_simp
  ring_nf
  positivity

private theorem band1 {x : ℝ} (hlo : 0 ≤ x) (hhi : x < 63/100) : 0 ≤ slack (109/200) (10000/2809) (13/100) x := by
  by_cases h0 : x < (63/200)
  · exact b1c0 (by linarith) h0
  exact b1c1 (by linarith) hhi

private theorem b2c0 {x : ℝ} (hl : 0 ≤ x) (hh : x < (63/400)) : 0 ≤ slack (553/1000) (40000/11881) (7/50) x := by
  obtain ⟨y,hy,rfl⟩ := parameterize hl hh
  have hp : 0 < 1+y := by positivity
  unfold slack upRadius lowCos
  dsimp only
  field_simp
  ring_nf
  positivity

private theorem b2c1 {x : ℝ} (hl : (63/400) ≤ x) (hh : x < (63/200)) : 0 ≤ slack (553/1000) (40000/11881) (7/50) x := by
  obtain ⟨y,hy,rfl⟩ := parameterize hl hh
  have hp : 0 < 1+y := by positivity
  unfold slack upRadius lowCos
  dsimp only
  field_simp
  ring_nf
  positivity

private theorem b2c2 {x : ℝ} (hl : (63/200) ≤ x) (hh : x < (63/100)) : 0 ≤ slack (553/1000) (40000/11881) (7/50) x := by
  obtain ⟨y,hy,rfl⟩ := parameterize hl hh
  have hp : 0 < 1+y := by positivity
  unfold slack upRadius lowCos
  dsimp only
  field_simp
  ring_nf
  positivity

private theorem band2 {x : ℝ} (hlo : 0 ≤ x) (hhi : x < 63/100) : 0 ≤ slack (553/1000) (40000/11881) (7/50) x := by
  by_cases h0 : x < (63/400)
  · exact b2c0 (by linarith) h0
  by_cases h1 : x < (63/200)
  · exact b2c1 (by linarith) h1
  exact b2c2 (by linarith) hhi

private theorem b3c0 {x : ℝ} (hl : 0 ≤ x) (hh : x < (63/400)) : 0 ≤ slack (557/1000) (1000000/305809) (29/200) x := by
  obtain ⟨y,hy,rfl⟩ := parameterize hl hh
  have hp : 0 < 1+y := by positivity
  unfold slack upRadius lowCos
  dsimp only
  field_simp
  ring_nf
  positivity

private theorem b3c1 {x : ℝ} (hl : (63/400) ≤ x) (hh : x < (63/200)) : 0 ≤ slack (557/1000) (1000000/305809) (29/200) x := by
  obtain ⟨y,hy,rfl⟩ := parameterize hl hh
  have hp : 0 < 1+y := by positivity
  unfold slack upRadius lowCos
  dsimp only
  field_simp
  ring_nf
  positivity

private theorem b3c2 {x : ℝ} (hl : (63/200) ≤ x) (hh : x < (63/100)) : 0 ≤ slack (557/1000) (1000000/305809) (29/200) x := by
  obtain ⟨y,hy,rfl⟩ := parameterize hl hh
  have hp : 0 < 1+y := by positivity
  unfold slack upRadius lowCos
  dsimp only
  field_simp
  ring_nf
  positivity

private theorem band3 {x : ℝ} (hlo : 0 ≤ x) (hhi : x < 63/100) : 0 ≤ slack (557/1000) (1000000/305809) (29/200) x := by
  by_cases h0 : x < (63/400)
  · exact b3c0 (by linarith) h0
  by_cases h1 : x < (63/200)
  · exact b3c1 (by linarith) h1
  exact b3c2 (by linarith) hhi

private theorem b4c0 {x : ℝ} (hl : 0 ≤ x) (hh : x < (63/400)) : 0 ≤ slack (559/1000) (1000000/310249) (37/250) x := by
  obtain ⟨y,hy,rfl⟩ := parameterize hl hh
  have hp : 0 < 1+y := by positivity
  unfold slack upRadius lowCos
  dsimp only
  field_simp
  ring_nf
  positivity

private theorem b4c1 {x : ℝ} (hl : (63/400) ≤ x) (hh : x < (189/800)) : 0 ≤ slack (559/1000) (1000000/310249) (37/250) x := by
  obtain ⟨y,hy,rfl⟩ := parameterize hl hh
  have hp : 0 < 1+y := by positivity
  unfold slack upRadius lowCos
  dsimp only
  field_simp
  ring_nf
  positivity

private theorem b4c2 {x : ℝ} (hl : (189/800) ≤ x) (hh : x < (63/200)) : 0 ≤ slack (559/1000) (1000000/310249) (37/250) x := by
  obtain ⟨y,hy,rfl⟩ := parameterize hl hh
  have hp : 0 < 1+y := by positivity
  unfold slack upRadius lowCos
  dsimp only
  field_simp
  ring_nf
  positivity

private theorem b4c3 {x : ℝ} (hl : (63/200) ≤ x) (hh : x < (63/100)) : 0 ≤ slack (559/1000) (1000000/310249) (37/250) x := by
  obtain ⟨y,hy,rfl⟩ := parameterize hl hh
  have hp : 0 < 1+y := by positivity
  unfold slack upRadius lowCos
  dsimp only
  field_simp
  ring_nf
  positivity

private theorem band4 {x : ℝ} (hlo : 0 ≤ x) (hhi : x < 63/100) : 0 ≤ slack (559/1000) (1000000/310249) (37/250) x := by
  by_cases h0 : x < (63/400)
  · exact b4c0 (by linarith) h0
  by_cases h1 : x < (189/800)
  · exact b4c1 (by linarith) h1
  by_cases h2 : x < (63/200)
  · exact b4c2 (by linarith) h2
  exact b4c3 (by linarith) hhi

private theorem b5c0 {x : ℝ} (hl : 0 ≤ x) (hh : x < (63/400)) : 0 ≤ slack (5597/10000) (1000000/312481) (149/1000) x := by
  obtain ⟨y,hy,rfl⟩ := parameterize hl hh
  have hp : 0 < 1+y := by positivity
  unfold slack upRadius lowCos
  dsimp only
  field_simp
  ring_nf
  positivity

private theorem b5c1 {x : ℝ} (hl : (63/400) ≤ x) (hh : x < (189/800)) : 0 ≤ slack (5597/10000) (1000000/312481) (149/1000) x := by
  obtain ⟨y,hy,rfl⟩ := parameterize hl hh
  have hp : 0 < 1+y := by positivity
  unfold slack upRadius lowCos
  dsimp only
  field_simp
  ring_nf
  positivity

private theorem b5c2 {x : ℝ} (hl : (189/800) ≤ x) (hh : x < (63/200)) : 0 ≤ slack (5597/10000) (1000000/312481) (149/1000) x := by
  obtain ⟨y,hy,rfl⟩ := parameterize hl hh
  have hp : 0 < 1+y := by positivity
  unfold slack upRadius lowCos
  dsimp only
  field_simp
  ring_nf
  positivity

private theorem b5c3 {x : ℝ} (hl : (63/200) ≤ x) (hh : x < (63/100)) : 0 ≤ slack (5597/10000) (1000000/312481) (149/1000) x := by
  obtain ⟨y,hy,rfl⟩ := parameterize hl hh
  have hp : 0 < 1+y := by positivity
  unfold slack upRadius lowCos
  dsimp only
  field_simp
  ring_nf
  positivity

private theorem band5 {x : ℝ} (hlo : 0 ≤ x) (hhi : x < 63/100) : 0 ≤ slack (5597/10000) (1000000/312481) (149/1000) x := by
  by_cases h0 : x < (63/400)
  · exact b5c0 (by linarith) h0
  by_cases h1 : x < (189/800)
  · exact b5c1 (by linarith) h1
  by_cases h2 : x < (63/200)
  · exact b5c2 (by linarith) h2
  exact b5c3 (by linarith) hhi

private theorem b6c0 {x : ℝ} (hl : 0 ≤ x) (hh : x < (63/400)) : 0 ≤ slack (14/25) (100000000/31326409) (3/20) x := by
  obtain ⟨y,hy,rfl⟩ := parameterize hl hh
  have hp : 0 < 1+y := by positivity
  unfold slack upRadius lowCos
  dsimp only
  field_simp
  ring_nf
  positivity

private theorem b6c1 {x : ℝ} (hl : (63/400) ≤ x) (hh : x < (189/800)) : 0 ≤ slack (14/25) (100000000/31326409) (3/20) x := by
  obtain ⟨y,hy,rfl⟩ := parameterize hl hh
  have hp : 0 < 1+y := by positivity
  unfold slack upRadius lowCos
  dsimp only
  field_simp
  ring_nf
  positivity

private theorem b6c2 {x : ℝ} (hl : (189/800) ≤ x) (hh : x < (63/200)) : 0 ≤ slack (14/25) (100000000/31326409) (3/20) x := by
  obtain ⟨y,hy,rfl⟩ := parameterize hl hh
  have hp : 0 < 1+y := by positivity
  unfold slack upRadius lowCos
  dsimp only
  field_simp
  ring_nf
  positivity

private theorem b6c3 {x : ℝ} (hl : (63/200) ≤ x) (hh : x < (63/100)) : 0 ≤ slack (14/25) (100000000/31326409) (3/20) x := by
  obtain ⟨y,hy,rfl⟩ := parameterize hl hh
  have hp : 0 < 1+y := by positivity
  unfold slack upRadius lowCos
  dsimp only
  field_simp
  ring_nf
  positivity

private theorem band6 {x : ℝ} (hlo : 0 ≤ x) (hhi : x < 63/100) : 0 ≤ slack (14/25) (100000000/31326409) (3/20) x := by
  by_cases h0 : x < (63/400)
  · exact b6c0 (by linarith) h0
  by_cases h1 : x < (189/800)
  · exact b6c1 (by linarith) h1
  by_cases h2 : x < (63/200)
  · exact b6c2 (by linarith) h2
  exact b6c3 (by linarith) hhi

set_option maxHeartbeats 800000 in
private theorem fit_band {s t a b k d : ℝ} (ha : 0<a) (hlo : a ≤ s) (hhi : s ≤ b)
    (hb : b ≤ 14/25) (hkpos : 0 < k) (hk4 : k ≤ 4) (hka : k*a^2=1)
    (hprod : s*t=1) (hd : 0 ≤ d) (hd15 : d ≤ 15/100)
    (certificate : ∀ x : ℝ, 0 ≤ x → x < 63/100 → 0 ≤ slack b k d x) :
    ∀ θ ∈ Set.Icc (-(π/2)) (π/2),
      let R := 2*s*(1000001/1000000)*cos θ
      R^2 - 2*d*R*cos ((t/s)*θ) + d^2 ≤ 1 := by
  intro θ hθ
  have hs : 0 < s := lt_of_lt_of_le ha hlo
  have ht : 0 < t := by by_contra! hf; nlinarith [mul_nonpos_of_nonneg_of_nonpos hs.le hf]
  have hts : t/s ≤ k := by
    have hsq := mul_self_le_mul_self ha.le hlo
    have hm : 1 ≤ k*s^2 := by nlinarith [mul_nonneg hkpos.le (sub_nonneg.mpr hsq)]
    have hts1 : t ≤ k*s := by
      apply (mul_le_mul_iff_left₀ hs).mp
      nlinarith only [hm,hprod]
    exact (div_le_iff₀ hs).2 hts1
  let z := |θ|
  have hz : 0 ≤ z := abs_nonneg _
  have hzlim : z ≤ π/2 := abs_le.mpr hθ
  have he : cos θ = cos z := (Real.cos_abs _).symm
  have hek : cos ((t/s)*θ) = cos ((t/s)*z) := by
    rw [← Real.cos_abs ((t/s)*θ), abs_mul, abs_of_nonneg (div_nonneg ht.le hs.le)]
  dsimp only
  rw [he,hek]
  let q := 2*s*(1000001/1000000)*cos z
  change q^2-2*d*q*cos ((t/s)*z)+d^2 ≤ 1
  have hcos : 0 ≤ cos z := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hzlim⟩
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hdd : d^2 ≤ 1 := by nlinarith [mul_self_le_mul_self hd hd15]
  by_cases hlarge : π/4 ≤ z
  · have htr := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos] : z ≤ π) hlarge
    rw [Real.cos_pi_div_four] at htr
    have hsqrt := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have h71 : cos z ≤ 71/100 := by nlinarith [Real.sqrt_nonneg 2]
    have hqsmall : q ≤ 4/5 := by
      have H := mul_le_mul (le_trans hhi hb) h71 hcos (by norm_num : (0:ℝ) ≤ 14/25)
      dsimp [q]; linarith
    have hbase := Real.neg_one_le_cos ((t/s)*z)
    have H := mul_nonneg (mul_nonneg hd hq) (show 0 ≤ 1+cos ((t/s)*z) by linarith)
    nlinarith [mul_self_le_mul_self (add_nonneg hq hd) (show q+d ≤ 1 by linarith)]
  · have hsmall : z ≤ π/4 := le_of_not_ge hlarge
    have hzz : z^2 < 63/100 := by
      have hbound : z ≤ 315/400 := by linarith [Real.pi_lt_d2]
      nlinarith [mul_self_le_mul_self hz hbound]
    have hc10 := t10 (k*z) (mul_nonneg hkpos.le hz)
    have hlow : lowCos k (z^2) ≤ cos (k*z) := by
      dsimp [lowCos]
      linarith only [hc10]
    have hkz : k*z ≤ π := by nlinarith [mul_nonneg (sub_nonneg.mpr hk4) hz]
    have hccomp := Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (div_nonneg ht.le hs.le) hz) hkz
      (mul_le_mul_of_nonneg_right hts hz)
    have hL := hlow.trans hccomp
    have ht4 := t4 z hz
    have hpol : cos z ≤ 1-z^2/2+(z^2)^2/24 := by nlinarith
    have hu : q ≤ upRadius b (z^2) := by
      have H := mul_le_mul hhi hpol hcos (hhi.trans_lt' hs).le
      unfold q upRadius
      linarith only [H]
    let u := upRadius b (z^2)
    let l := lowCos k (z^2)
    have end_bound : u^2-2*d*u*l+d^2 ≤ 1 := by
      have cert := certificate (z^2) (sq_nonneg _) hzz
      change 0 ≤ 1-u^2+2*d*u*l-d^2 at cert
      linarith
    have hqU : q ≤ u := hu
    have hdiff := mul_nonneg (mul_nonneg hd hq) (sub_nonneg.mpr hL)
    change 0 ≤ d*q*(cos ((t/s)*z)-l) at hdiff
    by_cases h : q ≤ 2*d*l
    · nlinarith only [hdd,hdiff,mul_nonneg hq (sub_nonneg.mpr h)]
    · nlinarith only [end_bound,hdiff,mul_nonneg (sub_nonneg.mpr hqU) (show 0 ≤ u+q-2*d*l by linarith only [h,hqU,hq])]

end PolarBoundary

open PolarBoundary in
private theorem polar_initial : ∀ (s t : ℝ), 53/100 < s → s ≤ 14/25 → s*t = 1 →
    ∃ (c d : ℝ), 1 < c ∧ d^2 ≤ 1 ∧ ∀ θ ∈ Set.Icc (-(π/2)) (π/2),
      let R := 2*s*c*cos θ
      R^2 - 2*d*R*cos ((t/s)*θ) + d^2 ≤ 1 := by
  intro s t lo hi hst
  by_cases h1 : s ≤ (109/200)
  · refine ⟨1000001/1000000, (13/100), by norm_num, by norm_num, ?_⟩
    apply fit_band (a := (53/100)) (b := (109/200)) (k := (10000/2809)) (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hst (by norm_num) (by norm_num)
    exact fun x hx hlim => band1 hx hlim
  by_cases h2 : s ≤ (553/1000)
  · refine ⟨1000001/1000000, (7/50), by norm_num, by norm_num, ?_⟩
    apply fit_band (a := (109/200)) (b := (553/1000)) (k := (40000/11881)) (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hst (by norm_num) (by norm_num)
    exact fun x hx hlim => band2 hx hlim
  by_cases h3 : s ≤ (557/1000)
  · refine ⟨1000001/1000000, (29/200), by norm_num, by norm_num, ?_⟩
    apply fit_band (a := (553/1000)) (b := (557/1000)) (k := (1000000/305809)) (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hst (by norm_num) (by norm_num)
    exact fun x hx hlim => band3 hx hlim
  by_cases h4 : s ≤ (559/1000)
  · refine ⟨1000001/1000000, (37/250), by norm_num, by norm_num, ?_⟩
    apply fit_band (a := (557/1000)) (b := (559/1000)) (k := (1000000/310249)) (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hst (by norm_num) (by norm_num)
    exact fun x hx hlim => band4 hx hlim
  by_cases h5 : s ≤ (5597/10000)
  · refine ⟨1000001/1000000, (149/1000), by norm_num, by norm_num, ?_⟩
    apply fit_band (a := (559/1000)) (b := (5597/10000)) (k := (1000000/312481)) (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hst (by norm_num) (by norm_num)
    exact fun x hx hlim => band5 hx hlim
  refine ⟨1000001/1000000, (3/20), by norm_num, by norm_num, ?_⟩
  apply fit_band (a := (5597/10000)) (b := (14/25)) (k := (100000000/31326409)) (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hst (by norm_num) (by norm_num)
  exact fun x hx hlim => band6 hx hlim


open Real Set
namespace PolarBoundary

private theorem t11 : ∀ x : ℝ, 0 ≤ x → 0 ≤ sin x - (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800) := by
  apply integrate_nonneg (f := fun x : ℝ => sin x - (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800))
    (g := fun x : ℝ => cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800))
  · norm_num
  · fun_prop
  · intro x
    simp (disch := fun_prop) [deriv_fun_sub, deriv_fun_add, deriv_fun_pow, div_eq_mul_inv]
    all_goals ring
  · exact t10

/-- Throughout the indicated interval the polar image has a vertical
half-chord of length greater than one. -/
theorem chord_exceeds_one {s : ℝ} (lo : 560681/1000000 ≤ s) (hi : s ≤ 71/100) :
    1 < 2*s*cos ((7107/5000)*s^2)*sin (7107/5000) := by
  let x : ℝ := (7107/5000)*s^2
  have hs : 0 < s := by linarith
  have xpos : 0 ≤ x := by dsimp [x]; positivity
  have xhi : x ≤ 1 := by
    dsimp [x]
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 71/100+s by linarith)]
  have x6 : x^6 ≤ x^4 := pow_le_pow_of_le_one xpos xhi (by decide)
  let C := 1-x^2/2+x^4/24-x^6/720
  have coslo : C ≤ cos x := by dsimp [C]; linarith only [t6 x xpos]
  have sinlo : (9888610941/10000000000 : ℝ) ≤ sin (7107/5000) := by
    have h := t11 (7107/5000) (by norm_num)
    norm_num at h
    linarith
  have positive : 0 ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg (sub_nonneg.mpr xhi) (show 0 ≤ 1+x by linarith), show 0 ≤ x^4 by positivity]
  have approx : 1 < 2*s*C*(9888610941/10000000000) := by
    by_cases top : s = 71/100
    · subst s
      norm_num [C,x]
    obtain ⟨y,hy,eq⟩ := parameterize lo (lt_of_le_of_ne hi top)
    dsimp [C,x]
    rw [eq]
    have pos : 0 < 1+y := by positivity
    field_simp
    rw [← sub_pos]
    ring_nf
    positivity
  apply approx.trans_le
  exact mul_le_mul (mul_le_mul_of_nonneg_left coslo (by positivity))
    sinlo (by norm_num) (mul_nonneg (by positivity) (positive.trans coslo))

private theorem numerator_nonneg {k θ : ℝ} (hk : 1 ≤ k) (hθ : 0 < θ)
    (bound : k*θ ≤ π) :
    0 ≤ cos θ * sin (k*θ) - k*sin θ*cos (k*θ) := by
  let N (x : ℝ) := cos x*sin (k*x)-k*sin x*cos (k*x)
  have der (x : ℝ) : HasDerivAt N ((k^2-1)*sin x*sin (k*x)) x := by
    dsimp only [N]
    have derivation := ((Real.hasDerivAt_cos x).mul
      ((Real.hasDerivAt_sin (k*x)).comp x ((hasDerivAt_id x).const_mul k))).sub
      (((Real.hasDerivAt_sin x).const_mul k).mul
      ((Real.hasDerivAt_cos (k*x)).comp x ((hasDerivAt_id x).const_mul k)))
    exact derivation.congr_deriv (by dsimp; ring)
  have mono : MonotoneOn N (Icc 0 θ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
    · exact continuous_iff_continuousAt.mpr (fun x => (der x).continuousAt) |>.continuousOn
    · exact fun x _ => (der x).differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨hx0,hxθ⟩ := interior_subset hx
      rw [(der x).deriv]
      have k0 : 0 ≤ k := by linarith
      have xk : k*x ≤ π := (mul_le_mul_of_nonneg_left hxθ k0).trans bound
      have xp : x ≤ π := by nlinarith [mul_nonneg (show 0 ≤ k-1 by linarith) hx0]
      exact mul_nonneg (mul_nonneg (by nlinarith [sq_nonneg (k-1)]) (sin_nonneg_of_nonneg_of_le_pi hx0 xp))
        (sin_nonneg_of_nonneg_of_le_pi (mul_nonneg k0 hx0) xk)
  simpa [N] using mono (left_mem_Icc.mpr hθ.le) (right_mem_Icc.mpr hθ.le) hθ.le

/-- As a point moves farther from the pole at fixed height, the transverse
polar stretch cannot decrease before the first zero of the enlarged sine. -/
theorem sine_ratio {k α θ : ℝ} (hk : 1 ≤ k) (ha : 0 < α)
    (h : α ≤ θ) (ht : θ < π) (hb : k*θ ≤ π) :
    sin (k*θ)/sin θ ≤ sin (k*α)/sin α := by
  let F (x : ℝ) := sin (k*x)/sin x
  have der (x : ℝ) (hx : x ∈ Icc α θ) :
      HasDerivAt F ((k*cos (k*x)*sin x-cos x*sin (k*x))/(sin x)^2) x := by
    have nz := (sin_pos_of_pos_of_lt_pi (ha.trans_le hx.1) (hx.2.trans_lt ht)).ne'
    dsimp only [F]
    have derivation := (((Real.hasDerivAt_sin (k*x)).comp x ((hasDerivAt_id x).const_mul k)).div
      (Real.hasDerivAt_sin x) nz)
    exact derivation.congr_deriv (by dsimp; ring)
  apply antitoneOn_of_deriv_nonpos (convex_Icc α θ) (f := F) _ _ _
    (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  · exact fun x hx => (der x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (der x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have mem : x ∈ Icc α θ := interior_subset hx
    rw [(der x mem).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have k0 : 0 ≤ k := by linarith
    have hn := numerator_nonneg hk (ha.trans_le mem.1) ((mul_le_mul_of_nonneg_left mem.2 k0).trans hb)
    linarith

private noncomputable def spread (k x : ℝ) :=
  (k+1)*(sin ((k+1)*x)/sin (2*x)) + (k-1)*(sin ((k-1)*x)/sin (2*x))

private theorem spread_antitone {k u v : ℝ} (hk : 3 ≤ k) (hu : 0 < u) (huv : u ≤ v)
    (hv : 2*v < π) (hkv : (k+1)*v ≤ π) : spread k v ≤ spread k u := by
  have h (w : ℝ) (hw : 2 ≤ w) (hwb : w*v ≤ π) :
      sin (w*v)/sin (2*v) ≤ sin (w*u)/sin (2*u) := by
    have r := sine_ratio (k := w/2) (α := 2*u) (θ := 2*v) (by linarith) (by linarith)
      (by linarith) hv (by linarith only [hwb])
    convert r using 2 <;> ring_nf
  have a := h (k+1) (by linarith) hkv
  have b := h (k-1) (by linarith) (by nlinarith)
  exact add_le_add (mul_le_mul_of_nonneg_left a (by linarith)) (mul_le_mul_of_nonneg_left b (by linarith))

noncomputable def radiusSq (A k d x : ℝ) :=
  (A*cos x)^2-2*d*A*cos x*cos (k*x)+d^2

private theorem radius_deriv (A k d x : ℝ) :
    HasDerivAt (radiusSq A k d)
      (A*(-A*sin (2*x)+d*((k+1)*sin ((k+1)*x)+(k-1)*sin ((k-1)*x)))) x := by
  have h := ((((Real.hasDerivAt_cos x).const_mul A).pow 2).sub
    (((Real.hasDerivAt_cos x).const_mul (2*d*A)).mul
    ((Real.hasDerivAt_cos (k*x)).comp x ((hasDerivAt_id x).const_mul k)))).add_const (d^2)
  apply h.congr_deriv
  rw [show (k+1)*x=k*x+x by ring,show (k-1)*x=k*x-x by ring,sin_add,sin_sub,sin_two_mul]
  dsimp
  ring

private theorem radius_factored (A k d x : ℝ) (hx : 0 < x) (hx' : 2*x < π) :
    deriv (radiusSq A k d) x = A*sin (2*x)*(d*spread k x-A) := by
  rw [(radius_deriv A k d x).deriv]
  unfold spread
  have h := (sin_pos_of_pos_of_lt_pi (by linarith : 0 < 2*x) hx').ne'
  field_simp
  <;> ring

/-- Up to the first zero of the higher-frequency sine, the disk centered
under a stationary point of the upper arc is largest there. -/
theorem radius_at_crest {A k θ b : ℝ} (hA : 0<A) (hk : 3 ≤ k) (ht : 0<θ)
    (htb : θ ≤ b) (hb : 2*b < π) (hkb : (k+1)*b ≤ π)
    (hd : 0 ≤ A*cos θ*cos (k*θ))
    (station : k*cos θ*cos (k*θ) = sin θ*sin (k*θ)) :
    ∀ x ∈ Icc 0 b, radiusSq A k (A*cos θ*cos (k*θ)) x ≤ (A*cos θ*sin (k*θ))^2 := by
  let d := A*cos θ*cos (k*θ)
  let F := radiusSq A k d
  have bound : ∀ x ≤ b, (k+1)*x ≤ π := fun x h =>
    (mul_le_mul_of_nonneg_left h (by linarith)).trans hkb
  have zero : deriv F θ=0 := by
    rw [(radius_deriv A k d θ).deriv]
    dsimp [d]
    rw [show (k+1)*θ=k*θ+θ by ring,show (k-1)*θ=k*θ-θ by ring,sin_add,sin_sub,sin_two_mul]
    have hh := sin_sq_add_cos_sq (k*θ)
    linear_combination 2*A^2*cos θ*sin (k*θ)*station + 2*A^2*cos θ*sin θ*hh
  have sign0 : d*spread k θ=A := by
    change deriv (radiusSq A k d) θ=0 at zero
    rw [radius_factored A k d θ ht (by linarith)] at zero
    have pos := sin_pos_of_pos_of_lt_pi (by linarith : 0<2*θ) (by linarith)
    rcases mul_eq_zero.mp zero with a|a
    · exact False.elim ((mul_pos hA pos).ne' a)
    · linarith
  have diff (x : ℝ) := (radius_deriv A k d x).differentiableAt
  have cont : Continuous F := continuous_iff_continuousAt.mpr (fun x => (diff x).continuousAt)
  have up : MonotoneOn F (Icc 0 θ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..) cont.continuousOn (fun x _ => (diff x).differentiableWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    rw [show deriv F x = _ from radius_factored A k d x hx.1 (by linarith [hx.2])]
    have H := mul_le_mul_of_nonneg_left (spread_antitone hk hx.1 hx.2.le (by linarith) (bound θ htb)) hd
    exact mul_nonneg (mul_nonneg hA.le (sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2]))) (by linarith)
  have down : AntitoneOn F (Icc θ b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..) cont.continuousOn (fun x _ => (diff x).differentiableWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    have xp : 0<x := ht.trans hx.1
    rw [show deriv F x = _ from radius_factored A k d x xp (by linarith [hx.2])]
    have H := mul_le_mul_of_nonneg_left (spread_antitone hk ht hx.1.le (by linarith [hx.2]) (bound x hx.2.le)) hd
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hA.le (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hx.2]))) (by linarith)
  have val : F θ=(A*cos θ*sin (k*θ))^2 := by
    dsimp [F,radiusSq,d]
    linear_combination -(A*cos θ)^2*(sin_sq_add_cos_sq (k*θ))
  intro x hx
  rw [← val]
  rcases le_total x θ with hl|hr
  · exact up ⟨hx.1,hl⟩ ⟨ht.le,le_rfl⟩ hl
  · exact down ⟨le_rfl,htb⟩ ⟨hr,hx.2⟩ hr

private theorem crest_exists {k : ℝ} (hk : 3 ≤ k) :
    ∃ θ : ℝ, 0<θ ∧ θ ≤ π/(2*k) ∧
      k*cos θ*cos (k*θ)=sin θ*sin (k*θ) := by
  let B := π/(2*k)
  let G (x : ℝ) := sin x*sin (k*x)-k*cos x*cos (k*x)
  have kp : 0<k := by linarith
  have bp : 0<B := by dsimp [B]; positivity
  have kB : k*B=π/2 := by dsimp [B]; field_simp
  have bl : B<π := by dsimp [B]; apply (div_lt_iff₀ (by positivity)).2; nlinarith [mul_pos (show 0<2*k-1 by linarith) pi_pos]
  have sB := sin_pos_of_pos_of_lt_pi bp bl
  have z0 : G 0<0 := by simpa [G] using kp
  have zB : 0 ≤ G B := by simp [G,kB,sB.le]
  obtain ⟨θ,mem,h⟩ := intermediate_value_Icc bp.le (f := G) (by dsimp [G]; fun_prop)
    (show (0:ℝ) ∈ Icc (G 0) (G B) from ⟨z0.le,zB⟩)
  have nz : θ ≠ 0 := by intro e; subst θ; linarith
  exact ⟨θ,lt_of_le_of_ne mem.1 (Ne.symm nz),mem.2,by dsimp [G] at h; linarith⟩

/-- In a neighborhood of the changeover, a vertically fitting arc admits
a real center under which the whole limiting polar image lies strictly inside
the unit disk. -/
theorem centered_fit {s : ℝ} (lo : 14/25 ≤ s) (hi : s ≤ 561/1000)
    (vertical : ∀ x ∈ Icc 0 (π/(2*(1/s^2))), 2*s*cos x*sin ((1/s^2)*x)<1) :
    ∃ d : ℝ, 0 ≤ d ∧ d<1 ∧ ∀ x ∈ Icc 0 (π/2), radiusSq (2*s) (1/s^2) d x < 1 := by
  let k := 1/s^2
  let b : ℝ := 747/1000
  have hs : 0<s := by linarith
  have hk : 317/100 ≤ k := by
    dsimp [k]; apply (le_div_iff₀ (sq_pos_of_pos hs)).2
    nlinarith [mul_self_le_mul_self hs.le hi]
  have hk' : k ≤ 319/100 := by
    dsimp [k]; apply (div_le_iff₀ (sq_pos_of_pos hs)).2
    nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 14/25) lo]
  have three : 3 ≤ k := by linarith
  have kpos : 0<k := by linarith
  obtain ⟨θ,tp,tB,station⟩ := crest_exists three
  have kt : k*θ ≤ π/2 := by
    have := (le_div_iff₀ (by positivity : 0<2*k)).mp tB
    linarith
  have th : θ ≤ 496/1000 := by
    nlinarith [mul_nonneg (show 0 ≤ k-317/100 by linarith) tp.le,pi_lt_d4]
  have cθ := cos_nonneg_of_mem_Icc (show θ ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [pi_pos],by linarith [pi_gt_three]⟩)
  have ck := cos_nonneg_of_mem_Icc (show k*θ ∈ Icc (-(π/2)) (π/2) from ⟨by nlinarith [mul_pos kpos tp,pi_pos],kt⟩)
  let d := 2*s*cos θ*cos (k*θ)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have kd : k*d = 2*s*(sin θ*sin (k*θ)) := by dsimp [d]; linear_combination 2*s*station
  have db : d ≤ 176/1000 := by
    have st := sin_nonneg_of_nonneg_of_le_pi tp.le (by linarith [pi_gt_three])
    have hsin := mul_le_mul_of_nonneg_left (sin_le_one (k*θ)) st
    have upper : sin θ*sin (k*θ) ≤ 496/1000 := by linarith [sin_le tp.le]
    have prod := mul_le_mul_of_nonneg_left upper (by positivity : 0 ≤ 2*s)
    nlinarith only [prod,kd,hi,mul_nonneg (show 0 ≤ k-317/100 by linarith) hd]
  refine ⟨d,hd,by linarith,?_⟩
  intro x hx
  by_cases small : x ≤ b
  · have top := radius_at_crest (A := 2*s) (by positivity) three tp (show θ ≤ b by dsimp [b]; linarith)
      (by dsimp [b]; linarith [pi_gt_three]) (by dsimp [b]; linarith [pi_gt_d2]) hd station x ⟨hx.1,small⟩
    have narrow := vertical θ ⟨tp.le,tB⟩
    have sy : 0 ≤ sin (k*θ) := sin_nonneg_of_nonneg_of_le_pi (mul_pos kpos tp).le (by linarith [pi_pos])
    have pos : 0 ≤ 2*s*cos θ*sin (k*θ) := by positivity
    change 2*s*cos θ*sin (k*θ)<1 at narrow
    exact top.trans_lt (by nlinarith [mul_pos (sub_pos.mpr narrow) (show 0<1+2*s*cos θ*sin (k*θ) by linarith)])
  · have xb : b ≤ x := le_of_not_ge small
    have cxb := cos_le_cos_of_nonneg_of_le_pi (by norm_num [b]) (by linarith [hx.2,pi_pos] : x ≤ π) xb
    have cb : cos b ≤ 734/1000 := by
      have h := t4 b (by norm_num [b])
      norm_num [b] at h
      dsimp [b]; linarith
    have cx := cos_nonneg_of_mem_Icc (show x ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [hx.1,pi_pos],hx.2⟩)
    let q := 2*s*cos x
    have qp : 0 ≤ q := by dsimp [q]; positivity
    have qb : q ≤ 2*(561/1000)*(734/1000) := by
      have H := mul_le_mul hi (cxb.trans cb) cx (by norm_num : (0:ℝ) ≤ 561/1000)
      dsimp [q]; linarith
    have e : q+d<1 := by linarith
    have hneg := mul_nonneg (mul_nonneg hd qp) (show 0 ≤ 1+cos (k*x) by linarith [neg_one_le_cos (k*x)])
    change (2*s*cos x)^2-2*d*(2*s)*cos x*cos (k*x)+d^2<1
    have eq : 2*d*(2*s)*cos x*cos (k*x)=2*d*q*cos (k*x) := by dsimp [q]; ring
    rw [eq]
    change q^2-2*d*q*cos (k*x)+d^2<1
    nlinarith only [hneg,mul_pos (sub_pos.mpr e) (show 0 < 1+(q+d) by linarith)]

/-- The full scalar containment certificate used to construct smooth disk
maps with a pole strictly outside the disk. -/
def HasPolarCertificate (s : ℝ) : Prop :=
  ∃ c d : ℝ, 1<c ∧ d^2≤1 ∧ ∀ x ∈ Icc (-(π/2)) (π/2), radiusSq (c*(2*s)) (1/s^2) d x ≤ 1

/-- Exactly one scalar obstruction governs the translated polar construction
throughout the transition range. A strict inequality is needed because the
pole is required to lie outside the closed disk. -/
theorem certificate_iff {s : ℝ} (lo : 14/25 ≤ s) (hi : s ≤ 561/1000) :
    HasPolarCertificate s ↔ ∀ x ∈ Icc 0 (π/(2*(1/s^2))), 2*s*cos x*sin ((1/s^2)*x)<1 := by
  have hs : 0<s := by linarith
  constructor
  · rintro ⟨c,d,hc,_,h⟩ x hx
    have hk : 1 ≤ 1/s^2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hs)).2
      nlinarith [mul_self_le_mul_self hs.le hi]
    have kp : 0 < 1/s^2 := by positivity
    have hb : π/(2*(1/s^2)) ≤ π/2 := by
      apply (div_le_iff₀ (by positivity)).2
      nlinarith [mul_nonneg (show 0 ≤ 1/s^2-1 by linarith) Real.pi_pos.le]
    have H := h x ⟨by linarith [hx.1,pi_pos],hx.2.trans hb⟩
    let y := 2*s*cos x*sin ((1/s^2)*x)
    have circ : (c*y)^2+(c*(2*s)*cos x*cos ((1/s^2)*x)-d)^2 = radiusSq (c*(2*s)) (1/s^2) d x := by
      dsimp [y,radiusSq]
      linear_combination (c*2*s*cos x)^2*(sin_sq_add_cos_sq ((1/s^2)*x))
    have bound : c*y ≤ 1 := by
      nlinarith [sq_nonneg (c*y-1),sq_nonneg (c*(2*s)*cos x*cos ((1/s^2)*x)-d)]
    change y<1
    by_contra! contrary
    nlinarith [mul_nonneg (sub_nonneg.mpr contrary) (show 0 ≤ c by linarith)]
  · intro vertical
    obtain ⟨d,dp,du,fit⟩ := centered_fit lo hi vertical
    let F := radiusSq (2*s) (1/s^2) d
    have cont : Continuous F := continuous_iff_continuousAt.mpr (fun x => (radius_deriv (2*s) (1/s^2) d x).continuousAt)
    obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMaxOn
      (show (Icc 0 (π/2)).Nonempty from ⟨0,le_rfl,by positivity⟩) cont.continuousOn
    let M := max (d^2) (F z)
    have ml : 0 ≤ M := (sq_nonneg d).trans (le_max_left ..)
    have mu : M<1 := max_lt (by nlinarith [mul_pos (sub_pos.mpr du) (show 0<1+d by linarith)]) (fit z hz)
    let ε := (1-M)/4
    let c := 1+ε
    have ep : 0<ε := by dsimp [ε]; linarith
    have eu : ε≤1 := by dsimp [ε]; linarith
    have cp : 1<c := by dsimp [c]; linarith
    have bound : c^2*M ≤ 1 := by
      have v : 0≤2*ε+ε^2 := by positivity
      have a := mul_le_mul_of_nonneg_right mu.le v
      have b := mul_self_le_mul_self ep.le eu
      have b' := mul_nonneg ep.le (show 0 ≤ 1-ε by linarith)
      dsimp only [c]
      nlinarith only [a,b',show 4*ε=1-M by dsimp [ε];ring,ep.le]
    refine ⟨c,c*d,cp,?_,?_⟩
    · rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left (le_max_left ..) (sq_nonneg c)).trans bound
    · intro x hx
      have ax : |x| ∈ Icc 0 (π/2) := ⟨abs_nonneg _,abs_le.mpr hx⟩
      have ev : F |x|=F x := by
        dsimp [F,radiusSq]
        rw [Real.cos_abs,show 1/s^2*|x| = |1/s^2*x| by rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/s^2)],Real.cos_abs]
      have cmp : F x ≤ M := ev ▸ ((show F |x| ≤ F z from hm ax).trans (le_max_right ..))
      have eq : radiusSq (c*(2*s)) (1/s^2) (c*d) x = c^2*F x := by dsimp [F,radiusSq];ring
      rw [eq]
      exact (mul_le_mul_of_nonneg_left cmp (sq_nonneg c)).trans bound

noncomputable def widthAt (s y : ℝ) := 2*s*cos (s^2*y)*sin y
noncomputable def peak (s : ℝ) := sSup (widthAt s '' Icc 0 (π/2))

theorem peak_continuous : Continuous peak := by
  apply isCompact_Icc.continuous_sSup (f := widthAt)
  change Continuous (fun p : ℝ × ℝ => 2*p.1*cos (p.1^2*p.2)*sin p.2)
  fun_prop

private theorem peak_attained (s : ℝ) :
    ∃ y ∈ Icc 0 (π/2), widthAt s y=peak s ∧ ∀ z ∈ Icc 0 (π/2), widthAt s z ≤ peak s := by
  have ne : (Icc 0 (π/2)).Nonempty := ⟨0,le_rfl,by positivity⟩
  have cont : Continuous (widthAt s) := by
    change Continuous (fun y : ℝ => 2*s*cos (s^2*y)*sin y)
    fun_prop
  obtain ⟨y,hy,h⟩ := isCompact_Icc.exists_isMaxOn ne cont.continuousOn
  have top : IsGreatest (widthAt s '' Icc 0 (π/2)) (widthAt s y) := by
    refine ⟨⟨y,hy,rfl⟩,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact h hz
  have eq : peak s=widthAt s y := top.csSup_eq
  exact ⟨y,hy,eq.symm,fun z hz => eq ▸ h hz⟩

theorem certificate_iff_peak {s : ℝ} (lo : 14/25 ≤ s) (hi : s ≤ 561/1000) :
    HasPolarCertificate s ↔ peak s < 1 := by
  rw [certificate_iff lo hi]
  have hs : 0<s := by linarith
  have kp : 0<1/s^2 := by positivity
  obtain ⟨y,hy,ey,all⟩ := peak_attained s
  constructor
  · intro h
    have member : s^2*y ∈ Icc 0 (π/(2*(1/s^2))) := by
      constructor
      · exact mul_nonneg (sq_nonneg s) hy.1
      · apply (le_div_iff₀ (by positivity)).2
        have eq : (s^2*y)*(2*(1/s^2))=2*y := by field_simp
        rw [eq]; linarith [hy.2]
    have H := h (s^2*y) member
    rw [show 1/s^2*(s^2*y)=y by field_simp] at H
    rwa [← ey]
  · intro hp x hx
    let y := 1/s^2*x
    have mem : y ∈ Icc 0 (π/2) := by
      constructor
      · exact mul_nonneg kp.le hx.1
      · dsimp [y]; linarith only [(le_div_iff₀ (by positivity : 0<2*(1/s^2))).mp hx.2]
    have H := (all y mem).trans_lt hp
    dsimp [widthAt,y] at H
    rwa [show s^2*(1/s^2*x)=x by field_simp] at H

private theorem width_increasing {y : ℝ} (yp : 0<y) (yu : y ≤ π/2) :
    StrictMonoOn (fun s => widthAt s y) (Icc (14/25) (561/1000)) := by
  have der (s : ℝ) : HasDerivAt (fun v => widthAt v y)
      (2*sin y*(cos (s^2*y)-2*(s^2*y)*sin (s^2*y))) s := by
    have h := ((((hasDerivAt_id s).const_mul 2).mul
      ((Real.hasDerivAt_cos (s^2*y)).comp s (((hasDerivAt_id s).pow 2).mul_const y)))).mul_const (sin y)
    exact h.congr_deriv (by dsimp;ring)
  apply strictMonoOn_of_deriv_pos (convex_Icc ..)
    (continuous_iff_continuousAt.mpr (fun x => (der x).continuousAt)).continuousOn
  intro s hx
  have mem : s ∈ Icc (14/25) (561/1000) := interior_subset hx
  have sp : 0<s := by linarith [mem.1]
  let a := s^2*y
  have ap : 0 ≤ a := mul_nonneg (sq_nonneg _) yp.le
  have au : a ≤ 1/2 := by
    dsimp [a]
    have ss : s^2 ≤ (561/1000)^2 := by nlinarith [mul_self_le_mul_self sp.le mem.2]
    have m := mul_le_mul ss (show y ≤ 1571/1000 by linarith [pi_lt_d4]) yp.le (sq_nonneg _)
    linarith
  have sa := mul_le_mul_of_nonneg_left (sin_le ap) ap
  have ca := t2 a ap
  have diff : 0 < cos a-2*a*sin a := by nlinarith [mul_self_le_mul_self ap au]
  rw [(der s).deriv]
  exact mul_pos (mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi yp (by linarith [pi_pos]))) diff

theorem peak_increasing : StrictMonoOn peak (Icc (14/25) (561/1000)) := by
  intro s hs t ht st
  obtain ⟨y,hy,ey,bound⟩ := peak_attained s
  have sp : 0<s := by linarith [hs.1]
  have sy : 0 < widthAt s 1 := by
    have sq : s^2 ≤ 1 := by nlinarith [mul_self_le_mul_self sp.le hs.2]
    have cs : 0 < cos (s^2*1) := cos_pos_of_mem_Ioo ⟨by nlinarith [sq_nonneg s,pi_pos],by linarith [pi_gt_three]⟩
    exact mul_pos (mul_pos (by positivity) cs) (sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [pi_gt_three]))
  have pk := sy.trans_le (bound 1 ⟨by norm_num,by linarith [pi_gt_three]⟩)
  have yp : 0<y := by
    by_contra! nonpos
    have eq := le_antisymm nonpos hy.1
    simp [eq,widthAt] at ey
    linarith
  have incr := width_increasing yp hy.2 hs ht st
  obtain ⟨_,_,_,upper⟩ := peak_attained t
  rw [← ey]
  exact incr.trans_le (upper y hy)



private noncomputable def slope (s y : ℝ) :=
  2*s*(cos (s^2*y)*cos y - s^2*(sin (s^2*y)*sin y))

private theorem slope_deriv (s y : ℝ) : HasDerivAt (widthAt s) (slope s y) y := by
  have h := ((((Real.hasDerivAt_cos (s^2*y)).comp y ((hasDerivAt_id y).const_mul (s^2))).const_mul (2*s)).mul
    (Real.hasDerivAt_sin y))
  exact h.congr_deriv (by dsimp [slope];ring)

private theorem slope_antitone {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) :
    AntitoneOn (slope s) (Icc 0 (π/2)) := by
  intro x hx y hy hxy
  have ss : s^2 ≤ 1 := by nlinarith [mul_self_le_mul_self hs hu]
  have ss0 := sq_nonneg s
  have ax := mul_nonneg ss0 hx.1
  have ay := mul_nonneg ss0 hy.1
  have xy := mul_le_mul_of_nonneg_left hxy ss0
  have yy : s^2*y ≤ π/2 := (show s^2*y ≤ y by nlinarith [mul_nonneg (sub_nonneg.mpr ss) hy.1]).trans hy.2
  have xx := xy.trans yy
  have cxy := cos_le_cos_of_nonneg_of_le_pi hx.1 (by linarith [hy.2,pi_pos]) hxy
  have caxy := cos_le_cos_of_nonneg_of_le_pi ax (by linarith [pi_pos]) xy
  have sxy := sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1,pi_pos]) hy.2 hxy
  have saxy := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) yy xy
  have C := mul_le_mul caxy cxy (cos_nonneg_of_mem_Icc ⟨by linarith [hy.1,pi_pos],hy.2⟩)
    (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],xx⟩)
  have S := mul_le_mul saxy sxy (sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2,pi_pos]))
    (sin_nonneg_of_nonneg_of_le_pi ay (by linarith [pi_pos]))
  exact mul_le_mul_of_nonneg_left (sub_le_sub C (mul_le_mul_of_nonneg_left S ss0)) (by linarith)

private theorem below_tangent {s y z : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1)
    (hy : y ∈ Icc 0 (π/2)) (hz : z ∈ Icc 0 (π/2)) :
    widthAt s y ≤ widthAt s z + slope s z*(y-z) := by
  let F (x : ℝ) := widthAt s x-slope s z*x
  have der (x : ℝ) : HasDerivAt F (slope s x-slope s z) x := by
    have L : HasDerivAt (fun y : ℝ => slope s z*y) (slope s z) x := by
      simpa only [id_eq,mul_one] using ((hasDerivAt_id x).const_mul (slope s z))
    exact (slope_deriv s x).sub L
  have con : Continuous F := continuous_iff_continuousAt.mpr (fun x => (der x).continuousAt)
  have anti := slope_antitone hs hu
  rcases le_total y z with h|h
  · have rise : MonotoneOn F (Icc y z) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc ..) con.continuousOn (fun x _ => (der x).differentiableAt.differentiableWithinAt)
      intro x hx
      have m := interior_subset hx
      rw [(der x).deriv]
      exact sub_nonneg.mpr (anti ⟨hy.1.trans m.1,m.2.trans hz.2⟩ hz m.2)
    have H := rise (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
    dsimp [F] at H
    linarith
  · have fall : AntitoneOn F (Icc z y) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc ..) con.continuousOn (fun x _ => (der x).differentiableAt.differentiableWithinAt)
      intro x hx
      have m := interior_subset hx
      rw [(der x).deriv]
      exact sub_nonpos.mpr (anti hz ⟨hz.1.trans m.1,m.2.trans hy.2⟩ m.1)
    have H := fall (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
    dsimp [F] at H
    linarith

private theorem product_bounds {x y a b c d : ℝ} (h : a≤x ∧ x≤b) (g : c≤y ∧ y≤d)
    (p : 0≤a) (q : 0≤c) : a*c ≤ x*y ∧ x*y ≤ b*d :=
  ⟨mul_le_mul h.1 g.1 q (p.trans h.1),mul_le_mul h.2 g.2 (q.trans g.1) (p.trans (h.1.trans h.2))⟩

private theorem t12 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600) - cos x := by
  apply integrate_nonneg (f := fun x : ℝ => (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600) - cos x) (g := fun x : ℝ => sin x - (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800))
  · norm_num
  · fun_prop
  · intro x
    simp (disch := fun_prop) [deriv_fun_sub, deriv_fun_add, deriv_fun_pow, div_eq_mul_inv]
    all_goals ring
  · exact t11
private theorem t13 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 + x^13/6227020800) - sin x := by
  apply integrate_nonneg (f := fun x : ℝ => (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 + x^13/6227020800) - sin x) (g := fun x : ℝ => (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600) - cos x)
  · norm_num
  · fun_prop
  · intro x
    simp (disch := fun_prop) [deriv_fun_sub, deriv_fun_add, deriv_fun_pow, div_eq_mul_inv]
    all_goals ring
  · exact t12
private theorem t14 : ∀ x : ℝ, 0 ≤ x → 0 ≤ cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600 - x^14/87178291200) := by
  apply integrate_nonneg (f := fun x : ℝ => cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600 - x^14/87178291200)) (g := fun x : ℝ => (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 + x^13/6227020800) - sin x)
  · norm_num
  · fun_prop
  · intro x
    simp (disch := fun_prop) [deriv_fun_sub, deriv_fun_add, deriv_fun_pow, div_eq_mul_inv]
    all_goals ring
  · exact t13
private theorem t15 : ∀ x : ℝ, 0 ≤ x → 0 ≤ sin x - (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 + x^13/6227020800 - x^15/1307674368000) := by
  apply integrate_nonneg (f := fun x : ℝ => sin x - (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 + x^13/6227020800 - x^15/1307674368000)) (g := fun x : ℝ => cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600 - x^14/87178291200))
  · norm_num
  · fun_prop
  · intro x
    simp (disch := fun_prop) [deriv_fun_sub, deriv_fun_add, deriv_fun_pow, div_eq_mul_inv]
    all_goals ring
  · exact t14
private theorem t16 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600 - x^14/87178291200 + x^16/20922789888000) - cos x := by
  apply integrate_nonneg (f := fun x : ℝ => (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600 - x^14/87178291200 + x^16/20922789888000) - cos x) (g := fun x : ℝ => sin x - (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 + x^13/6227020800 - x^15/1307674368000))
  · norm_num
  · fun_prop
  · intro x
    simp (disch := fun_prop) [deriv_fun_sub, deriv_fun_add, deriv_fun_pow, div_eq_mul_inv]
    all_goals ring
  · exact t15
private theorem t17 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 + x^13/6227020800 - x^15/1307674368000 + x^17/355687428096000) - sin x := by
  apply integrate_nonneg (f := fun x : ℝ => (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 + x^13/6227020800 - x^15/1307674368000 + x^17/355687428096000) - sin x) (g := fun x : ℝ => (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600 - x^14/87178291200 + x^16/20922789888000) - cos x)
  · norm_num
  · fun_prop
  · intro x
    simp (disch := fun_prop) [deriv_fun_sub, deriv_fun_add, deriv_fun_pow, div_eq_mul_inv]
    all_goals ring
  · exact t16
private theorem t18 : ∀ x : ℝ, 0 ≤ x → 0 ≤ cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600 - x^14/87178291200 + x^16/20922789888000 - x^18/6402373705728000) := by
  apply integrate_nonneg (f := fun x : ℝ => cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600 - x^14/87178291200 + x^16/20922789888000 - x^18/6402373705728000)) (g := fun x : ℝ => (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 + x^13/6227020800 - x^15/1307674368000 + x^17/355687428096000) - sin x)
  · norm_num
  · fun_prop
  · intro x
    simp (disch := fun_prop) [deriv_fun_sub, deriv_fun_add, deriv_fun_pow, div_eq_mul_inv]
    all_goals ring
  · exact t17
private theorem t19 : ∀ x : ℝ, 0 ≤ x → 0 ≤ sin x - (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 + x^13/6227020800 - x^15/1307674368000 + x^17/355687428096000 - x^19/121645100408832000) := by
  apply integrate_nonneg (f := fun x : ℝ => sin x - (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 + x^13/6227020800 - x^15/1307674368000 + x^17/355687428096000 - x^19/121645100408832000)) (g := fun x : ℝ => cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600 - x^14/87178291200 + x^16/20922789888000 - x^18/6402373705728000))
  · norm_num
  · fun_prop
  · intro x
    simp (disch := fun_prop) [deriv_fun_sub, deriv_fun_add, deriv_fun_pow, div_eq_mul_inv]
    all_goals ring
  · exact t18
private noncomputable abbrev z0 : ℝ := (284260638219761/200000000000000)
noncomputable abbrev lower : ℝ := (28033997391/50000000000)
private theorem z_sin : ((9888466957745031/10000000000000000) : ℝ) ≤ sin (z0) ∧ sin (z0) ≤ (4944233478872549/5000000000000000) := by
  have l := t19 (z0) (by norm_num [z0,lower])
  have u := t17 (z0) (by norm_num [z0,lower])
  norm_num [z0,lower] at l u ⊢
  exact ⟨by linarith only [l],by linarith only [u]⟩
private theorem z_cos : ((744684702673671/5000000000000000) : ℝ) ≤ cos (z0) ∧ cos (z0) ≤ (744684702674109/5000000000000000) := by
  have l := t18 (z0) (by norm_num [z0,lower])
  have u := t16 (z0) (by norm_num [z0,lower])
  norm_num [z0,lower] at l u ⊢
  exact ⟨by linarith only [l],by linarith only [u]⟩
private theorem a_sin : ((4320852354561861/10000000000000000) : ℝ) ≤ sin (lower^2*z0) ∧ sin (lower^2*z0) ≤ (2160426177280931/5000000000000000) := by
  have l := t19 (lower^2*z0) (by norm_num [z0,lower])
  have u := t17 (lower^2*z0) (by norm_num [z0,lower])
  norm_num [z0,lower] at l u ⊢
  exact ⟨by linarith only [l],by linarith only [u]⟩
private theorem a_cos : ((9018327723590289/10000000000000000) : ℝ) ≤ cos (lower^2*z0) ∧ cos (lower^2*z0) ≤ (901832772359029/1000000000000000) := by
  have l := t18 (lower^2*z0) (by norm_num [z0,lower])
  have u := t16 (lower^2*z0) (by norm_num [z0,lower])
  norm_num [z0,lower] at l u ⊢
  exact ⟨by linarith only [l],by linarith only [u]⟩
private theorem lower_peak : peak lower < 1 := by
  have cc := product_bounds a_cos z_cos (by norm_num) (by norm_num)
  have ss := product_bounds a_sin z_sin (by norm_num) (by norm_num)
  have cs := product_bounds a_cos z_sin (by norm_num) (by norm_num)
  have small : |slope lower z0| ≤ 2/10000000000000 := by
    apply abs_le.mpr
    dsimp [slope,lower] at *
    constructor <;> linarith only [cc.1,cc.2,ss.1,ss.2]
  have near : widthAt lower z0 ≤ 1-8/10000000000000 := by
    dsimp [widthAt,lower] at *
    linarith only [cs.2]
  obtain ⟨y,hy,ey,_⟩ := peak_attained lower
  have zm : z0 ∈ Icc 0 (π/2) := ⟨by norm_num [z0],by dsimp [z0]; linarith [pi_gt_three]⟩
  have tan := below_tangent (s := lower) (by norm_num [lower]) (by norm_num [lower]) hy zm
  have dist : |y-z0| ≤ 2 := by
    apply abs_le.mpr
    dsimp [z0]
    constructor <;> linarith only [hy.1,hy.2,pi_lt_d2]
  have bound := mul_le_mul small dist (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2/10000000000000)
  rw [← abs_mul] at bound
  rw [← ey]
  exact (tan.trans (add_le_add near ((le_abs_self _).trans bound))).trans_lt (by norm_num)

theorem transition_fit {s t : ℝ} (lo : 14/25 ≤ s) (bound : 2*s^2 ≤ 1) (prod : s*t=1)
    (condition : s ≤ lower ∨ ∀ y ∈ Icc 0 (π/2), 2*s*cos (s^2*y)*sin y < 1) :
    ∃ c d : ℝ, 1 < c ∧ d^2 ≤ 1 ∧ ∀ θ ∈ Icc (-(π/2)) (π/2),
      let R := 2*s*c*cos θ
      R^2 - 2*d*R*cos ((t/s)*θ) + d^2 ≤ 1 := by
  have hs : 0<s := by linarith
  have hi : s ≤ 561/1000 := by
    by_contra! high
    rcases condition with h|h
    · norm_num [lower] at h
      linarith
    · have w := h (7107/5000) ⟨by norm_num,by linarith [pi_gt_three]⟩
      have h71 : s ≤ 71/100 := by
        by_contra! large
        nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 71/100) large.le]
      have e := chord_exceeds_one (s:=s) (by linarith) h71
      rw [mul_comm (7107/5000) (s^2)] at e
      linarith
  have pk : peak s < 1 := by
    rcases condition with h|h
    · have sl : s ∈ Icc (14/25 : ℝ) (561/1000) := ⟨lo,hi⟩
      have ll : lower ∈ Icc (14/25 : ℝ) (561/1000) := by norm_num [lower]
      exact (peak_increasing.monotoneOn sl ll h).trans_lt lower_peak
    · obtain ⟨y,hy,eq,_⟩ := peak_attained s
      rw [←eq]
      exact h y hy
  obtain ⟨c,d,hc,hd,fit⟩ := (certificate_iff_peak lo hi).2 pk
  refine ⟨c,d,hc,hd,?_⟩
  intro θ hθ
  have k : t/s = 1/s^2 := by field_simp;linear_combination prod
  have h := fit θ hθ
  dsimp only
  rw [k]
  dsimp [radiusSq] at h
  linarith only [h]

end PolarBoundary

theorem OMA.solution : OMA.R_mse_3531282_R1_H2_R1.H1 := by
  intro s t lo bound prod condition
  by_cases h : s ≤ 14/25
  · exact polar_initial s t lo h prod
  · exact PolarBoundary.transition_fit (le_of_not_ge h) bound prod condition
