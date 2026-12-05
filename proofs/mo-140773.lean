import OMAStatements.S_mo_140773

open Polynomial

namespace OMA.Mo140773

noncomputable def P : Polynomial ℤ :=
  -(X^4) + C 5 * X^3 + C (-5) * X^2 + C (-3) * X^1 + C 2

noncomputable def Q : Polynomial ℤ := X^4 - C 2 * X^3 - C 2 * X + 1
noncomputable def T : Polynomial ℤ := X^4 + C 2 * X^3 - C 4 * X - C 2

theorem pd : P.natDegree = 4 := by unfold P; compute_degree!
theorem qd : Q.natDegree = 4 := by unfold Q; compute_degree!
theorem td : T.natDegree = 4 := by unfold T; compute_degree!

theorem tm : T.Monic := by
  change T.coeff T.natDegree = 1
  rw [td]; norm_num [T,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C,coeff_one]

theorem qm : Q.Monic := by
  change Q.coeff Q.natDegree = 1
  rw [qd]; norm_num [Q,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C,coeff_one]

theorem rel : (1-X)*Q = X^1*P - P.reverse := by
  rw [reverse,pd]
  unfold P Q
  simp only [reflect_add,reflect_neg,reflect_monomial,reflect_C_mul_X_pow,reflect_C]
  rw [show revAt 4 4 = 0 by rfl,show revAt 4 3 = 1 by rfl,show revAt 4 2 = 2 by rfl,show revAt 4 1 = 3 by rfl]
  norm_num
  ring

theorem irr : Irreducible Q := by
  let A : Ideal ℤ := Ideal.span {(2:ℤ)}
  have ha : A.IsPrime := (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two
  have degT : T.degree = 4 := by rw [degree_eq_natDegree tm.ne_zero,td]; rfl
  have ht : Irreducible T := by
    apply irreducible_of_eisenstein_criterion ha
    · rw [tm.leadingCoeff]; change (1:ℤ) ∉ Ideal.span {2}; rw [Ideal.mem_span_singleton]; norm_num
    · intro i hi
      rw [degT] at hi
      have hi' : i < 4 := by exact_mod_cast hi
      change T.coeff i ∈ Ideal.span {(2:ℤ)}
      rw [Ideal.mem_span_singleton]
      interval_cases i <;> norm_num [T,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C,coeff_one]
    · rw [degT]; decide
    · change T.coeff 0 ∉ Ideal.span {(2:ℤ)} ^ 2
      rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
      norm_num [T,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C,coeff_one]
    · exact tm.isPrimitive
  have htrans : taylorEquiv (1:ℤ) Q = T := by
    change Q.comp (X+C 1) = T
    simp [Q,T,sub_comp,add_comp,mul_comp,pow_comp]
    ring
  apply (MulEquiv.irreducible_iff (taylorEquiv (1:ℤ))).mp
  rwa [htrans]

theorem evalQ {K : Type*} [CommRing K] (z : K) :
    Q.eval₂ (Int.castRingHom K) z = z^4-2*z^3-2*z+1 := by simp [Q]

theorem factors {K : Type*} [CommRing K] (s t z : K) (hs : s+t=2) (ht : s*t= -2) :
    z^4-2*z^3-2*z+1 = (z^2-s*z+1)*(z^2-t*z+1) := by
  linear_combination (z^3+z)*(hs) - z^2*ht

set_option maxHeartbeats 1200000 in
theorem existsSalem : ∃ a : ℝ, 1 < a ∧ IsIntegral ℤ a ∧ Q = minpoly ℤ a ∧
    (∀ z : ℂ, Q.eval₂ (Int.castRingHom ℂ) z = 0 → z ≠ (a:ℂ) → ‖z‖ ≤ 1) ∧
    (∃ z : ℂ, Q.eval₂ (Int.castRingHom ℂ) z = 0 ∧ ‖z‖ = 1) := by
  let s : ℝ := 1 + Real.sqrt 3
  let t : ℝ := 1 - Real.sqrt 3
  have h3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have sum : s+t = 2 := by dsimp [s,t]; ring
  have prod : s*t = -2 := by dsimp [s,t]; nlinarith only [h3]
  have hs : 2 < s := by dsimp [s]; have h : (1:ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num); linarith
  have ht : t^2 < 4 := by dsimp [t]; nlinarith only [h3,Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3)]
  let u := Real.sqrt (s^2-4)
  let v := Real.sqrt (4-t^2)
  have hu : u^2 = s^2-4 := Real.sq_sqrt (by nlinarith only [hs,sq_nonneg (s-2)])
  have hv : v^2 = 4-t^2 := Real.sq_sqrt (by linarith)
  let a := (s+u)/2
  let b := (s-u)/2
  let w : ℂ := ⟨t/2,v/2⟩
  have ha : 1 < a := by dsimp [a]; linarith [Real.sqrt_nonneg (s^2-4)]
  have sab : a+b=s := by dsimp [a,b]; ring
  have pab : a*b=1 := by dsimp [a,b]; nlinarith only [hu]
  have hb : 0 < b := by by_contra! h; nlinarith only [pab,mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ a) h]
  have hb' : b ≤ 1 := by nlinarith only [pab,mul_pos (sub_pos.mpr ha) hb]
  have hw : ‖w‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
    rw [Complex.sq_norm]
    change t/2*(t/2)+v/2*(v/2) = 1^2
    nlinarith only [hv]
  have sw : w + (starRingEnd ℂ) w = (t:ℂ) := by
    apply Complex.ext <;> simp [w]
  have pw : w * (starRingEnd ℂ) w = 1 := by
    apply Complex.ext <;> simp [w,Complex.mul_re,Complex.mul_im] <;> nlinarith only [hv]
  have comp (z : ℂ) : Q.eval₂ (Int.castRingHom ℂ) z =
      ((z-(a:ℂ))*(z-(b:ℂ)))*((z-w)*(z-(starRingEnd ℂ) w)) := by
    rw [evalQ,factors (s:ℂ) (t:ℂ) z (by exact_mod_cast sum) (by exact_mod_cast prod)]
    congr 1
    · have sm : (a:ℂ)+b=s := by exact_mod_cast sab
      have pm : (a:ℂ)*b=1 := by exact_mod_cast pab
      linear_combination z*sm - pm
    · linear_combination z*sw - pw
  have evala : aeval a Q = 0 := by
    rw [aeval_def]
    change Q.eval₂ (Int.castRingHom ℝ) a = 0
    rw [evalQ,factors s t a sum prod]
    have h : a^2-s*a+1=0 := by rw [← sab]; nlinarith only [pab]
    rw [h,zero_mul]
  have ia : IsIntegral ℤ a := ⟨Q,qm,evala⟩
  have hmin : Q = minpoly ℤ a := by
    have hd := minpoly.isIntegrallyClosed_dvd ia evala
    exact eq_of_monic_of_associated qm (minpoly.monic ia)
      (((minpoly.irreducible ia).associated_of_dvd irr hd).symm)
  refine ⟨a,ha,ia,hmin,?_,w,?_,hw⟩
  · intro z hz ne
    rw [comp] at hz
    simp only [mul_eq_zero,sub_eq_zero] at hz
    rcases hz with (rfl|rfl)|(rfl|rfl)
    · exact (ne rfl).elim
    · simpa [Real.norm_eq_abs,abs_of_pos hb] using hb'
    · exact hw.le
    · simpa using hw.le
  · rw [comp]; ring

end OMA.Mo140773

open OMA.Mo140773

theorem OMA.solution : type_of% @OMA.S_mo_140773.main := by
  intro h
  obtain ⟨b,_,ib,hb,_⟩ := h P Q 1 rel existsSalem
  have hm : P.Monic := hb ▸ minpoly.monic ib
  change P.coeff P.natDegree = 1 at hm
  rw [pd] at hm
  norm_num [P,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C,coeff_one] at hm
