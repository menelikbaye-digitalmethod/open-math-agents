import OMAStatements.S_mse_1264972

/-!
# A cotangent criterion for the reciprocal quadratic series

Euler's cotangent expansion evaluates the unshifted series. A rational prefix
corrects for the shift. The positive square case telescopes and the zero
discriminant uses the Basel sum, as in the source question. For negative
discriminants we use Nesterenko's algebraic-independence theorem (Corollary 6,
doi:10.1070/SM1996v187n09ABEH000158) as an explicit arithmetic input. The
remaining open case concerns the displayed real cotangent at positive nonsquares.
Source and previously known analytic reductions: https://math.stackexchange.com/q/1264972
and https://mathoverflow.net/a/516262 .
-/

namespace QuadCot
open Filter Finset Topology

private theorem adjacent (u : ℕ) (hu : 0<u) : HasSum
    (fun n : ℕ => 1 / ((n:ℝ)+u) - 1 / ((n:ℝ)+u+1)) (1/(u:ℝ)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (by
    intro n
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))) ]
  have hlim : Tendsto (fun n : ℕ => 1/((n:ℝ)+u)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp
      (tendsto_add_atTop_nat u)
  have step (N : ℕ) : (∑ n ∈ range N, (1 / ((n:ℝ)+u) - 1 / ((n:ℝ)+u+1))) =
      1/(u:ℝ) - 1/((N:ℝ)+u) := by
    induction N with
    | zero => simp
    | succ N ih => rw [sum_range_succ,ih]; push_cast; ring_nf
  simp_rw [step]
  simpa using (tendsto_const_nhds (x:=1/(u:ℝ))).sub hlim

private theorem telescope (u : ℕ) (hu : 0<u) (l : ℕ) : HasSum
    (fun n : ℕ => 1 / ((n:ℝ)+u) - 1 / ((n:ℝ)+u+l))
    ((∑ j ∈ range l, 1 / ((u:ℚ)+j) : ℚ) : ℝ) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h := ih.add (adjacent (u+l) (by omega))
    convert h using 1
    · ext n
      push_cast
      ring_nf
    · rw [sum_range_succ]
      push_cast
      rfl

theorem square_rational {a b k : ℕ} (hb : 0<b) (hk : 0<k)
    (hd : (a:ℤ)^2-b=(k:ℤ)^2) :
    ∃ q : ℚ, HasSum (fun n : ℕ => (1:ℝ)/((n:ℝ)^2+2*(a:ℝ)*(n:ℝ)+(b:ℝ))) (q:ℝ) := by
  have hka : k<a := by
    by_contra! h
    have h' : (a:ℤ)≤k := by exact_mod_cast h
    nlinarith [mul_nonneg (sub_nonneg.mpr h') (show 0≤(k:ℤ)+a by positivity),
      (show 0<(b:ℤ) by exact_mod_cast hb)]
  let u := a-k
  have hu : 0<u := by dsimp [u]; omega
  have he : u+k=a := by dsimp [u]; omega
  let S : ℚ := ∑ j ∈ range (2*k), 1/((u:ℚ)+j)
  refine ⟨(1/(2*(k:ℚ)))*S, ?_⟩
  have h := (telescope u hu (2*k)).mul_left (1/(2*(k:ℝ)))
  convert! h using 1
  · funext n
    have hr : (u:ℝ)+k=a := by exact_mod_cast he
    have hd' : (a:ℝ)^2-b=(k:ℝ)^2 := by exact_mod_cast hd
    have hb' : 0<(b:ℝ) := by positivity
    have den : (n:ℝ)^2+2*a*n+b = ((n:ℝ)+u)*((n:ℝ)+u+2*k) := by
      rw [←hr] at hd' ⊢
      nlinarith
    push_cast
    rw [den]
    field_simp
    ring
  · push_cast [S]
    rfl

theorem zero_rat_pi {a b : ℕ} (h : (a:ℤ)^2-b=0) {q : ℚ}
    (hs : HasSum (fun n : ℕ => (1:ℝ)/((n:ℝ)^2+2*(a:ℝ)*(n:ℝ)+(b:ℝ))) (q:ℝ)) :
    ∃ r : ℚ, (r:ℝ)=Real.pi^2/6 := by
  have hd : (a:ℝ)^2-b=0 := by exact_mod_cast h
  let f := fun n : ℕ => 1 / (n:ℝ)^2
  have tail : HasSum (fun n : ℕ => f (n+a)) (q:ℝ) := by
    convert hs using 1
    ext n
    dsimp [f]
    push_cast
    congr 1
    nlinarith
  have full := (hasSum_nat_add_iff a).mp tail
  refine ⟨(∑ j ∈ range a, 1/(j:ℚ)^2)+q,?_⟩
  push_cast
  simpa only [f,add_comm] using full.unique hasSum_zeta_two

end QuadCot


/-! Specialization of the complex Mittag-Leffler expansion of cotangent
to reciprocal quadratics, with the exact finite correction for a positive
integer translation. -/

namespace QuadCot

theorem hasSum_reciprocal {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    HasSum (fun n : ℕ => 1 / (((n : ℂ) + 1)^2 - z^2))
      (1 / (2*z^2) - (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ)*z) / (2*z)) := by
  have h : HasSum (cotTerm z) ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ)*z) - 1/z) := by
    rw [cot_series_rep' hz]
    exact (summable_cotTerm hz).hasSum
  have hz0 := Complex.integerComplement.ne_zero hz
  convert! h.mul_left (-1/(2*z)) using 1
  · funext n
    rw [cotTerm_identity hz]
    have hden : (z + ((n:ℂ)+1)) * (z - ((n:ℂ)+1)) = -(((n:ℂ)+1)^2-z^2) := by ring
    rw [hden, div_neg]
    field_simp [hz0]
  · field_simp [hz0]
    ring

theorem rational_cot_of_hasSum {a b : ℕ} (ha : 0 < a) {z : ℂ}
    (hz : z ∈ Complex.integerComplement) (hd : z^2 = (a:ℂ)^2 - b)
    {q : ℚ} (hs : HasSum (fun n : ℕ => (1:ℝ) / ((n:ℝ)^2 + 2*(a:ℝ)*(n:ℝ) + (b:ℝ))) (q:ℝ)) :
    ∃ r : ℚ, (r:ℂ) = (Real.pi:ℂ)*Complex.cot ((Real.pi:ℂ)*z)/z := by
  let f (n : ℕ) : ℚ := 1 / (((n:ℚ)+1)^2 - ((a:ℚ)^2-b))
  have hcast (n : ℕ) : (f n : ℂ) = 1 / (((n:ℂ)+1)^2-z^2) := by
    dsimp [f]
    push_cast
    rw [hd]
  have ha1 : ((a-1:ℕ):ℂ)+1 = a := by exact_mod_cast (show a-1+1=a by omega)
  have ht : HasSum (fun n : ℕ => (f (n+(a-1)):ℂ)) (q:ℂ) := by
    convert! Complex.hasSum_ofReal.mpr hs using 1
    · funext n
      rw [hcast,hd]
      push_cast
      congr 1
      linear_combination (2*(n:ℂ)+(a:ℂ)+((a-1:ℕ):ℂ)+1)*ha1
  have hfull := (hasSum_nat_add_iff (f:=fun n => (f n:ℂ)) (a-1)).mp ht
  have hcot := hasSum_reciprocal hz
  simp only [← hcast] at hcot
  have h := hfull.unique hcot
  refine ⟨1/((a:ℚ)^2-b) - 2*(q+∑ n ∈ Finset.range (a-1), f n), ?_⟩
  push_cast
  rw [← hd]
  have hz0 := Complex.integerComplement.ne_zero hz
  field_simp [hz0] at h ⊢
  linear_combination -h

end QuadCot


namespace ReciprocalQuadratic

/-- Nesterenko's algebraic-independence consequence for positive integer radicands. -/
private def NesterenkoInput : Prop := ∀ m : ℕ, 0 < m →
  AlgebraicIndependent ℚ (![Real.pi, Real.exp (Real.pi * Real.sqrt m)] : Fin 2 → ℝ)

open MvPolynomial in
theorem pi_sq_div_six_ne_rat (h : NesterenkoInput) (q : ℚ) :
    Real.pi ^ 2 / 6 ≠ q := by
  intro eq
  let P : MvPolynomial (Fin 2) ℚ := X 0 ^ 2 - C (6*q)
  have hp : P = 0 := (h 1 (by decide)).eq_zero_of_aeval_eq_zero P (by
    simp [P]
    linarith)
  have a := congrArg (eval (fun _ => (0:ℚ))) hp
  have b := congrArg (eval (fun _ => (1:ℚ))) hp
  simp [P] at a b
  linarith

open Complex in
private theorem cot_neg_relation {t : ℝ} (ht : 0<t) (q : ℚ)
    (h : (Real.pi : ℂ) * cot ((Real.pi : ℂ) * (I * (t:ℂ))) / (I * (t:ℂ)) = (q:ℂ)) :
    Real.pi * Real.cosh (Real.pi*t) = -(q:ℝ)*t*Real.sinh (Real.pi*t) := by
  have hp : 0 < Real.pi * t := mul_pos Real.pi_pos ht
  have hs : (Real.sinh (Real.pi*t) : ℂ) ≠ 0 := by exact_mod_cast (Real.sinh_pos_iff.mpr hp).ne'
  have hT : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have eq := (div_eq_iff (mul_ne_zero I_ne_zero hT)).mp h
  have arg : (Real.pi : ℂ)*(I*(t:ℂ)) = ((Real.pi*t : ℝ):ℂ)*I := by push_cast; ring
  rw [cot_eq_cos_div_sin, arg, cos_mul_I, sin_mul_I, ← ofReal_cosh, ← ofReal_sinh,
    ← mul_div_assoc] at eq
  have ee := (div_eq_iff (mul_ne_zero hs I_ne_zero)).mp eq
  have rhs : (q : ℂ) * (I*(t:ℂ)) * ((Real.sinh (Real.pi*t) : ℂ)*I) =
      -(q:ℂ)*(t:ℂ)*(Real.sinh (Real.pi*t) : ℂ) := by
    linear_combination (q:ℂ)*(t:ℂ)*(Real.sinh (Real.pi*t):ℂ)*I_sq
  rw [rhs] at ee
  exact_mod_cast ee

open MvPolynomial in
theorem cot_imag_ne_rat (h : NesterenkoInput) (m : ℕ) (hm : 0 < m) (q : ℚ) :
    let z : ℂ := Complex.I * (Real.sqrt m : ℂ)
    (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) / z ≠ (q:ℂ) := by
  dsimp only
  intro eq
  let t := Real.sqrt m
  let E := Real.exp (Real.pi*t)
  have ht : 0<t := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  have hE : E ≠ 0 := (Real.exp_pos _).ne'
  have hr := cot_neg_relation (t:=t) ht q eq
  rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg] at hr
  change Real.pi * ((E+E⁻¹)/2) = -(q:ℝ)*t*((E-E⁻¹)/2) at hr
  field_simp [hE] at hr
  have he : Real.pi * (E^2+1) = -(q:ℝ)*t*(E^2-1) := by linarith only [hr]
  have sq := congrArg (fun x:ℝ => x^2) he
  have ht2 : t^2 = (m:ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
  let P : MvPolynomial (Fin 2) ℚ := X 0^2*(X 1^2+1)^2 - C ((m:ℚ)*q^2)*(X 1^2-1)^2
  have hp : P = 0 := (h m hm).eq_zero_of_aeval_eq_zero P (by
    simp [P]
    change Real.pi^2*(E^2+1)^2 - (m:ℝ)*(q:ℝ)^2*(E^2-1)^2 = 0
    rw [← ht2]
    linear_combination sq)
  have bad := congrArg (eval (fun _ => (1:ℚ))) hp
  norm_num [P] at bad

end ReciprocalQuadratic


namespace QuadCot
theorem square_of_rational {a b : ℕ} (ha : 0<a) {q : ℚ}
    (hs : HasSum (fun n : ℕ => (1:ℝ)/((n:ℝ)^2+2*(a:ℝ)*(n:ℝ)+(b:ℝ))) (q:ℝ))
    (hzero : ∀ r : ℚ, Real.pi^2/6 ≠ r)
    (hneg : ∀ m : ℕ, 0 < m → ∀ r : ℚ, let z : ℂ := Complex.I * (Real.sqrt m : ℂ)
      (Real.pi:ℂ)*Complex.cot ((Real.pi:ℂ)*z)/z ≠ (r:ℂ))
    (hpos : ∀ m : ℕ, 0 < m → ¬ IsSquare m →
      Irrational (Real.pi * Real.cot (Real.pi * Real.sqrt m) / Real.sqrt m)) :
    ∃ k : ℕ, 0<k ∧ (a:ℤ)^2-b=(k:ℤ)^2 := by
  by_cases h : (a:ℤ)^2-b=0
  · obtain ⟨r,hr⟩ := zero_rat_pi h hs
    exact (hzero r hr.symm).elim
  rcases lt_or_gt_of_ne h with hn | hp
  · let m := (b:ℕ)-a^2
    have hb : a^2 < b := by exact_mod_cast (show (a:ℤ)^2 < b by omega)
    have hm : 0 < m := Nat.sub_pos_of_lt hb
    have hmi : (m:ℂ)=(b:ℂ)-(a:ℂ)^2 := by
      dsimp [m]; rw [Nat.cast_sub hb.le,Nat.cast_pow]
    let z := Complex.I * (Real.sqrt m : ℂ)
    have ht : 0<Real.sqrt m := Real.sqrt_pos.mpr (by exact_mod_cast hm)
    have hsq : (Real.sqrt m : ℂ)^2=(m:ℂ) := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg m)
    have hz : z ∈ Complex.integerComplement := by
      rintro ⟨j,hj⟩
      have he := congrArg Complex.im hj
      simp [z] at he
      linarith
    have hd : z^2=(a:ℂ)^2-b := by
      dsimp [z]; rw [mul_pow,Complex.I_sq,hsq,hmi]; ring
    obtain ⟨r,hr⟩ := rational_cot_of_hasSum ha hz hd hs
    exact (hneg m hm r hr.symm).elim
  · let m := a^2-b
    have hb : b<a^2 := by exact_mod_cast (show (b:ℤ)<(a:ℤ)^2 by omega)
    have hm : 0 < m := Nat.sub_pos_of_lt hb
    have hmi : (m:ℤ)=(a:ℤ)^2-b := by
      dsimp [m]; rw [Nat.cast_sub hb.le,Nat.cast_pow]
    by_cases hsq : IsSquare m
    · obtain ⟨k,hk⟩ := hsq
      refine ⟨k,?_,?_⟩
      · by_contra! hk0
        have : k=0 := by omega
        simp [this] at hk
        omega
      · rw [←hmi,hk,Nat.cast_mul,pow_two]
    have hz : (Real.sqrt m : ℂ) ∈ Complex.integerComplement := by
      rintro ⟨j,hj⟩
      apply (irrational_sqrt_natCast_iff.mpr hsq).ne_rat (j:ℚ)
      have he := congrArg Complex.re hj
      simpa using he.symm
    have hd : (Real.sqrt m : ℂ)^2=(a:ℂ)^2-b := by
      calc
        _ = (m:ℂ) := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg m)
        _ = _ := by exact_mod_cast hmi
    obtain ⟨r,hr⟩ := rational_cot_of_hasSum ha hz hd hs
    exfalso
    apply (hpos m hm hsq).ne_rat r
    apply Complex.ofReal_injective
    push_cast
    exact hr.symm

end QuadCot

namespace OMA.R_mse_1264972_R1

/-- Nesterenko's algebraic-independence theorem for imaginary quadratic arguments. -/
def H1 : Prop := ∀ m : ℕ, 0 < m →
  AlgebraicIndependent ℚ (![Real.pi, Real.exp (Real.pi * Real.sqrt m)] : Fin 2 → ℝ)

/-- Irrationality of the normalized real cotangent at positive nonsquare radicands. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → ¬ IsSquare m →
  Irrational (Real.pi * Real.cot (Real.pi * Real.sqrt m) / Real.sqrt m)

theorem main : H1 → H2 → type_of% @OMA.S_mse_1264972.main := by
  intro h1 h2 a b ha hb
  constructor
  · rintro ⟨q,hs⟩
    exact QuadCot.square_of_rational ha hs (ReciprocalQuadratic.pi_sq_div_six_ne_rat h1)
      (ReciprocalQuadratic.cot_imag_ne_rat h1) h2
  · rintro ⟨k,hk,hd⟩
    exact QuadCot.square_rational hb hk hd

end OMA.R_mse_1264972_R1
