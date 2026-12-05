import OMAStatements.S_oeis_a117594

/-!
For a sequence of Pell parameters t, take n = 125 t⁶ + 3 t and c = 3125 t¹⁰ + 125 t⁵ + 1.
The normalized cube gap tends in absolute value to 1/√5. A Laurent expansion in powers of
9 + 4√5 places the fractional part of √(n⁵) strictly between 0.30 and 0.36 in the limit.
Both neighboring squares are therefore farther from n⁵ than c³.
-/

namespace OMA.A117594
open Filter Topology
noncomputable section

/-- The terms of the binomial expansion of `(125*t^6+3*t)^(5/2)` down to degree zero. -/
def approx (t : ℝ) : ℝ :=
  Real.sqrt 5 * (78125*t^15 + 9375/2*t^10 + 675/8*t^5 + 27/80)

def delta : ℝ := Real.sqrt 5 * (1209600000 + 27/80) - 2704747826

private def pell : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | n+1 => (9*(pell n).1 + 20*(pell n).2, 4*(pell n).1 + 9*(pell n).2)

private def bigU : ℝ := 9 + 4*Real.sqrt 5
private def smallU : ℝ := 9 - 4*Real.sqrt 5

private theorem unit_prod : bigU * smallU = 1 := by
  unfold bigU smallU
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]

private theorem pell_eval (j : ℕ) :
    bigU ^ j = ((pell j).1 : ℝ) + Real.sqrt 5*(pell j).2 ∧
    smallU ^ j = ((pell j).1 : ℝ) - Real.sqrt 5*(pell j).2 := by
  induction j with
  | zero => norm_num [pell]
  | succ j ih =>
    rw [pow_succ, pow_succ, ih.1, ih.2]
    simp only [pell, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    unfold bigU smallU
    constructor <;> linear_combination (norm := ring)
      4 * ((pell j).2 : ℝ) * Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)

private theorem pell_diff (j : ℕ) :
    10 * ((pell j).2 : ℝ) = Real.sqrt 5 * (bigU^j - smallU^j) := by
  rw [(pell_eval j).1, (pell_eval j).2]
  linear_combination (norm := ring) -2 * ((pell j).2 : ℝ) *
    Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)

/-- Twice the trace of the j-th power of 9+4√5. -/
def t (j : ℕ) : ℕ := 4*(pell j).1

theorem t_tendsto : Tendsto t atTop atTop := by
  have h (j : ℕ) : j+1 ≤ (pell j).1 := by
    induction j with
    | zero => decide
    | succ j ih => simp only [pell]; omega
  exact tendsto_atTop_atTop.mpr fun b => ⟨b, fun j hj => by dsimp [t]; have := h j; omega⟩

/- Positive Laurent coefficients after substituting t=2*(u+u⁻¹) in the
   nonconstant powers in approx.  The missing constant coefficient is 1209600000. -/
private def weighted {R : Type*} [Semiring R] (f : ℕ → R) : R :=
  16473600027000*f 1 + 1008000000*f 2 + 12812800013500*f 3 + 576000000*f 4 +
  7687680002700*f 5 + 216000000*f 6 + 3494400000000*f 7 + 48000000*f 8 +
  1164800000000*f 9 + 4800000*f 10 + 268800000000*f 11 + 38400000000*f 13 +
  2560000000*f 15

def s (j : ℕ) : ℕ := 2704747826 + 10*weighted (fun l => (pell (j*l)).2)

private def positivePart (x : ℝ) : ℝ := weighted (fun l => x^l)

private theorem laurent {x y : ℝ} (hxy : x*y=1) :
    78125*(2*(x+y))^15 + 9375/2*(2*(x+y))^10 + 675/8*(2*(x+y))^5 =
      1209600000 + positivePart x + positivePart y := by
  have hx : x ≠ 0 := by aesop
  have hy : y=1/x := by apply (eq_div_iff hx).2; linarith [mul_comm x y]
  rw [hy]
  unfold positivePart weighted
  field_simp
  ring

private theorem s_eval (j : ℕ) :
    (s j : ℝ) = 2704747826 + Real.sqrt 5*(positivePart (bigU^j) - positivePart (smallU^j)) := by
  have h (l : ℕ) : 10 * ((pell (j*l)).2 : ℝ) =
      Real.sqrt 5*((bigU^j)^l - (smallU^j)^l) := by
    simpa only [pow_mul] using pell_diff (j*l)
  unfold s positivePart weighted
  push_cast
  linear_combination (norm := ring)
    16473600027000*h 1 + 1008000000*h 2 + 12812800013500*h 3 + 576000000*h 4 +
    7687680002700*h 5 + 216000000*h 6 + 3494400000000*h 7 + 48000000*h 8 +
    1164800000000*h 9 + 4800000*h 10 + 268800000000*h 11 + 38400000000*h 13 +
    2560000000*h 15

private theorem error_exact (j : ℕ) :
    approx (t j) - s j = delta + 2*Real.sqrt 5*positivePart (smallU^j) := by
  have trace : ((t j : ℕ) : ℝ) = 2*(bigU^j+smallU^j) := by
    simp only [t, Nat.cast_mul, Nat.cast_ofNat, (pell_eval j).1, (pell_eval j).2]
    ring
  have xy : bigU^j*smallU^j=1 := by rw [← mul_pow, unit_prod, one_pow]
  rw [approx, trace, s_eval, laurent xy]
  unfold delta
  ring

theorem pell_approx : Tendsto (fun j => approx (t j) - s j) atTop (𝓝 delta) := by
  have hh := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hp := Real.sqrt_nonneg 5
  have hlim : Tendsto (fun j : ℕ => smallU ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by dsimp [smallU]; nlinarith)
      (by dsimp [smallU]; nlinarith)
  have hc : Continuous positivePart := by unfold positivePart weighted; fun_prop
  have hw : Tendsto (fun j : ℕ => positivePart (smallU^j)) atTop (𝓝 0) := by
    simpa [Function.comp_def, positivePart, weighted] using hc.continuousAt.tendsto.comp hlim
  simpa only [error_exact, mul_zero, add_zero] using
    (tendsto_const_nhds (x := delta)).add ((tendsto_const_nhds (x := 2*Real.sqrt 5)).mul hw)

theorem delta_bounds : (3:ℝ)/10 < delta ∧ delta < 36/100 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hp := Real.sqrt_nonneg 5
  have hlo : (2704747826+3/10)/(1209600000+27/80:ℝ) < Real.sqrt 5 := by
    nlinarith only [hs, hp]
  have hhi : Real.sqrt 5 < (2704747826+36/100)/(1209600000+27/80:ℝ) := by
    nlinarith only [hs, hp]
  dsimp [delta]
  constructor <;> linarith

end
end OMA.A117594

namespace OMA.A117594
open Filter Topology

private noncomputable def rad (w : ℝ) := Real.sqrt ((125+3*w)^5)
private noncomputable def pol (w : ℝ) := Real.sqrt 5*(78125+9375/2*w+675/8*w^2+27/80*w^3)

private lemma rad_zero : rad 0 = 78125*Real.sqrt 5 := by
  simp only [rad,mul_zero,add_zero]
  rw [show (125:ℝ)^5=78125^2*5 by norm_num, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 78125)]

private lemma sqrt_div_scale {t : ℝ} (ht : 0<t) :
    Real.sqrt ((125*t^6+3*t)^5) = t^15 * rad (t⁻¹^5) := by
  have eq : (125*t^6+3*t)^5 = (t^15)^2*(125+3*(t⁻¹^5))^5 := by
    field_simp
  rw [eq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity),rad]

private lemma approx_scale {t : ℝ} (ht : 0<t) : approx t=t^15*pol (t⁻¹^5) := by
  unfold approx pol
  field_simp

private lemma parameter_limit :
    Tendsto (fun t : ℝ => t⁻¹^5) atTop (𝓝 0) := by
  simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 5

theorem sqrt_error : Tendsto
    (fun t : ℝ => Real.sqrt ((125*t^6+3*t)^5)-approx t) atTop (𝓝 0) := by
  let E (w : ℝ) := -(50625/64*w+2673/64*w^2+729/1280*w^3)/(rad w+pol w)
  have pos : 0 < rad 0+pol 0 := by rw [rad_zero]; norm_num [pol]; positivity
  have cont : ContinuousAt E 0 := by
    unfold E
    apply ContinuousAt.div
    · fun_prop
    · unfold rad pol
      fun_prop
    · exact pos.ne'
  have e0 : E 0=0 := by simp [E]
  rw [←e0]
  apply (cont.tendsto.comp parameter_limit).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  change E (t⁻¹^5) = _
  have den : 0 < rad (t⁻¹^5)+pol (t⁻¹^5) := by dsimp [rad,pol]; positivity
  apply (div_eq_iff den.ne').mpr
  have scale := sqrt_div_scale ht
  have ap := approx_scale ht
  have sq : (Real.sqrt ((125*t^6+3*t)^5))^2=(125*t^6+3*t)^5 := Real.sq_sqrt (by positivity)
  have gap : (125*t^6+3*t)^5-(approx t)^2 =
      -(50625/64*t^10+2673/64*t^5+729/1280) := by
    unfold approx
    linear_combination -(78125*t^15+9375/2*t^10+675/8*t^5+27/80)^2*
      (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5))
  apply (mul_right_cancel₀ (pow_ne_zero 15 ht.ne'))
  calc
    -(50625/64*(t⁻¹^5)+2673/64*(t⁻¹^5)^2+729/1280*(t⁻¹^5)^3)*t^15 =
      (125*t^6+3*t)^5-(approx t)^2 := by rw [gap]; field_simp
    _ = (Real.sqrt ((125*t^6+3*t)^5)-approx t)*(rad (t⁻¹^5)+pol (t⁻¹^5))*t^15 := by
      linear_combination -sq + (Real.sqrt ((125*t^6+3*t)^5)-approx t)*(scale+ap)

theorem cube_gap : Tendsto
    (fun t : ℝ => ((125*t^6+3*t)^5 - (3125*t^10+125*t^5+1)^3) /
      Real.sqrt ((125*t^6+3*t)^5)) atTop (𝓝 (-(1/Real.sqrt 5))) := by
  let G (w : ℝ) := -(78125+5625*w+132*w^2+w^3)/rad w
  have pos : 0 < rad 0 := by rw [rad_zero]; positivity
  have cont : ContinuousAt G 0 := by
    unfold G
    apply ContinuousAt.div
    · fun_prop
    · unfold rad
      fun_prop
    · exact pos.ne'
  have g0 : G 0 = -(1/Real.sqrt 5) := by
    simp [G,rad_zero]
    ring
  rw [←g0]
  apply (cont.tendsto.comp parameter_limit).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  change G (t⁻¹^5) = _
  rw [sqrt_div_scale ht]
  dsimp [G]
  have rd : 0 < rad (t⁻¹^5) := by dsimp [rad]; positivity
  field_simp
  ring

end OMA.A117594

namespace OMA.A117594
open Filter Topology S_oeis_a117594

/-- The fifth powers are constructed just above consecutive cubes in the base variable. -/
private theorem between_cubes (t : ℕ) (ht : 1 ≤ t) :
    ¬ ∃ m : ℕ, m^3 = 125*t^6 + 3*t := by
  rintro ⟨m, hm⟩
  have hlo : (5*t^2)^3 < 125*t^6 + 3*t := by
    calc (5*t^2)^3 = 125*t^6 := by ring
         _ < _ := by omega
  have ht2 : t ≤ t^2 := by simpa [pow_two] using Nat.mul_le_mul_right t ht
  have hhi : 125*t^6 + 3*t < (5*t^2+1)^3 := by
    nlinarith [Nat.zero_le (t^4)]
  rcases le_or_gt m (5*t^2) with h | h
  · have := Nat.pow_le_pow_left h 3
    omega
  · have := Nat.pow_le_pow_left (show 5*t^2+1 ≤ m by omega) 3
    omega

/-- A gap around the square root controls the distance to every integer square. -/
private theorem all_squares (n c s : ℕ) (r : ℝ)
    (hr : 4 ≤ r) (hr2 : r^2 = (n:ℝ)^5)
    (hlo : 3/10 < r - s) (hhi : r - s < 2/5)
    (hgap : |(n:ℝ)^5-(c:ℝ)^3| < r/2) (z : ℕ) :
    |(n:ℤ)^5-(c:ℤ)^3| < |(n:ℤ)^5-(z:ℤ)^2| := by
  suffices h : |(n:ℝ)^5-(c:ℝ)^3| < |(n:ℝ)^5-(z:ℝ)^2| by exact_mod_cast h
  apply hgap.trans
  rcases le_or_gt z s with hz | hz
  · have hz' : (z:ℝ) ≤ s := by exact_mod_cast hz
    have hz2 : (z:ℝ)^2 ≤ (s:ℝ)^2 := by gcongr
    have hp := mul_nonneg (show 0 ≤ r-(s:ℝ)-3/10 by linarith)
      (show 0 ≤ r+(s:ℝ) by positivity)
    have hh : r/2 < (n:ℝ)^5-(z:ℝ)^2 := by nlinarith
    exact hh.trans_le (le_abs_self _)
  · have hz' : (s:ℝ)+1 ≤ z := by exact_mod_cast Nat.succ_le_of_lt hz
    have hz2 : ((s:ℝ)+1)^2 ≤ (z:ℝ)^2 := by gcongr
    have hp := mul_nonneg (show 0 ≤ (s:ℝ)+1-r-3/5 by linarith)
      (show 0 ≤ (s:ℝ)+1+r by positivity)
    have hh : r/2 < -((n:ℝ)^5-(z:ℝ)^2) := by nlinarith
    exact hh.trans_le (neg_le_abs _)

theorem infinite_of_approximations (t s : ℕ → ℕ) (δ : ℝ)
    (ht : Tendsto t atTop atTop) (hδl : 3/10 < δ) (hδu : δ < 2/5)
    (hd : Tendsto (fun j => Real.sqrt ((125*(t j:ℝ)^6+3*t j)^5) - s j) atTop (𝓝 δ))
    (hc : ∀ᶠ j in atTop, |((125*(t j:ℝ)^6+3*t j)^5 -
       (3125*(t j:ℝ)^10+125*(t j:ℝ)^5+1)^3) / Real.sqrt ((125*(t j:ℝ)^6+3*t j)^5)| < 1/2) :
    {n : ℕ | IsTerm n}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  have he := (ht.eventually (eventually_gt_atTop (b+1))).and
    ((hd.eventually (Ioo_mem_nhds hδl hδu)).and hc)
  obtain ⟨j, hj, ⟨hl,hu⟩, hgap⟩ := he.exists
  let u := t j
  let n := 125*u^6 + 3*u
  let c := 3125*u^10 + 125*u^5 + 1
  let r := Real.sqrt ((n:ℝ)^5)
  have hu1 : 1 ≤ u := by dsimp [u]; omega
  have hn : u ≤ n := by dsimp [n]; omega
  refine ⟨n, ⟨between_cubes u hu1, c, ?_⟩, (show b < u by dsimp [u]; omega).trans_le hn⟩
  intro z
  have r2 : r^2 = (n:ℝ)^5 := Real.sq_sqrt (by positivity)
  have n16 : 16 ≤ n := by
    have := Nat.pow_le_pow_left hu1 6
    dsimp [n]
    norm_num at this
    omega
  have n16' : (16:ℝ) ≤ n := by exact_mod_cast n16
  have rn := Real.sqrt_nonneg ((n:ℝ)^5)
  have nn : (16:ℝ)^5 ≤ (n:ℝ)^5 := by gcongr
  have hr : 4 ≤ r := by change 0 ≤ r at rn; nlinarith
  apply all_squares n c (s j) r hr r2 _ _ _ z
  · simpa [r,n,u] using hl
  · simpa [r,n,u] using hu
  · have hc' : |((n:ℝ)^5-(c:ℝ)^3)/r| < 1/2 := by simpa [r,n,c,u] using hgap
    rw [abs_div, abs_of_pos (by linarith : 0 < r), div_lt_iff₀ (by linarith : 0 < r)] at hc'
    linarith

end OMA.A117594

namespace OMA.A117594
open Filter Topology

theorem infinite_terms : {n : ℕ | S_oeis_a117594.IsTerm n}.Infinite := by
  have ht : Tendsto (fun j : ℕ => (t j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp t_tendsto
  apply infinite_of_approximations t s delta t_tendsto delta_bounds.1 (by linarith [delta_bounds.2])
  · have h := (sqrt_error.comp ht).add pell_approx
    simpa [Function.comp_def, sub_add_sub_cancel, zero_add] using h
  · have hs : (2:ℝ) < Real.sqrt 5 := by
      have h := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
      nlinarith [Real.sqrt_nonneg 5]
    have hl : |-(1/Real.sqrt 5)| < 1/2 := by
      rw [abs_neg, abs_of_pos (by positivity), div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    exact ((cube_gap.comp ht).abs).eventually_lt_const hl

end OMA.A117594

theorem OMA.solution : type_of% @OMA.S_oeis_a117594.main := OMA.A117594.infinite_terms
