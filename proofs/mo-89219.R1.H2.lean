import OMAReductions.R_mo_89219_R1

/-!
# Nonvanishing of all minimax integral second differences

For an integer branching factor c ≥ 2, put W(x) = (1-(1-x)^c)/c.
In this coordinate the negative central difference at every positive depth
is A W^k (1+c Q(W)) with A a positive integer and Q an integer polynomial.
The moments of W satisfy M(j+1)/M(j)=(j+1)/(1+c(j+1)). Consequently
the integral divided by A M(k) is one modulo c in the ring of fractions
with denominators congruent to one modulo c. This proves it is nonzero.

Source https://mathoverflow.net/questions/89219
Credit @Oceanswave
-/

namespace MinimaxArithmetic
open Polynomial

/-- The error after the linear term of an integral power is a multiple of the square. -/
theorem power_remainder {R : Type*} [CommRing R] (u : R) (n : ℕ) :
    ∃ q : R, (1+u)^n = 1 + n*u + u^2*q := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨n+q+u*q,?_⟩
    rw [pow_succ,hq]
    push_cast
    ring

noncomputable def step (c : ℕ) (z : ℤ[X]) := (1-(1-z)^c)^c
noncomputable def encoded (c : ℕ) : ℕ → ℤ[X]
  | 0 => ((c:ℤ[X])*X)^c
  | n+1 => step c (encoded c n)

/-- In the coordinate W = (1-(1-x)^c)/c, each iterate is a positive
integer times a monomial, times an integer polynomial congruent to one modulo c. -/
theorem shape (c n : ℕ) (hc : 2 ≤ c) :
    ∃ (a : ℤ) (k : ℕ) (Q : ℤ[X]), 0 < a ∧ (c:ℤ)^2 ∣ a ∧
      encoded c n = C a*X^k*(1+(c:ℤ[X])*Q) := by
  have hpos : (0:ℤ) < c := by exact_mod_cast (by omega : 0<c)
  induction n with
  | zero =>
    refine ⟨(c:ℤ)^c,c,0,pow_pos hpos _,pow_dvd_pow _ hc,?_⟩
    simp [encoded,mul_pow]
  | succ n ih =>
    obtain ⟨a,k,Q,ha,⟨b,hb⟩,hF⟩ := ih
    let U : ℤ[X] := 1+(c:ℤ[X])*Q
    let Y := encoded c n
    have hy : Y = C a*X^k*U := hF
    obtain ⟨q,hq⟩ := power_remainder (-Y) c
    let V := Q-C b*X^k*U^2*q
    have hca : C a = (c:ℤ[X])^2*C b := by simp [hb]
    have hh : 1-(1-Y)^c = C ((c:ℤ)*a)*X^k*(1+(c:ℤ[X])*V) := by
      rw [sub_eq_add_neg 1 Y,hq,hy,map_mul,map_natCast]
      dsimp only [V,U]
      rw [hca]
      ring
    obtain ⟨s,hs⟩ := power_remainder ((c:ℤ[X])*V) c
    let W : ℤ[X] := (c:ℤ[X])*V+(c:ℤ[X])*V^2*s
    have hw : (1+(c:ℤ[X])*V)^c = 1+(c:ℤ[X])*W := by rw [hs]; dsimp only [W]; ring
    refine ⟨((c:ℤ)*a)^c,k*c,W,pow_pos (mul_pos hpos ha) _,?_,?_⟩
    · exact (pow_dvd_pow (c:ℤ) hc).trans (by rw [mul_pow]; exact dvd_mul_right _ _)
    · change (1-(1-Y)^c)^c = _
      rw [hh,mul_pow,mul_pow,hw,← pow_mul,map_pow]

theorem step_square (c : ℕ) (hc : 2 ≤ c) (Y : ℤ[X]) :
    ∃ B, step c Y = Y^2*B := by
  obtain ⟨q,hq⟩ := power_remainder (-Y) c
  have h : 1-(1-Y)^c = Y*(c-Y*q) := by rw [sub_eq_add_neg 1 Y,hq]; ring
  refine ⟨Y^(c-2)*(c-Y*q)^c,?_⟩
  rw [step,h,mul_pow,← mul_assoc,← pow_add,show 2+(c-2)=c by omega]

theorem difference_shape (c n : ℕ) (hc : 2 ≤ c) :
    ∃ (a : ℤ) (k : ℕ) (Q : ℤ[X]), 0 < a ∧
      encoded c n + encoded c (n+2) - 2*encoded c (n+1) = C a*X^k*(1+(c:ℤ[X])*Q) := by
  let Y := encoded c n
  obtain ⟨a,k,Q,ha,⟨b,hb⟩,hy⟩ := shape c n hc
  obtain ⟨B,h1⟩ := step_square c hc Y
  obtain ⟨D,h2⟩ := step_square c hc (step c Y)
  let U : ℤ[X] := 1+(c:ℤ[X])*Q
  have he : Y = C a*X^k*U := hy
  let L := Y^2*B^2*D-2*B
  refine ⟨a,k,Q+(c:ℤ[X])*C b*X^k*U^2*L,ha,?_⟩
  change Y + step c (step c Y) - 2*step c Y = _
  have main : Y + step c (step c Y) - 2*step c Y = Y+Y^2*L := by
    rw [h2,h1]
    dsimp only [L]
    ring
  rw [main,he]
  have hca : C a = (c:ℤ[X])^2*C b := by simp [hb]
  rw [hca]
  dsimp only [U]
  ring

end MinimaxArithmetic

namespace MinimaxArithmetic
open MeasureTheory Polynomial

noncomputable def coord (c : ℕ) (x : ℝ) := (1-(1-x)^c)/c
noncomputable def moment (c j : ℕ) := ∫ x in (0:ℝ)..1, (coord c x)^j

theorem coord_cont (c : ℕ) : Continuous (coord c) := by unfold coord; fun_prop

/-- Integrating the derivative of (1-x) W(x)^(j+1) gives a beta moment recurrence. -/
theorem beta_step (c j : ℕ) (hc : 2 ≤ c) :
    (1+(c:ℝ)*(j+1))*moment c (j+1) = (j+1)*moment c j := by
  have hc0 : (c:ℝ) ≠ 0 := by exact_mod_cast (by omega : c≠0)
  have hcoord (x : ℝ) : HasDerivAt (coord c) ((1-x)^(c-1)) x := by
    have h := ((hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).pow c)).div_const (c:ℝ)
    convert h using 1 <;> try rfl
    change (1-x)^(c-1) = (0-(c:ℝ)*(1-x)^(c-1)*(0-1))/c
    field_simp
    ring
  let D := fun x : ℝ => ((j:ℝ)+1)*(coord c x)^j - (1+(c:ℝ)*(j+1))*(coord c x)^(j+1)
  have hD (x : ℝ) : HasDerivAt (fun x : ℝ => (1-x)*(coord c x)^(j+1)) (D x) x := by
    have h := ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).mul ((hcoord x).pow (j+1))
    convert h using 1 <;> try rfl
    change ((j:ℝ)+1)*coord c x^j - (1+c*(j+1))*coord c x^(j+1) =
      (0-1)*coord c x^(j+1)+(1-x)*((↑(j+1):ℝ)*coord c x^(j+1-1)*(1-x)^(c-1))
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    have hx : (1-x)*(1-x)^(c-1) = 1-(c:ℝ)*coord c x := by
      rw [← pow_succ',show c-1+1=c by omega,coord]
      field_simp
      ring
    rw [pow_succ (coord c x) j]
    linear_combination -(((j:ℝ)+1)*(coord c x)^j)*hx
  have hcont : Continuous D := by
    exact (((coord_cont c).pow j).const_mul _).sub (((coord_cont c).pow (j+1)).const_mul _)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
    (fun x _ => hD x) (hcont.intervalIntegrable _ _)
  change (∫ x in (0:ℝ)..1, ((j:ℝ)+1)*(coord c x)^j-(1+(c:ℝ)*(j+1))*(coord c x)^(j+1)) = _ at h
  rw [intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
  · have h0 : coord c 0 = 0 := by simp [coord]
    simp only [h0,zero_pow (Nat.succ_ne_zero _),mul_zero,sub_self,zero_mul,sub_zero] at h
    unfold moment
    linarith
  all_goals apply Continuous.intervalIntegrable; apply Continuous.const_mul; exact (coord_cont _).pow _

theorem moment_pos (c : ℕ) (hc : 2 ≤ c) (j : ℕ) : 0 < moment c j := by
  induction j with
  | zero => simp [moment]
  | succ j ih =>
    have h := beta_step c j hc
    have hp : 0 < ((j:ℝ)+1) * moment c j := mul_pos (by positivity) ih
    exact (pos_of_mul_pos_right (h.symm ▸ hp) (by positivity))

/-- Rational numbers representable with an integer denominator equal to one modulo c. -/
def regular (c : ℕ) (r : ℝ) : Prop := ∃ a b : ℤ, r*(1+(c:ℝ)*b) = a

theorem regular_int (c : ℕ) (a : ℤ) : regular c a :=
  ⟨a,0,by simp⟩

theorem regular_add {c : ℕ} {x y : ℝ} (hx : regular c x) (hy : regular c y) :
    regular c (x+y) := by
  obtain ⟨a,b,h⟩ := hx
  obtain ⟨d,e,g⟩ := hy
  refine ⟨a*(1+c*e)+d*(1+c*b),b+e+c*b*e,?_⟩
  push_cast
  linear_combination (1+(c:ℝ)*e)*h+(1+(c:ℝ)*b)*g

theorem regular_mul {c : ℕ} {x y : ℝ} (hx : regular c x) (hy : regular c y) :
    regular c (x*y) := by
  obtain ⟨a,b,h⟩ := hx
  obtain ⟨d,e,g⟩ := hy
  refine ⟨a*d,b+e+c*b*e,?_⟩
  push_cast
  linear_combination (y*(1+(c:ℝ)*e))*h+(a:ℝ)*g

theorem unit_ne_zero {c : ℕ} (hc : 2 ≤ c) {x : ℝ} (hx : regular c x) : 1+(c:ℝ)*x ≠ 0 := by
  obtain ⟨a,b,h⟩ := hx
  intro hz
  have eq : (1:ℝ) = (c:ℝ)*(-a-b) := by linear_combination (1+(c:ℝ)*b)*hz-(c:ℝ)*h
  have hi : (1:ℤ) = (c:ℤ)*(-a-b) := by exact_mod_cast eq
  have dv : (c:ℤ) ∣ 1 := ⟨_,hi⟩
  have := Int.le_of_dvd (by decide : (0:ℤ)<1) dv
  omega

theorem regular_ratio (c k j : ℕ) (hc : 2 ≤ c) :
    regular c (moment c (k+j)/moment c k) := by
  have hpos := moment_pos c hc k
  induction j with
  | zero => simpa [hpos.ne'] using regular_int c 1
  | succ j ih =>
    let m := k+j
    have he := beta_step c m hc
    have den : (1+(c:ℝ)*(m+1)) ≠ 0 := by positivity
    have heq : moment c (k+(j+1))/moment c k =
        (moment c (k+j)/moment c k)*(((m:ℝ)+1)/(1+(c:ℝ)*(m+1))) := by
      change moment c (m+1)/moment c k = (moment c m/moment c k)*_
      field_simp [den,hpos.ne']
      linear_combination he
    rw [heq]
    apply regular_mul ih
    refine ⟨(m:ℤ)+1,(m:ℤ)+1,?_⟩
    push_cast
    field_simp

end MinimaxArithmetic

namespace MinimaxArithmetic
open MeasureTheory Polynomial

noncomputable def atCoord (c : ℕ) (P : ℤ[X]) (x : ℝ) := P.eval₂ (Int.castRingHom ℝ) (coord c x)

theorem eval_cont (c : ℕ) (P : ℤ[X]) : Continuous (atCoord c P) := by
  change Continuous (fun x => P.eval₂ (Int.castRingHom ℝ) (coord c x))
  simp_rw [eval₂_eq_sum_range]
  apply continuous_finsetSum
  intro i _
  exact ((coord_cont _).pow _).const_mul _

/-- Dividing any higher weighted moment by the leading moment introduces only
denominators congruent to one modulo the branching factor. -/
theorem regular_weighted (c k : ℕ) (hc : 2 ≤ c) (Q : ℤ[X]) :
    regular c ((∫ x in (0:ℝ)..1, coord c x^k * atCoord c Q x)/moment c k) := by
  have point (x : ℝ) : coord c x^k * atCoord c Q x =
      ∑ j ∈ Finset.range (Q.natDegree+1), (Q.coeff j:ℝ)*coord c x^(k+j) := by
    simp only [atCoord,eval₂_eq_sum_range,Finset.mul_sum,Int.coe_castRingHom,pow_add]
    apply Finset.sum_congr rfl
    intros
    ring
  simp_rw [point]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul,Finset.sum_div,mul_div_assoc]
    apply Finset.sum_induction
    · exact fun _ _ => regular_add
    · simpa using regular_int c 0
    · intro j _
      exact regular_mul (regular_int _ _) (regular_ratio c k j hc)
  · intro j _
    exact (((coord_cont c).pow _).const_mul _).intervalIntegrable _ _

theorem integral_shape_ne (c k : ℕ) (hc : 2 ≤ c) (a : ℤ) (ha : 0 < a) (Q : ℤ[X]) :
    (∫ x in (0:ℝ)..1, atCoord c (C a*X^k*(1+(c:ℤ[X])*Q)) x) ≠ 0 := by
  let w := ∫ x in (0:ℝ)..1, coord c x^k * atCoord c Q x
  have hreg := regular_weighted c k hc Q
  have hm := moment_pos c hc k
  have hn := unit_ne_zero hc hreg
  have piece (x : ℝ) : atCoord c (C a*X^k*(1+(c:ℤ[X])*Q)) x =
      (a:ℝ)*(coord c x^k + c*(coord c x^k*atCoord c Q x)) := by
    simp only [atCoord,eval₂_mul,eval₂_add,eval₂_pow,eval₂_C,eval₂_X,eval₂_one,eval₂_natCast,Int.coe_castRingHom]
    ring
  simp_rw [piece]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add,intervalIntegral.integral_const_mul]
  · change (a:ℝ)*(moment c k+c*w) ≠ 0
    apply mul_ne_zero (by exact_mod_cast ha.ne')
    intro h
    apply hn
    change 1+(c:ℝ)*(w/moment c k) = 0
    field_simp [hm.ne']
    linarith
  · exact ((coord_cont c).pow k).intervalIntegrable _ _
  · exact ((((coord_cont c).pow k).mul (eval_cont _ _)).const_mul _).intervalIntegrable _ _

noncomputable def iterPoly (c n : ℕ) : ℤ[X] := (step c)^[n] X

theorem at_encoded (c n : ℕ) (hc : 2 ≤ c) (x : ℝ) :
    atCoord c (encoded c n) x = (iterPoly c (n+1)).eval₂ (Int.castRingHom ℝ) x := by
  have hn : (c:ℝ) ≠ 0 := by exact_mod_cast (by omega : c≠0)
  induction n with
  | zero =>
    simp only [iterPoly,Nat.zero_add,Function.iterate_one,encoded,step,atCoord,eval₂_pow,eval₂_mul,eval₂_natCast,eval₂_X,eval₂_one,eval₂_sub,coord]
    field_simp
  | succ n ih =>
    rw [show iterPoly c (n+1+1) = step c (iterPoly c (n+1)) from Function.iterate_succ_apply' _ _ _]
    change atCoord c (step c (encoded c n)) x = (step c (iterPoly c (n+1))).eval₂ (Int.castRingHom ℝ) x
    simp only [atCoord,step,eval₂_pow,eval₂_sub,eval₂_one] at *
    rw [ih]

theorem nonzero_integral (c n : ℕ) (hc : 2 ≤ c) (hn : 1 ≤ n) :
    (∫ x in (0:ℝ)..1, (iterPoly c (n+1) + iterPoly c (n+1) -
      iterPoly c n - iterPoly c (n+2)).eval₂ (Int.castRingHom ℝ) x) ≠ 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  obtain ⟨a,k,Q,ha,hQ⟩ := difference_shape c m hc
  have hnz := integral_shape_ne c k hc a ha Q
  rw [← hQ] at hnz
  have point (x : ℝ) : (iterPoly c (m+1+1)+iterPoly c (m+1+1)-iterPoly c (m+1)-
      iterPoly c (m+1+2)).eval₂ (Int.castRingHom ℝ) x =
      -atCoord c (encoded c m + encoded c (m+2)-2*encoded c (m+1)) x := by
    simp only [eval₂_sub,eval₂_add,atCoord,eval₂_mul,eval₂_ofNat]
    change _ = -(atCoord c (encoded c m) x + atCoord c (encoded c (m+2)) x -
      2*atCoord c (encoded c (m+1)) x)
    simp only [at_encoded c _ hc]
    ring
  simp_rw [point,intervalIntegral.integral_neg]
  exact neg_ne_zero.mpr hnz

theorem certificate (P : ℤ[X]) :
    (∫ x in (0:ℝ)..1, P.eval₂ (Int.castRingHom ℝ) x) *
      ((∏ i ∈ Finset.range (P.natDegree+1), ((i:ℤ)+1) : ℤ) : ℝ) =
      ((∑ j ∈ Finset.range (P.natDegree+1), P.coeff j *
        ∏ i ∈ (Finset.range (P.natDegree+1)).erase j, ((i:ℤ)+1) : ℤ) : ℝ) := by
  simp_rw [Polynomial.eval₂_eq_sum_range]
  rw [intervalIntegral.integral_finsetSum]
  · push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [intervalIntegral.integral_const_mul,integral_pow]
    have prod_eq := Finset.mul_prod_erase (Finset.range (P.natDegree+1)) (fun i => (i:ℝ)+1) (a := j) hj
    rw [← prod_eq]
    simp only [one_pow,zero_pow (Nat.succ_ne_zero j),sub_zero]
    field_simp
    rfl
  · intro j _
    exact ((continuous_id.pow j).const_mul _).intervalIntegrable _ _

end MinimaxArithmetic

open MinimaxArithmetic Polynomial in
theorem OMA.solution : OMA.R_mo_89219_R1.H2 := by
  intro c n hc hn
  let P := iterPoly c (n+1) + iterPoly c (n+1) - iterPoly c n - iterPoly c (n+2)
  change (∑ j ∈ Finset.range (P.natDegree+1), P.coeff j *
    ∏ i ∈ (Finset.range (P.natDegree+1)).erase j, ((i:ℤ)+1)) ≠ 0
  intro h
  have eq := certificate P
  rw [h,Int.cast_zero] at eq
  have hp : (0:ℤ) < ∏ i ∈ Finset.range (P.natDegree+1), ((i:ℤ)+1) :=
    Finset.prod_pos (fun _ _ => by positivity)
  exact (mul_ne_zero (nonzero_integral c n hc hn) (by exact_mod_cast hp.ne')) eq
