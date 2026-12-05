import OMAStatements.S_oeis_a351221

/-!
# Sun's 6-3-2 conjecture: positive coordinates from signed Mordell points

The registered problem asks whether every nonnegative integer, after
multiplication by a nonzero sixth power, is a sum of a sixth power,
a cube and a square of natural numbers. Equivalently, every nonnegative
rational should be a sum of those three powers of nonnegative rationals.
We prove this last equivalence by weighted denominator clearing.

For a fixed positive B, an arbitrary affine rational point on Y²=X³+B
suffices to write B as a nonnegative rational cube plus a rational square.
For X≤0 the point directly gives the desired signs. For X>0 the classical
tangent duplication gives another point with new coordinate U<X/4 and
4Y²U=X(X³-8B). If U remains positive, X³>8B and U³≤X³-B.
Induction on a natural upper bound for X³/B therefore terminates.
For an integral witness W²=X³+B with X³≤8B and W>0, a closed
duplication identity gives an explicit denominator 2W. In particular
all t⁶+(W²-1) for t≥0 and W≥2 have this denominator available.

Thus at each n it suffices to find a nonnegative rational shift u with
u⁶≤n and an affine rational point of either sign on Y²=X³+n-u⁶.
Any admissible integral shift carrying such a point suffices unconditionally.
Scaling the weighted coordinates removes all sixth-power factors of n.
The remaining two obligations concern cube-free coefficients and
sixth-power-free coefficients with a nontrivial cube factor. In both,
every admissible integral shift lacks affine rational points, and the
only remaining task is to find a genuinely fractional shift with an
affine rational point. These obligations are also necessary.

Conjecture and source: Zhi-Wei Sun, OEIS A351221. Registered Lean
statement by keiichisince1986-bot. The earlier #124906 splits at n=300.
The tangent formula here is the classical duplication law on a Mordell
curve. No assertion of the existence of rational points on arbitrary
fibers is used in the unconditional results.
-/

namespace RationalSixThreeTwo

/-- On the smooth curve Y²=X³+B, the tangent construction yields another
affine rational point. Its new X coordinate is strictly less than X/4
when X and B are positive. -/
theorem tangent {B x y : ℚ} (bp : 0 < B) (xp : 0 < x) (pt : y^2=x^3+B) :
    ∃ u v : ℚ, v^2=u^3+B ∧ 4*u < x ∧ 4*y^2*u=x*(x^3-8*B) := by
  have yp : y≠0 := by
    intro z
    rw [z] at pt
    nlinarith [pow_pos xp 3]
  let s:=3*x^2/(2*y)
  let u:=s^2-2*x
  let v:=s*(x-u)-y
  have sl : 2*y*s=3*x^2 := by dsimp [s]; field_simp
  have eq : 4*y^2*u=x*(x^3-8*B) := by
    dsimp [u]
    nlinarith [congrArg (fun a : ℚ => a^2) sl,congrArg (fun a : ℚ => x*a) pt]
  refine ⟨u,v,?_,?_,eq⟩
  · have poly (X Y S U C : ℚ) (h1 : Y^2=X^3+C) (h2 : 2*Y*S=3*X^2) (h3 : S^2-2*X-U=0) :
          (S*(X-U)-Y)^2=U^3+C := by
        linear_combination h1-(X-U)*h2+(U-X)^2*h3
    exact poly x y s u B pt sl (by dsimp [u]; ring)
  · have pos := sq_pos_of_ne_zero yp
    by_contra! opposite
    have h := mul_nonneg pos.le (sub_nonneg.mpr opposite)
    nlinarith [eq,congrArg (fun a : ℚ => x*a) pt,mul_pos xp bp]

/-- A positive rational B is a sum of a nonnegative rational cube and square
whenever its Mordell curve has any affine rational point. While the cube has
the wrong sign, doubling reduces X³ by at least B before another such step. -/
theorem positive_rep {B : ℚ} (bp : 0 < B) (x y : ℚ) (pt : y^2=x^3+B) :
    ∃ v z : ℚ, 0 ≤ v ∧ 0 ≤ z ∧ B=v^3+z^2 := by
  have finished (u v : ℚ) (p : v^2=u^3+B) (ok : u ≤ 0) :
      ∃ t z : ℚ, 0 ≤ t ∧ 0 ≤ z ∧ B=t^3+z^2 := by
    refine ⟨-u,|v|,by linarith,abs_nonneg _,?_⟩
    rw [sq_abs]
    linarith [show (-u)^3= -u^3 by ring]
  have descent (k : ℕ) (u v : ℚ) (p : v^2=u^3+B) (bound : u^3 ≤ (k:ℚ)*B) :
      ∃ t z : ℚ, 0 ≤ t ∧ 0 ≤ z ∧ B=t^3+z^2 := by
    induction k generalizing u v with
    | zero =>
      simp only [Nat.cast_zero,zero_mul] at bound
      apply finished u v p
      by_contra! pos
      exact (not_le_of_gt (pow_pos pos 3)) bound
    | succ k ih =>
      by_cases ok : u ≤ 0
      · exact finished u v p ok
      have up : 0 < u := by linarith
      obtain ⟨q,r,newp,less,eq⟩ := tangent bp up p
      by_cases doneQ : q ≤ 0
      · exact finished q r newp doneQ
      have qp : 0 < q := by linarith
      have vp : 0 < v^2 := by nlinarith [pow_pos up 3]
      have old : 0 < u^3-8*B := by
        have pos : 0 < u*(u^3-8*B) := by rw [←eq]; positivity
        exact pos_of_mul_pos_right pos up.le
      have dec := pow_lt_pow_left₀ less (show 0 ≤ 4*q by positivity) (by decide : 3≠0)
      push_cast at bound
      exact ih q r newp (by nlinarith)
  obtain ⟨k,hk⟩ := exists_nat_ge (x^3/B)
  exact descent k x y pt ((div_le_iff₀ bp).mp hk)

/-- A zero coefficient only needs the all-zero representation. -/
theorem signed_equivalence {B : ℚ} (nonneg : 0 ≤ B) :
    (∃ x y : ℚ, y^2=x^3+B) ↔ (∃ v z : ℚ, 0 ≤ v ∧ 0 ≤ z ∧ B=v^3+z^2) := by
  constructor
  · rintro ⟨x,y,pt⟩
    by_cases z : B=0
    · exact ⟨0,0,by norm_num,by norm_num,by simp [z]⟩
    · exact positive_rep (lt_of_le_of_ne nonneg (Ne.symm z)) x y pt
  · rintro ⟨v,z,_,_,eq⟩
    refine ⟨-v,z,?_⟩
    rw [eq]
    ring

end RationalSixThreeTwo

namespace RationalSixThreeTwo

theorem clear_one (q : ℚ) (qp : 0 ≤ q) {M : ℕ} (dvd : q.den∣M) :
    ∃ t : ℕ, (t : ℚ)=(M : ℚ)*q := by
  obtain ⟨k,rfl⟩ := dvd
  have den : (q.den : ℚ)≠0 := by exact_mod_cast q.den_ne_zero
  have rat : (q.num : ℚ)=(q.den : ℚ)*q := by
    have eq := (div_eq_iff den).mp q.num_div_den
    linarith
  have nn : 0 ≤ q.num := Rat.num_nonneg.mpr qp
  refine ⟨q.num.natAbs*k,?_⟩
  push_cast
  rw [Nat.cast_natAbs,abs_of_nonneg nn,rat]
  ring

theorem rational_to_natural {n : ℕ} {u v z : ℚ} (up : 0 ≤ u) (vp : 0 ≤ v) (zp : 0 ≤ z)
    (eq : (n : ℚ)=u^6+v^3+z^2) :
    ∃ m x y w : ℕ, 0 < m ∧ m^6*n=x^6+y^3+w^2 := by
  let m:=u.den*v.den*z.den
  have ud : u.den∣m := dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have vd : v.den∣m := dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have zd : z.den∣m := dvd_mul_left .. 
  obtain ⟨x,hx⟩ := clear_one u up ud
  obtain ⟨y,hy⟩ := clear_one v vp (vd.trans (dvd_pow_self m (by decide : 2≠0)))
  obtain ⟨w,hw⟩ := clear_one z zp (zd.trans (dvd_pow_self m (by decide : 3≠0)))
  refine ⟨m,x,y,w,?_,?_⟩
  · exact Nat.mul_pos (Nat.mul_pos u.den_pos v.den_pos) z.den_pos
  · have h : (m:ℚ)^6*(n:ℚ)=(x:ℚ)^6+(y:ℚ)^3+(w:ℚ)^2 := by
      rw [eq,hx,hy,hw]
      push_cast
      ring
    exact_mod_cast h

theorem natural_to_rational {n m x y z : ℕ} (mp : 0 < m) (eq : m^6*n=x^6+y^3+z^2) :
    ∃ u v w : ℚ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ (n:ℚ)=u^6+v^3+w^2 := by
  have m0 : (m:ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt mp)
  refine ⟨(x:ℚ)/m,(y:ℚ)/m^2,(z:ℚ)/m^3,by positivity,by positivity,by positivity,?_⟩
  have h : (m:ℚ)^6*(n:ℚ)=(x:ℚ)^6+(y:ℚ)^3+(z:ℚ)^2 := by exact_mod_cast eq
  field_simp
  linear_combination h

/-- The original natural-number problem at a given n is exactly affine
rational solvability of one of its nonnegative Mordell fibers. Both signs
of the affine X coordinate are allowed. -/
theorem fiber_criterion (n : ℕ) :
    (∃ m x y z : ℕ, 0 < m ∧ m^6*n=x^6+y^3+z^2) ↔
      ∃ u x y : ℚ, 0 ≤ u ∧ u^6 ≤ (n:ℚ) ∧ y^2=x^3+((n:ℚ)-u^6) := by
  constructor
  · rintro ⟨m,x,y,z,mp,eq⟩
    obtain ⟨u,v,w,up,vp,zp,h⟩:=natural_to_rational mp eq
    refine ⟨u,-v,w,up,by nlinarith [pow_nonneg vp 3,sq_nonneg w],?_⟩
    rw [h]
    ring
  · rintro ⟨u,x,y,up,lim,h⟩
    obtain ⟨v,w,vp,wp,eq⟩ := (signed_equivalence (sub_nonneg.mpr lim)).mp ⟨x,y,h⟩
    exact rational_to_natural up vp wp (by linarith)

/-- Every nonnegative shifted difference of a square and a cube with
nonnegative residual B is unconditionally covered, including signed
witnesses arbitrarily far into the positive-X branch. -/
theorem shifted_difference {n : ℕ} {u s t : ℚ} (up : 0 ≤ u) (nonneg : t^3 ≤ s^2)
    (eq : (n:ℚ)=u^6+s^2-t^3) :
    ∃ m x y z : ℕ, 0 < m ∧ m^6*n=x^6+y^3+z^2 := by
  exact (fiber_criterion n).mpr ⟨u,t,s,up,by linarith,by linarith⟩

end RationalSixThreeTwo

namespace RationalSixThreeTwo

/-- An integral identity for one elliptic-curve duplication. It produces a
fixed denominator from a signed square-minus-cube witness. -/
theorem one_step_identity (x B : ℤ) :
    (4*(x^3+B))^3*B =
    (x*(8*B-x^3))^3+(x^6+20*B*x^3-8*B^2)^2 := by ring

theorem bounded_certificate (x w B t : ℕ) (wpos : 0<w) (eq : w^2=x^3+B)
    (lim : x^3≤8*B) :
    ∃ p q : ℕ, 0<2*w ∧ (2*w)^6*(t^6+B)=((2*w)*t)^6+p^3+q^2 := by
  let Z := (x:ℤ)^6+20*(B:ℤ)*x^3-8*(B:ℤ)^2
  refine ⟨x*(8*B-x^3),Z.natAbs,by omega,?_⟩
  have heq : (w:ℤ)^2=(x:ℤ)^3+(B:ℤ) := by exact_mod_cast eq
  have hid:=one_step_identity (x:ℤ) (B:ℤ)
  rw [← heq] at hid
  have hz : ((Z.natAbs:ℕ):ℤ)^2=Z^2 := by rw [Int.natCast_natAbs,sq_abs]
  have h : ((2:ℤ)*w)^6*((t:ℤ)^6+B)=((2*w:ℤ)*t)^6+
        ((x:ℤ)*(8*B-x^3))^3+(Z.natAbs:ℤ)^2 := by
    rw [hz]
    dsimp [Z]
    linear_combination hid
  exact_mod_cast (show ((2*w)^6*(t^6+B):ℕ) = ((2*w)*t)^6+(x*(8*B-x^3))^3+Z.natAbs^2 from by
    zify [lim]
    simpa only [Int.natCast_natAbs] using h)

/-- Every square minus one (starting at four), with any added sixth
power, has a certificate of denominator exactly twice the square root. -/
theorem square_predecessors (w t : ℕ) (hw : 2≤w) :
    ∃ p q : ℕ, 0<2*w ∧ (2*w)^6*(t^6+(w^2-1))=((2*w)*t)^6+p^3+q^2 := by
  apply bounded_certificate 1 w (w^2-1) t (by omega)
  · have : 1 ≤ w^2 := by nlinarith
    omega
  · have : 2 ≤ w^2 := by nlinarith
    omega

theorem scale_sixth (s t : ℕ) (h : ∃ m x y z : ℕ, 0 < m ∧ m^6*s=x^6+y^3+z^2) :
    ∃ m x y z : ℕ, 0 < m ∧ m^6*(t^6*s)=x^6+y^3+z^2 := by
  obtain ⟨m,x,y,z,mp,eq⟩:=h
  refine ⟨m,t*x,t^2*y,t^3*z,mp,?_⟩
  calc m^6*(t^6*s) = t^6*(m^6*s) := by ring
       _ = _ := by rw [eq]; ring

end RationalSixThreeTwo

namespace RationalSixThreeTwo

/-- For a nonnegative rational target, multiplication by its denominator
to the sixth power gives a natural-number target. -/
theorem rational_target (r : ℚ) (hr : 0 ≤ r) :
    ∃ N D : ℕ, 0 < D ∧ (D:ℚ)^6*r=(N:ℚ) := by
  obtain ⟨a,eq⟩:= clear_one r hr (dvd_refl r.den)
  refine ⟨r.den^5*a,r.den,r.den_pos,?_⟩
  push_cast
  rw [eq]
  ring

theorem universal_rationals :
    (type_of% @OMA.S_oeis_a351221.main) ↔
      ∀ r : ℚ, 0 ≤ r → ∃ u v w : ℚ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ r=u^6+v^3+w^2 := by
  constructor
  · intro h r hr
    obtain ⟨N,D,dp,hN⟩:=rational_target r hr
    obtain ⟨m,x,y,z,mp,eq⟩:=h N
    obtain ⟨u,v,w,up,vp,wp,h'⟩:=natural_to_rational mp eq
    have dpos : 0 < (D:ℚ) := by exact_mod_cast dp
    refine ⟨u/D,v/D^2,w/D^3,by positivity,by positivity,by positivity,?_⟩
    have hs:=hN.trans h'
    field_simp
    linear_combination hs
  · intro h n
    obtain ⟨u,v,w,up,vp,wp,eq⟩ := h n (by positivity)
    exact rational_to_natural up vp wp eq

end RationalSixThreeTwo

namespace RationalSixThreeTwo

theorem from_integral_shift (n t : ℕ) (lim : (t:ℚ)^6 ≤ n)
    (pt : ∃ x y : ℚ, y^2=x^3+((n:ℚ)-t^6)) :
    ∃ m x y z : ℕ, 0 < m ∧ m^6*n=x^6+y^3+z^2 := by
  obtain ⟨x,y,h⟩:=pt
  exact (fiber_criterion n).mpr ⟨t,x,y,by positivity,lim,h⟩

/-- If an original representation exists where all admissible integral
shifts fail, its sixth root must be strictly positive and nonintegral. -/
theorem nonintegral_witness (n : ℕ)
    (none : ∀ t : ℕ, (t:ℚ)^6 ≤ n → ¬∃ x y : ℚ, y^2=x^3+((n:ℚ)-t^6))
    (h : ∃ m x y z : ℕ, 0 < m ∧ m^6*n=x^6+y^3+z^2) :
    ∃ u x y : ℚ, 0 < u ∧ (∀ t : ℕ, u ≠ t) ∧ u^6 ≤ n ∧ y^2=x^3+((n:ℚ)-u^6) := by
  obtain ⟨u,x,y,up,lim,pt⟩ := (fiber_criterion n).mp h
  have nonint (t : ℕ) : u ≠ t := by
    rintro rfl
    exact none t lim ⟨x,y,pt⟩
  refine ⟨u,x,y,lt_of_le_of_ne up ?_,nonint,lim,pt⟩
  simpa using (nonint 0).symm

end RationalSixThreeTwo

namespace OMA.R_oeis_a351221_R2
open RationalSixThreeTwo

/-- Cube-free twists. Only coefficients with no affine point for any
nonnegative integral shift need a genuinely fractional shift. -/
def H1 : Prop := ∀ n : ℕ, 1 < n →
  (∀ t : ℕ, 2 ≤ t → ¬t^3 ∣ n) →
  (∀ t : ℕ, (t:ℚ)^6 ≤ n → ¬∃ x y : ℚ, y^2=x^3+((n:ℚ)-t^6)) →
  ∃ u x y : ℚ, 0 < u ∧ (∀ t : ℕ, u ≠ t) ∧ u^6 ≤ n ∧ y^2=x^3+((n:ℚ)-u^6)

/-- Twists with a nontrivial cube factor. Sixth-power factors have been
completely removed by descent. -/
def H2 : Prop := ∀ n : ℕ, 1 < n →
  (∀ t : ℕ, 2 ≤ t → ¬t^6 ∣ n) → (∃ t : ℕ, 2 ≤ t ∧ t^3 ∣ n) →
  (∀ t : ℕ, (t:ℚ)^6 ≤ n → ¬∃ x y : ℚ, y^2=x^3+((n:ℚ)-t^6)) →
  ∃ u x y : ℚ, 0 < u ∧ (∀ t : ℕ, u ≠ t) ∧ u^6 ≤ n ∧ y^2=x^3+((n:ℚ)-u^6)

theorem necessary (h : type_of% @OMA.S_oeis_a351221.main) : H1 ∧ H2 := by
  exact ⟨fun n _ _ none => nonintegral_witness n none (h n),
    fun n _ _ _ none => nonintegral_witness n none (h n)⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351221.main := by
  intro cfree cdiv n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 1
    · interval_cases n
      · exact ⟨1,0,0,0,by decide,by decide⟩
      · exact ⟨1,1,0,0,by decide,by decide⟩
    by_cases div6 : ∃ t : ℕ, 2 ≤ t ∧ t^6 ∣ n
    · obtain ⟨t,ht,s,eq⟩ := div6
      have hs : 0 < s := by
        by_contra! bad
        have : s=0 := by omega
        simp [this] at eq
        omega
      have ht' : 1 < t^6 := by
        have := Nat.pow_le_pow_left ht 6
        norm_num at this
        omega
      have less : s < n := by
        rw [eq]
        simpa only [one_mul] using (Nat.mul_lt_mul_of_pos_right ht' hs)
      rw [eq]
      exact scale_sixth s t (ih s less)
    have free6 (t : ℕ) (ht : 2 ≤ t) : ¬t^6 ∣ n := fun h => div6 ⟨t,ht,h⟩
    by_cases pt : ∃ t : ℕ, (t:ℚ)^6 ≤ n ∧ ∃ x y : ℚ, y^2=x^3+((n:ℚ)-t^6)
    · obtain ⟨t,lim,h⟩ := pt
      exact from_integral_shift n t lim h
    have none (t : ℕ) (lim : (t:ℚ)^6 ≤ n) : ¬∃ x y : ℚ, y^2=x^3+((n:ℚ)-t^6) :=
      fun pt' => pt ⟨t,lim,pt'⟩
    have hfrac : ∃ u x y : ℚ, 0 < u ∧ (∀ t : ℕ, u ≠ t) ∧ u^6 ≤ n ∧ y^2=x^3+((n:ℚ)-u^6) := by
      by_cases div3 : ∃ t : ℕ, 2 ≤ t ∧ t^3 ∣ n
      · exact cdiv n (by omega) free6 div3 none
      · exact cfree n (by omega) (fun t ht h => div3 ⟨t,ht,h⟩) none
    obtain ⟨u,x,y,up,_,lim,h⟩:=hfrac
    exact (fiber_criterion n).mpr ⟨u,x,y,up.le,lim,h⟩

end OMA.R_oeis_a351221_R2
