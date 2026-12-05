import OMAStatements.S_oeis_a243366

-- Credit: @minimumnz
/-
DONE: Exact bivariate algebraic equation for T(n,k), including overlapping occurrences. Let x mark up-steps (semilength), u mark occurrences, v=u-1, and E=sum T(n,k)x^n u^k. Expand u^m=(1+v)^m by choosing any subset of the m occurrences. The marked occurrences split uniquely into maximal chains of intersecting intervals in order of start, with ordinary letters elsewhere. The pattern UDUUDU has precisely two proper nonempty borders, U and UDU. Its first marked copy contains four up-steps and has final height 2. Each subsequent overlapping copy appends UDU or DUUDU, adding two or three up-steps and increasing the height by one. The cluster may have additional unmarked occurrences; these require no choices. Every cluster stays above its initial height, since each appended suffix dips at most one and the initial copy ends at height 2. Thus compressing each cluster to one colored positive jump preserves the Dyck constraint in both directions. For a jump of height h, the unique first-return decomposition consists of h down-steps separated and followed by h+1 excursions. This gives E=1+x E^2+v x^4 E^3/(1-v(x^2+x^3)E). Equivalently P(x,u,E)=0 for P=v*x^3*y^3-(x+v*x^2*(1+x))*y^2+(1+v*x^2*(1+x))*y-1. The equation specifies the constant term and recursively determines every row. Independently checked it against all 10002 published values through row 200 from the OEIS b-file.

DONE: Written proof of the full fixed-column conjecture and closed form of all its constants. At u=0 the y-discriminant of the preceding cubic P equals -x^2*(1+x^2)*Q(x), Q=3x^8+8x^7+5x^6+2x^5+5x^4-12x^3+10x^2+2x-1. The disk |x|<0.30 contains exactly one root r of Q, with 0.257588<r<0.257589 by sign change. To verify uniqueness, square the roots twice through Q1(z^2)=Q(z)Q(-z), Q2(z^2)=Q1(z)Q1(-z). The ascending coefficients of Q2 are [1,-300,16338,47766,59911,-84326,23223,-742,81]. At R=(3/10)^4, 300R exceeds the sum of the absolute values of all its other monomials. By Rouche Q2 has exactly one root within R, counted with multiplicity. Squaring preserves the count under the corresponding change in disk radius, since this transformation takes the root multiset to its squared multiset. These polynomial identities and the domination inequality are also checked in Lean.
For positive x up to r, the cubic at u=0 has negative cubic and quadratic coefficients, positive linear coefficient and constant -1. It is strictly concave for nonnegative y. For small x its two positive roots enclose its positive maximum, and the series root near y=1 is the smaller. The other critical point is negative, has value below -1 since P increases from that minimum to 0 in the y-coordinate (where its value is -1), and cannot be a double root. The leading coefficient never vanishes on (0,r]. Thus the two positive roots meet at a double root tau at r. No other singularity occurs in the disk |x|<0.30 except r: away from 0,r the leading coefficient and discriminant are nonzero, so continuation on the slit disk follows; the selected branch is regular at the origin. By evaluating P_y at y=2.02 and 2.04 on the rational interval for r, 2.02<tau<2.04. On this box P_x<0, P_yy<0, P_u<0, as follows directly from the displayed cubic (for the last sign use P_u=x^2*y*(x*y^2-x*y+x-y+1)). The implicit function theorem at P=P_y=0 gives analytic r(u),tau(u) and r'(0)=-P_u/P_x<0. Put B=sqrt(2*r*P_x/P_yy) and beta=P_u/(r*P_x)>0, derivatives evaluated at (r,0,tau). The two merging branches have a convergent local representation H(x,u) plus or minus J(x,u)*sqrt(1-x/r(u)), with analytic H,J and J(r,0)=B; take the minus sign by the ordering of the two positive roots for x<r. This representation follows by factoring off the third simple root, then applying the quadratic formula. Its discriminant has a simple zero transverse to x since P_x and P_yy are nonzero. Each fixed u-coefficient continues across all points of |x|=r other than r by implicit differentiation.
Writing t=1-x/r, the most singular term after extraction of u^k is -B*binom(1/2,k)*(-beta)^k*t^(1/2-k); all remaining nonanalytic terms have exponents at least 3/2-k. Indeed each use of a positive power of u in the moving square root lowers the t exponent by at most one, and the leading power requires k linear shifts of r. Transfer in a dented disk and the gamma recurrence give
T(n,k) ~ [B/(2*sqrt(pi))]*[beta^k/k!]*r^(-n)*n^(k-3/2), for every fixed k>=0.
Thus d=1/r is the specified positive octic root and c(k)=B*beta^k/(2*sqrt(pi)*k!), not merely a positive unspecified constant. Numerically B=1.99091984 and beta=0.02844656.
-/
namespace OMA.R_oeis_a243366_R1
open OMA.S_oeis_a243366 PowerSeries Filter
open scoped Topology

/-- First-return decomposition after marking all clusters of overlapping occurrences. -/
def H1 : Prop :=
  let Y := PowerSeries.mk (fun n : ℕ => PowerSeries.mk (fun k : ℕ => (T n k : ℚ)))
  let v := (C (X-1 : PowerSeries ℚ) : PowerSeries (PowerSeries ℚ))
  (Y-1-X*Y^2)*(1-v*(X^2+X^3)*Y)=v*X^4*Y^3

/-- Fixed-column transfer for the cubic germ, with the same two constants for all columns. -/
def H2 : Prop := ∀ Y : PowerSeries (PowerSeries ℚ),
  (let v := (C (X-1 : PowerSeries ℚ) : PowerSeries (PowerSeries ℚ)); v*X^3*Y^3-(X+v*(X^2+X^3))*Y^2+(1+v*(X^2+X^3))*Y-1=0) →
  ∀ d : ℝ, 3.88215 ≤ d → d ≤ 3.88217 → d^8-2*d^7-10*d^6+12*d^5-5*d^4-2*d^3-5*d^2-8*d-3=0 →
  ∃ A b : ℝ, 0<A ∧ 0<b ∧ ∀ k : ℕ, Tendsto
    (fun n : ℕ => ((coeff k (coeff n Y) : ℚ):ℝ) /
      ((A*b^k/k.factorial)*d^n*(n:ℝ)^((k:ℝ)-3/2))) atTop (𝓝 1)

/-- The two admissible proper overlaps are exactly U and UDU. -/
lemma pattern_borders :
    let p := [true,false,true,true,false,true]
    ((List.range 5).map (·+1)).filter (fun b => p.take b == p.drop (6-b)) = [1,3] := by
  decide

/-- The cubic has at most one formal germ at the origin over an integral domain. -/
lemma cubic_unique {R : Type*} [CommRing R] [IsDomain R] (v Y Z : PowerSeries R)
    (hy : v*X^3*Y^3-(X+v*(X^2+X^3))*Y^2+(1+v*(X^2+X^3))*Y-1=0)
    (hz : v*X^3*Z^3-(X+v*(X^2+X^3))*Z^2+(1+v*(X^2+X^3))*Z-1=0) : Y=Z := by
  let L := v*X^2*(Y^2+Y*Z+Z^2)-(1+v*(X+X^2))*(Y+Z)+v*(X+X^2)
  have h : (Y-Z)*(1+X*L)=0 := by dsimp [L]; linear_combination hy-hz
  rcases mul_eq_zero.mp h with h | h
  · exact sub_eq_zero.mp h
  · have bad := congrArg (constantCoeff (R:=R)) h
    simp at bad

/-- The elementary cubic discriminant specializes to the reciprocal octic. -/
lemma discrim_identity (x : ℂ) :
    let a := -x^3
    let b := -x+x^2*(1+x)
    let c := 1-x^2*(1+x)
    b^2*c^2-4*a*c^3+4*b^3-27*a^2-18*a*b*c=
      -x^2*(1+x^2)*(3*x^8+8*x^7+5*x^6+2*x^5+5*x^4-12*x^3+10*x^2+2*x-1) := by dsimp; ring

/-- Two exact root-squaring steps, followed by the strict linear-term bound on the circle. -/
lemma root_squaring :
    let f := fun x : ℂ => 3*x^8+8*x^7+5*x^6+2*x^5+5*x^4-12*x^3+10*x^2+2*x-1
    let g := fun z : ℂ => 1-24*z+138*z^2-62*z^3+135*z^4+298*z^5+23*z^6-34*z^7+9*z^8
    let h := fun z : ℂ => 1-300*z+16338*z^2+47766*z^3+59911*z^4-84326*z^5+23223*z^6-742*z^7+81*z^8
    (∀ z, f z*f (-z)=g (z^2)) ∧ (∀ z, g z*g (-z)=h (z^2)) ∧
    (let R : ℝ := (3/10)^4
     1+16338*R^2+47766*R^3+59911*R^4+84326*R^5+23223*R^6+742*R^7+81*R^8<300*R) := by
  dsimp
  exact ⟨fun z => by ring, fun z => by ring, by norm_num⟩

/-- The Lipschitz bound for powers on a closed complex disk. -/
lemma disk_power {z w : ℂ} {R : ℝ} (hz : ‖z‖≤R) (hw : ‖w‖≤R) (n : ℕ) :
    ‖z^(n+1)-w^(n+1)‖ ≤ (n+1:ℝ)*R^n*‖z-w‖ := by
  have hR : 0≤R := (norm_nonneg _).trans hz
  induction n with
  | zero => simp
  | succ n ih =>
    calc ‖z^(n+1+1)-w^(n+1+1)‖
        = ‖z*(z^(n+1)-w^(n+1))+w^(n+1)*(z-w)‖ := by congr 1; ring
      _ ≤ ‖z‖*‖z^(n+1)-w^(n+1)‖+‖w‖^(n+1)*‖z-w‖ := by
        simpa [norm_mul,norm_pow] using norm_add_le (z*(z^(n+1)-w^(n+1))) (w^(n+1)*(z-w))
      _ ≤ R*((n+1:ℝ)*R^n*‖z-w‖)+R^(n+1)*‖z-w‖ := by gcongr
      _ = _ := by rw [pow_succ]; push_cast; ring

/-- A finite polynomial with dominant linear derivative cannot take a value twice in the disk. -/
lemma disk_injective {R c : ℝ} (a : ℕ → ℂ) (m : ℕ)
    (small : (∑ j ∈ Finset.range m, ‖a j‖*((j+2:ℕ):ℝ)*R^(j+1)) < c)
    (z w : ℂ) (hz : ‖z‖≤R) (hw : ‖w‖≤R)
    (h : (c:ℂ)*(z-w)=∑ j ∈ Finset.range m, a j*(z^(j+2)-w^(j+2))) : z=w := by
  by_contra ne
  have hp : 0<‖z-w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have hc : 0≤c := by
    have hn : 0≤R := (norm_nonneg _).trans hz
    exact (Finset.sum_nonneg (fun _ _ => by positivity)).trans small.le
  have bnd : c*‖z-w‖ ≤ (∑ j ∈ Finset.range m, ‖a j‖*((j+2:ℕ):ℝ)*R^(j+1))*‖z-w‖ := by
    calc c*‖z-w‖ = ‖(c:ℂ)*(z-w)‖ := by simp [abs_of_nonneg hc]
         _ ≤ ∑ j ∈ Finset.range m, ‖a j*(z^(j+2)-w^(j+2))‖ := by rw [h]; exact norm_sum_le _ _
         _ ≤ _ := by
           rw [Finset.sum_mul]
           apply Finset.sum_le_sum
           intro j hj
           rw [norm_mul,mul_assoc,mul_assoc]
           have t := disk_power hz hw (j+1)
           push_cast at *
           rw [show (j:ℝ)+1+1=(j:ℝ)+2 by ring] at t
           simpa [mul_assoc] using mul_le_mul_of_nonneg_left t (norm_nonneg (a j))
  exact (not_lt_of_ge bnd) (mul_lt_mul_of_pos_right small hp)

/-- The positive octic root is the only complex root of modulus at most 0.30. -/
lemma only_dominant_root (r : ℝ) (hr : 0<r) (hr' : r≤0.30)
    (root : 3*r^8+8*r^7+5*r^6+2*r^5+5*r^4-12*r^3+10*r^2+2*r-1=0) (x : ℂ) (hx : ‖x‖≤0.30) (qx : 3*x^8+8*x^7+5*x^6+2*x^5+5*x^4-12*x^3+10*x^2+2*x-1=0) : x=(r:ℂ) := by
  let f := fun z : ℂ => 3*z^8+8*z^7+5*z^6+2*z^5+5*z^4-12*z^3+10*z^2+2*z-1
  let g := fun z : ℂ => 1-24*z+138*z^2-62*z^3+135*z^4+298*z^5+23*z^6-34*z^7+9*z^8
  let h := fun z : ℂ => 1-300*z+16338*z^2+47766*z^3+59911*z^4-84326*z^5+23223*z^6-742*z^7+81*z^8
  let a : ℕ → ℂ := fun j => [16338,47766,59911,-84326,23223,-742,81].getD j 0
  have first : ∀ z, f z*f (-z)=g (z^2) := root_squaring.1
  have second : ∀ z, g z*g (-z)=h (z^2) := root_squaring.2.1
  have fr : f (r:ℂ)=0 := by dsimp [f]; exact_mod_cast root
  have gx : g (x^2)=0 := by rw [←first]; change f x=0 at qx; rw [qx,zero_mul]
  have gr : g ((r:ℂ)^2)=0 := by rw [←first,fr,zero_mul]
  have power_eq : (x^2)^2=((r:ℂ)^2)^2 := by
    apply disk_injective (a:=a) (m:=7) (c:=300) (R:=(3/10)^4)
    · norm_num [a,Finset.sum_range_succ,List.getD,Complex.norm_natCast]
    · rw [norm_pow,norm_pow,←pow_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (by linarith : ‖x‖≤3/10) 4
    · rw [norm_pow,norm_pow,←pow_mul]; simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
      exact pow_le_pow_left₀ hr.le (by linarith : r≤3/10) 4
    · have u : h ((x^2)^2)=0 := by rw [←second,gx,zero_mul]
      have v : h (((r:ℂ)^2)^2)=0 := by rw [←second,gr,zero_mul]
      dsimp [h] at u v
      norm_num [a,Finset.sum_range_succ,List.getD]
      linear_combination v-u
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp power_eq with t | t
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp t with t | t
    · exact t
    · exfalso
      have minus : f (-(r:ℂ))=0 := by rw [←t]; exact qx
      dsimp [f] at minus
      have m : 3*(-r)^8+8*(-r)^7+5*(-r)^6+2*(-r)^5+5*(-r)^4-12*(-r)^3+10*(-r)^2+2*(-r)-1=0 := by exact_mod_cast minus
      have pos : 0 < 4*r*(4*r^6+r^4+(1-6*r^2)) := by
        have hr2 : r^2≤(0.30:ℝ)^2 := by gcongr
        have : 0<1-6*r^2 := by nlinarith
        positivity
      nlinarith [root,m]
  · exfalso
    rw [t] at gx
    dsimp [g] at gx
    have m : 1-24*(-(r^2))+138*(-(r^2))^2-62*(-(r^2))^3+135*(-(r^2))^4+298*(-(r^2))^5+23*(-(r^2))^6-34*(-(r^2))^7+9*(-(r^2))^8=0 := by exact_mod_cast gx
    have strong : 0<135-298*r^2 := by
      have : r^2≤(0.30:ℝ)^2 := by gcongr
      nlinarith
    have pos : 0<1+24*r^2+138*r^4+62*r^6+r^8*(135-298*r^2)+23*r^12+34*r^14+9*r^16 := by positivity
    nlinarith [m]

lemma growth_root : ∃ d : ℝ, 3.88215≤d ∧ d≤3.88217 ∧ d^8-2*d^7-10*d^6+12*d^5-5*d^4-2*d^3-5*d^2-8*d-3=0 := by
  let f := fun d : ℝ => d^8-2*d^7-10*d^6+12*d^5-5*d^4-2*d^3-5*d^2-8*d-3
  have h : Continuous f := by dsimp [f]; fun_prop
  obtain ⟨d,hd,he⟩ := intermediate_value_Icc (f:=f) (by norm_num : (3.88215:ℝ) ≤ 3.88217)
    h.continuousOn (show (0:ℝ) ∈ Set.Icc (f 3.88215) (f 3.88217) by
      constructor <;> norm_num [f])
  exact ⟨d,hd.1,hd.2,he⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a243366.main := by
  intro marked transfer
  let Y := PowerSeries.mk (fun n : ℕ => PowerSeries.mk (fun k : ℕ => (T n k : ℚ)))
  let v := (C (X-1 : PowerSeries ℚ) : PowerSeries (PowerSeries ℚ))
  change (Y-1-X*Y^2)*(1-v*(X^2+X^3)*Y)=v*X^4*Y^3 at marked
  have cubic : v*X^3*Y^3-(X+v*(X^2+X^3))*Y^2+(1+v*(X^2+X^3))*Y-1=0 := by linear_combination marked
  obtain ⟨d,lo,hi,root⟩ := growth_root
  obtain ⟨A,b,hA,hb,hlim⟩ := transfer Y cubic d lo hi root
  refine ⟨d,by linarith,by linarith,root,?_⟩
  intro k
  refine ⟨A*b^k/k.factorial,by positivity,?_⟩
  simpa only [Y,coeff_mk,Rat.cast_natCast] using hlim k

end OMA.R_oeis_a243366_R1
