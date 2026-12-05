import OMAStatements.S_oeis_a058265

/-! Peter Bala's product formula, deduced from two classical identities for
the nome. The degree eleven equation is Schröter's, rediscovered by Ramanujan,
as recorded by Berndt et al. in (29.10) of *Ramanujan's forty identities*.
The conjugate-nome identity follows from Jacobi's products, quartic identity,
and imaginary transformation. -/

namespace OMA.R_oeis_a058265_R1

open OMA.S_oeis_a058265

/-- Jacobi's complementary-parameter identity in terms of the two odd products. -/
def H1 : Prop := ∀ t : ℝ, 0 < t →
  let a := A (Real.exp (-(Real.pi*t)))
  let b := A (Real.exp (-(Real.pi/t)))
  a^8 + b^8 = a^8*b^8

/-- Schröter's degree-eleven modular equation at arbitrary positive real nome.
The positive fourth roots are the two products of complementary parameters. -/
def H2 : Prop := ∀ q : ℝ, 0 < q → q < 1 →
  let a := A q
  let b := A (q^11)
  ∀ c d : ℝ, 0 < c → 0 < d →
    c^4*a^8*b^8 = (a^8-1)*(b^8-1) → d^4*a^8*b^8 = 1 →
    (1-c-d)^3 = 16*c*d

/-- The defining product converges to a real number strictly greater than one. -/
theorem product_gt_one {q : ℝ} (hq : 0 < q) (h1 : q < 1) : 1 < A q := by
  let y (n : ℕ) := q^(2*n+1)
  have hy (n : ℕ) : 0 < y n := pow_pos hq _
  have yl (n : ℕ) : y n ≤ q := by
    simpa [y] using (pow_le_pow_of_le_one hq.le h1.le (show 1 ≤ 2*n+1 by omega))
  have yd (n : ℕ) : 0 < 1-y n := by have := yl n; linarith
  have bound (n : ℕ) : 2*y n/(1-y n) ≤ (2/(1-q))*q^n := by
    have yn : y n ≤ q^n := pow_le_pow_of_le_one hq.le h1.le (by omega : n ≤ 2*n+1)
    calc
      _ ≤ 2*y n/(1-q) := div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith [yl n])
      _ ≤ 2*q^n/(1-q) := by gcongr
      _ = _ := by ring
  have sum : Summable (fun n : ℕ => 2*y n/(1-y n)) :=
    Summable.of_nonneg_of_le (fun n => by exact div_nonneg (by positivity) (yd n).le) bound
      ((summable_geometric_of_lt_one hq.le h1).mul_left (2/(1-q)))
  let f (n : ℕ) := (1+y n)/(1-y n)
  have feq (n : ℕ) : 1+2*y n/(1-y n) = f n := by
    dsimp [f]
    field_simp [(yd n).ne']
    <;> ring
  have logs : Summable (fun n => Real.log (f n)) :=
    (Real.summable_log_one_add_of_summable sum).congr (fun n => congrArg Real.log (feq n))
  have fl (n : ℕ) : 1 < f n := by
    apply (lt_div_iff₀ (yd n)).mpr
    linarith [hy n]
  have hp := Real.hasProd_of_hasSum_log (fun n => zero_lt_one.trans (fl n)) logs.hasSum
  change 1 < ∏' n : ℕ, f n
  rw [hp.tprod_eq]
  exact Real.one_lt_exp_iff.mpr (logs.tsum_pos (fun n => (Real.log_pos (fl n)).le) 0 (Real.log_pos (fl 0)))

private theorem above_one {t : ℝ} (h : t^3-t^2-t-1=0) : 1 < t := by
  by_contra! ht
  by_cases hn : t < 0
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg hn.le (sq_nonneg t), sq_nonneg (t+1/2)]
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (sub_nonpos.mpr ht)]

private theorem same_root {x t : ℝ} (hx : x^3-x^2-x-1=0) (ht : t^3-t^2-t-1=0) : t=x := by
  have x1 := above_one hx
  have t1 := above_one ht
  have pos : 0 < t^2+t*x+x^2-t-x-1 := by
    nlinarith [mul_pos (sub_pos.mpr t1) (by linarith : 0<t),
      mul_pos (sub_pos.mpr x1) (by linarith : 0<x),
      mul_pos (sub_pos.mpr t1) (by linarith : 0<x)]
  have z : (t-x)*(t^2+t*x+x^2-t-x-1)=0 := by linear_combination ht-hx
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right pos.ne')

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a058265.main := by
  intro h₁ h₂ t ht
  let q := Real.exp (-(Real.pi/Real.sqrt 11))
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 11)
  have rt : 0 < Real.sqrt 11 := by positivity
  have nomes : q^11 = Real.exp (-(Real.pi*Real.sqrt 11)) := by
    unfold q
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
    norm_num [sq]
  let a := A q
  let b := A (q^11)
  have ap : 0 < a := zero_lt_one.trans (product_gt_one hq hq1)
  have bp : 0 < b := zero_lt_one.trans (product_gt_one (pow_pos hq _) (pow_lt_one₀ hq.le hq1 (by decide)))
  have comp : b^8+a^8=b^8*a^8 := by
    simpa only [b,a,nomes,q] using h₁ (Real.sqrt 11) rt
  let u := 1/(a*b)^2
  have up : 0 < u := by dsimp [u]; positivity
  have d : u^4*a^8*b^8=1 := by dsimp [u]; field_simp <;> ring
  have c : u^4*a^8*b^8=(a^8-1)*(b^8-1) := by linear_combination d+comp
  have modEq := h₂ q hq hq1 u u up up c d
  let x := a*b/Real.sqrt 2
  have xp : 0 < x := by dsimp [x]; positivity
  have scale : 2*u*x^2=1 := by
    dsimp [u,x]
    have e := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    field_simp
    nlinarith
  have uval : u = 1/(2*x^2) := by apply (eq_div_iff (by positivity)).mpr; linarith
  rw [uval] at modEq
  field_simp at modEq
  have eq : (x^3-x^2-x-1)*(x^3+x^2-x+1)=0 := by
    linear_combination modEq / 8
  have other : 0 < x^3+x^2-x+1 := by nlinarith [pow_pos xp 3, sq_nonneg (x-1/2)]
  have out := same_root ((mul_eq_zero.mp eq).resolve_right other.ne') ht
  simpa only [x,a,b,nomes,q,mul_comm] using out

end OMA.R_oeis_a058265_R1
