import OMAStatements.S_oeis_a115136
noncomputable section
open OMA.S_oeis_a115136 PowerSeries Finset
abbrev S := PowerSeries ℚ
theorem cat_eq : cat = 1+2*X*cat^2 := by
  have h := congrArg (rescale (2:ℚ)) (congrArg (PowerSeries.map (Nat.castRingHom ℚ))
    (catalanSeries_sq_mul_X_add_one))
  simp only [map_add,map_one,map_mul,map_pow,map_X,rescale_X,map_ofNat] at h
  change cat^2 * (2*X)+1 = cat at h
  linear_combination -h

lemma cat0 : constantCoeff cat = 1 := by
  have e := congrArg (constantCoeff (R:=ℚ)) cat_eq
  simpa only [map_add,map_one,map_mul,constantCoeff_X,mul_zero,zero_mul,add_zero] using e

def D (j : ℕ) : S :=
  (1+2*(cat-1)*(2*cat)^j)*(1+X)⁻¹
theorem d_eq (j : ℕ) : D j*(1+X) = 1+2*(cat-1)*(2*cat)^j := by
  rw [D,mul_assoc,PowerSeries.inv_mul_cancel _ (by simp),mul_one]
theorem D0 : D 0=diagonal := by
  rw [D,diagonal]; ring
theorem drec (j : ℕ) : D (j+1) = D (j+2)*X+2*D j-1 := by
  have h : (D (j+1)-(D (j+2)*X+2*D j-1))*(1+X)=0 := by
    linear_combination d_eq (j+1) - X*d_eq (j+2) - 2*d_eq j
      + (4*(cat-1)*(2*cat)^j)*cat_eq
  have hn : (1+X:S)≠0 := by intro e; have c := congrArg (constantCoeff (R:=ℚ)) e; simp at c
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hn)

theorem entry (j k : ℕ) : t j k=coeff k (D j) := by
  match j,k with
  | 0,k => rw [D0,t]
  | j+1,0 =>
    rw [t,coeff_zero_eq_constantCoeff_apply,D]
    simp [cat0,constantCoeff_inv,map_ofNat]
  | j+1,k+1 =>
    rw [t,entry (j+2) k,entry j (k+1),drec j,map_sub,map_add,coeff_succ_mul_X,
      coeff_one,if_neg (by omega : k+1≠0),sub_zero]
    rw [←map_ofNat (C (R:=ℚ)) 2,coeff_C_mul]
termination_by (k,j)

theorem left (n : ℕ) : t n 0=1 := by
  rw [entry,coeff_zero_eq_constantCoeff_apply,D]
  simp [cat0,constantCoeff_inv,map_ofNat]

theorem telescope (n m : ℕ) (hm : m≤n) :
    2*∑ k ∈ range (m+1),t (n-k) k = t (n+1-m) m+1 := by
  induction m with
  | zero => norm_num [left]
  | succ m ih =>
    rw [sum_range_succ,mul_add,ih (by omega)]
    have e := t.eq_3 (n-(m+1)) m
    rw [show n+1-(m+1)=n-(m+1)+1 by omega,e,show n-(m+1)+2=n+1-m by omega]
    ring

def F : S := mk a
def ones : S := mk fun _ => 1
theorem geq : ones*(1-X)=1 := by
  ext n
  rw [mul_sub,mul_one,map_sub]
  cases n <;> simp [ones,coeff_one]
theorem sum_eq : F+F=D 1+ones := by
  ext n
  have h := telescope n n (le_refl _)
  rw [show n+1-n=1 by omega,entry] at h
  simp only [map_add,F,ones,coeff_mk]
  change a n+a n=_
  unfold a
  linarith

def d (x : S) := x*(1-x^2)
def b (x : S) := (1-2*x)*(1-x)
def g (x : S) := 2*x-1
def p (x : S) := (x-1)^2*(x+1)*(2*x-1)*(8*x-1)
def q (x : S) := (x-1)^2*(24*x^3-16*x^2-11*x+2)
def r (x : S) := 20*x^3-12*x^2-3*x+2

theorem generating : d X*F=b X*cat+g X := by
  have H : 2*((1-X^2)*F-(1+2*(1-X)*(cat-1)*cat))=0 := by
    linear_combination (1-X^2)*sum_eq + (1-X)*d_eq 1 + (1+X)*geq
  have h2 : (2:S)≠0 := by
    intro z; have c := congrArg (constantCoeff (R:=ℚ)) z; norm_num [map_ofNat] at c
  have eq := (mul_eq_zero.mp H).resolve_left h2
  dsimp only [d,b,g]
  linear_combination X*eq+(X-1)*cat_eq

theorem dN (n : ℕ) : derivative ℚ (n:S)=0 := by
  rw [←map_natCast (C (R:=ℚ)) n,derivative_C]

theorem ode : X*p X*derivative ℚ F+q X*F=r X := by
  have diff := congrArg (derivative ℚ) cat_eq
  have d2 : derivative ℚ (2:S)=0 := dN 2
  simp only [map_add,Derivation.leibniz,derivative_X,derivative_one,derivative_pow,smul_eq_mul,d2] at diff
  norm_num at diff
  have co : X*(1-8*X)*derivative ℚ cat+(1-4*X)*cat=1 := by
    linear_combination X*(1-4*X*cat)*diff+(4*cat*X+8*derivative ℚ cat*X^2+1)*cat_eq
  have df := congrArg (derivative ℚ) generating
  simp only [d,b,g,map_add,map_sub,Derivation.leibniz,derivative_X,derivative_one,derivative_pow,
    smul_eq_mul,d2] at df
  norm_num at df
  have H : X*(X*p X*derivative ℚ F+q X*F-r X)=0 := by
    linear_combination (norm := (dsimp only [p,q,r,d,b,g];ring))
      (-X*(X-1)*(2*X-1)*(8*X-1))*df + (X-1)^2*(2*X-1)^2*co +
        (24*X^3-14*X^2-4*X+1)*generating
  exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left X_ne_zero)

def theta : S := derivative ℚ F*X
lemma euler_coeff (n : ℕ) : coeff n theta=(n:ℚ)*a n := by
  change coeff n (derivative ℚ F*X)=_
  rw [←pow_one (X:S),coeff_mul_X_pow']
  cases n with
  | zero => simp
  | succ n => simp [coeff_derivative,F,mul_comm]

def part (j : ℕ) (s b : ℚ) := (C s*theta+C b*F)*X^j
lemma part_coeff (n j : ℕ) (s b : ℚ) (hj : j≤n) :
    coeff n (part j s b)=(s*((n:ℚ)-j)+b)*a (n-j) := by
  rw [part,coeff_mul_X_pow',if_pos hj,map_add,coeff_C_mul,coeff_C_mul,euler_coeff,F,coeff_mk,
    Nat.cast_sub hj]; ring

lemma coeff_r (n : ℕ) (hn : 5≤n) : coeff n (r X)=0 := by
  have e : r X=C (20:ℚ)*X^3-C (12:ℚ)*X^2-C (3:ℚ)*X^1+C (2:ℚ)*X^0 := by
    simp only [r,map_ofNat,pow_one,pow_zero,mul_one]
  rw [e]
  simp (disch:=omega) only [map_add,map_sub,coeff_C_mul_X_pow,if_neg,zero_sub,add_zero,sub_zero]

theorem result : Statement := by
  intro n hn
  have h : part 0 1 2+part 1 (-11) (-15)+part 2 25 8+part 3 (-5) 45+
      part 4 (-26) (-64)+part 5 16 24=r X := by
    dsimp only [part,theta]
    simp only [map_neg,map_ofNat,map_one]; linear_combination (norm := (dsimp only [p,q];ring)) ode
  have v := congrArg (coeff n) h
  simp only [map_add,coeff_r n hn] at v
  simp (disch:=omega) only [part_coeff] at v
  norm_num at v
  linear_combination v


theorem OMA.solution : type_of% @OMA.S_oeis_a115136.main := result
