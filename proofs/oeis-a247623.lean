import OMAStatements.S_oeis_a247623
namespace Schroeder
open OMA.S_oeis_a247623 PowerSeries Finset
private abbrev S := PowerSeries ℚ
private def count (n h : ℕ) : ℚ := (paths n h).card

private lemma distinct_tags (s t : Step) (hs : s≠t) (A B : Finset (List Step)) :
    Disjoint (A.map (prepend s)) (B.map (prepend t)) := by
  apply disjoint_left.mpr; intro w ha hb
  obtain ⟨a,_,rfl⟩ := mem_map.mp ha
  obtain ⟨b,_,H⟩ := mem_map.mp hb
  exact hs (List.cons.inj H).1.symm

private lemma count0 (h : ℕ) : count 0 h=if h=0 then 1 else 0 := by
  simp only [count,paths]; split <;> simp

private lemma ground (n : ℕ) : count (n+1) 0=count n 1 := by
  simp only [count,paths,card_map]

private lemma above0 (h : ℕ) : count 1 (h+1)=count 0 h+count 0 (h+2) := by
  change ((paths (0+1) (h+1)).card:ℚ)=_
  rw [paths]; simp only [union_empty,card_union_of_disjoint (distinct_tags .up .down (by decide) (paths 0 h) (paths 0 (h+2))),
    card_map,count,Nat.cast_add]

private lemma above (n h : ℕ) : count (n+2) (h+1)=count (n+1) h+count (n+1) (h+2)+count n (h+1) := by
  change ((paths ((n+1)+1) (h+1)).card:ℚ)=_
  rw [paths]
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨distinct_tags _ _ (by decide) _ _,distinct_tags _ _ (by decide) _ _⟩),
    card_union_of_disjoint (distinct_tags _ _ (by decide) _ _)]
  simp [count]

private def ce : ℕ → ℚ
  | 0 => 1
  | 1 => 0
  | n+2 => ce n+∑ i : Fin (n+1), ce i*ce (n-i)
termination_by n => n
decreasing_by all_goals omega

private noncomputable def E : S := mk ce
private noncomputable def Z : S := X*E
private noncomputable def K : S := (1-X*Z)⁻¹
private noncomputable def F : S := K*(1-Z)⁻¹
private noncomputable def W (h : ℕ) : S := K*Z^h

private lemma square_eq : E=1+(E+E*E)*X^2 := by
  ext n; rw [map_add,coeff_mul_X_pow']
  cases n with
  | zero => norm_num [E,ce,coeff_one]
  | succ n =>
    cases n with
    | zero => norm_num [E,ce,coeff_one]
    | succ n =>
      simp only [coeff_one,if_neg (by omega : n+2≠0),if_pos (by omega : 2≤n+2),
        show n+2-2=n by omega,zero_add,map_add,coeff_mul,E,coeff_mk]
      rw [ce,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Fin.sum_univ_eq_sum_range (fun i ↦ ce i*ce (n-i)) (n+1)]

private lemma Z_eq : Z=X+X^2*Z+X*Z^2 := by
  dsimp only [Z]; linear_combination X*square_eq

private lemma K_eq : K*(1-X*Z)=1 :=
  PowerSeries.inv_mul_cancel _ (by simp [Z])
private lemma F_eq : F*(1-Z)=K := by
  rw [F,mul_assoc,PowerSeries.inv_mul_cancel _ (by simp [Z]),mul_one]
private lemma full : (1-X*Z)*(1-Z)*F=1 := by
  calc
    _ = (F*(1-Z))*(1-X*Z) := by ring
    _ = 1 := by rw [F_eq,K_eq]

private lemma wzero : W 0=1+W 1*X := by
  dsimp [W]; simp only [pow_zero,pow_one,mul_one]
  linear_combination K_eq

private lemma wpos (h : ℕ) : W (h+1)=(W h+W (h+2))*X+W (h+1)*X^2 := by
  dsimp only [W]; linear_combination K*Z^h*Z_eq

private lemma shift1 (f : S) (n : ℕ) :
    coeff (n+1) (f*X)=coeff n f := by simp
private lemma shift2 (f : S) (n : ℕ) :
    coeff (n+2) (f*X^2)=coeff n f := by simp

private theorem row (n : ℕ) (h : ℕ) : coeff n (W h)=count n h := by
  induction n using Nat.strong_induction_on generalizing h with
  | h n ih =>
    match n,h with
    | 0,0 => rw [wzero,count0]; simp
    | 0,h+1 => rw [wpos,count0]; simp
    | n+1,0 =>
      rw [wzero,map_add,shift1,ground,ih n (by omega) 1]
      simp [coeff_one]
    | 1,h+1 =>
      rw [wpos,map_add,shift1,map_add,coeff_mul_X_pow',if_neg (by decide),above0,
        ih 0 (by decide) h,ih 0 (by decide) (h+2),add_zero]
    | n+2,h+1 =>
      rw [wpos,map_add,shift1,shift2,map_add,above,ih (n+1) (by omega) h,
        ih (n+1) (by omega) (h+2),ih n (by omega) (h+1)]

private lemma geometric (k : ℕ) : F=(∑ h ∈ range k, W h)+F*Z^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]; dsimp only [W] at ih ⊢
    linear_combination ih + Z^k*F_eq

private theorem F_coeff (n : ℕ) : coeff n F=(a n:ℚ) := by
  have H := congrArg (coeff n) (geometric (n+1))
  have T : coeff n (F*Z^(n+1))=0 := by
    rw [Z,mul_pow,show F*(X^(n+1)*E^(n+1))=(F*E^(n+1))*X^(n+1) by ring,coeff_mul_X_pow',if_neg (by omega)]
  simpa only [map_add,map_sum,T,add_zero,row,count,a,Nat.cast_sum] using H


private noncomputable def p (x : S) := x^5+x^4-6*x^3-6*x^2+x+1
private noncomputable def q (x : S) := 1-2*x-8*x^2-2*x^3-x^4
private noncomputable def r (x : S) := 1-3*x^2

private theorem ode : X*p X*derivative ℚ F+q X*F=r X := by
  let x := (X:S)
  let z := Z
  let f := F
  let dz := derivative ℚ Z
  let df := derivative ℚ F
  let b := 1-x^2-2*x*z
  let a := -1-2*x*z-z^2
  let d := (1-x*z)*(1-z)
  let c := -x*(1-z)-(1-x*z)
  let e := -z*(1-z)
  have G : z-x-x^2*z-x*z^2=0 := by dsimp only [x,z]; linear_combination Z_eq
  have H : d*f-1=0 := sub_eq_zero.mpr full
  have dG : a+b*dz=0 := by
    have D := congrArg (derivative ℚ) Z_eq
    simp only [map_add,Derivation.leibniz,derivative_X,derivative_pow,smul_eq_mul] at D
    dsimp only [a,b,x,z,dz]; norm_num at D; linear_combination D
  have dH : f*e+f*c*dz+d*df=0 := by
    have D := congrArg (derivative ℚ) full
    simp only [map_sub,Derivation.leibniz,derivative_X,derivative_one,smul_eq_mul] at D
    dsimp only [c,d,e,x,z,f,df,dz]; norm_num at D; linear_combination D
  let L := b*d*q x-x*p x*(b*e-c*a)
  let J := -x^6-3*x^5+3*x^4+8*x^3+5*x^2+3*x+z^3*(6*x^4-2*x^2)+
    z^2*(-3*x^5-12*x^4-8*x^3+4*x^2+3*x)+z*(3*x^6+4*x^5-5*x^4-x^2-4*x-1)+1
  have V : b*d^2*(x*p x*df+q x*f-r x)=0 := by
    linear_combination (norm := (dsimp only [L,J,a,b,c,d,e,p,q,r]; ring))
      x*p x*b*d*dH-x*p x*f*c*d*dG+L*H+J*G
  have hb : b≠0 := by
    intro h; have H := congrArg (constantCoeff (R:=ℚ)) h
    norm_num [b,x] at H
  have hd : d≠0 := by
    intro h; rw [h,zero_mul] at H; norm_num at H
  exact sub_eq_zero.mp ((mul_eq_zero.mp V).resolve_left (mul_ne_zero hb (pow_ne_zero _ hd)))


private noncomputable def theta := derivative ℚ F*X
private lemma euler_coeff (n : ℕ) : coeff n theta=(n:ℚ)*a n := by
  change coeff n (derivative ℚ F*X)=_
  rw [←pow_one (X:S),coeff_mul_X_pow']
  cases n with
  | zero => simp
  | succ n => simp [coeff_derivative,F_coeff,mul_comm]

private noncomputable def part (j : ℕ) (s b : ℚ) := (C s*theta+C b*F)*X^j
private lemma part_coeff (n j : ℕ) (s b : ℚ) (hj : j≤n) :
    coeff n (part j s b)=(s*((n:ℚ)-j)+b)*a (n-j) := by
  rw [part,coeff_mul_X_pow',if_pos hj,map_add,coeff_C_mul,coeff_C_mul,euler_coeff,F_coeff,
    Nat.cast_sub hj]; ring

private lemma coeff_r (n : ℕ) (hn : 5≤n) : coeff n (r X)=0 := by
  have R : r X=1-C (3:ℚ)*X^2 := by rw [show C (3:ℚ)=(3:S) from map_natCast (C (R:=ℚ)) 3]; rfl
  rw [R,map_sub,coeff_one,coeff_C_mul_X_pow,if_neg (by omega),if_neg (by omega),sub_zero]

theorem result : OMA.S_oeis_a247623.Statement := by
  intro n hn
  have H : part 0 1 1+part 1 1 (-2)+part 2 (-6) (-8)+part 3 (-6) (-2)+
      part 4 1 (-1)+part 5 1 0=r X := by
    have D := ode
    dsimp only [p,q] at D
    dsimp only [part,theta]
    simp only [map_neg,map_ofNat,map_zero,map_one]
    linear_combination D
  have V := congrArg (coeff n) H
  simp only [map_add,coeff_r n hn] at V
  simp (disch:=omega) only [part_coeff] at V
  norm_num at V
  exact_mod_cast (show ((n:ℚ)+1)*a n+((n:ℚ)-3)*a (n-1)+2*(-3*(n:ℚ)+2)*a (n-2)+
      2*(-3*(n:ℚ)+8)*a (n-3)+((n:ℚ)-5)*a (n-4)+((n:ℚ)-5)*a (n-5)=0 by linear_combination V)

end Schroeder

theorem OMA.solution : type_of% @OMA.S_oeis_a247623.main := Schroeder.result
