import OMAStatements.S_oeis_a247630
namespace Schroeder
open OMA.S_oeis_a247630 PowerSeries Finset
private abbrev S := PowerSeries ℚ
private def count (n h : ℕ) : ℚ := (paths true n h).card

private lemma distinct_tags (s t : Step) (hs : s≠t) (A B : Finset (List Step)) :
    Disjoint (A.map (prepend s)) (B.map (prepend t)) := by
  apply disjoint_left.mpr; intro w ha hb
  obtain ⟨a,_,rfl⟩ := mem_map.mp ha
  obtain ⟨b,_,H⟩ := mem_map.mp hb
  exact hs (List.cons.inj H).1.symm

private lemma count0 (h : ℕ) : count 0 h=if h=0 then 1 else 0 := by
  simp only [count,paths]; split <;> simp

private lemma ground1 : count 1 0 = count 0 1 := by
  simp [count,paths]
private lemma ground2 : count 2 0 = count 1 1 := by
  simp only [count,paths,union_empty,card_map]
private lemma ground (n : ℕ) : count (n+3) 0 = count (n+2) 1 + count (n+1) 0 := by
  change ((paths true ((n+2)+1) 0).card:ℚ)=_
  rw [paths]; simp only [if_true,card_union_of_disjoint (distinct_tags .down .flat (by decide) _ _),card_map,count,Nat.cast_add]

private lemma above0 (h : ℕ) : count 1 (h+1)=count 0 h+count 0 (h+2) := by
  change ((paths true (0+1) (h+1)).card:ℚ)=_
  rw [paths]; simp only [union_empty,card_union_of_disjoint (distinct_tags .up .down (by decide) (paths true 0 h) (paths true 0 (h+2))),
    card_map,count,Nat.cast_add]

private lemma above (n h : ℕ) : count (n+2) (h+1)=count (n+1) h+count (n+1) (h+2)+count n (h+1) := by
  change ((paths true ((n+1)+1) (h+1)).card:ℚ)=_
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
private noncomputable def K : S := (1-X^2)*(1-X^2-X*Z)⁻¹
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

private lemma K_eq : K*(1-X^2-X*Z)=1-X^2 := by
  rw [K,mul_assoc,PowerSeries.inv_mul_cancel _ (by simp [Z]),mul_one]
private lemma F_eq : F*(1-Z)=K := by
  rw [F,mul_assoc,PowerSeries.inv_mul_cancel _ (by simp [Z]),mul_one]
private lemma wzero : W 0=1+W 1*X+W 0*X^2-X^2 := by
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
    | 1,0 => rw [wzero,ground1]; simp [coeff_mul_X_pow',ih 0 (by decide) 1]
    | 2,0 =>
      rw [wzero,ground2,map_sub,map_add,map_add,shift1,shift2,
        ih 1 (by decide) 1,ih 0 (by decide) 0,count0]; simp
    | n+3,0 =>
      rw [wzero,map_sub,map_add,map_add,shift1,shift2,ground,ih (n+2) (by omega) 1,ih (n+1) (by omega) 0]
      simp [coeff_one,coeff_X_pow]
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

private theorem F_coeff (n : ℕ) : coeff n F=(rowSum true n:ℚ) := by
  have H := congrArg (coeff n) (geometric (n+1))
  have T : coeff n (F*Z^(n+1))=0 := by
    rw [Z,mul_pow,show F*(X^(n+1)*E^(n+1))=(F*E^(n+1))*X^(n+1) by ring,coeff_mul_X_pow',if_neg (by omega)]
  simpa only [map_add,map_sum,T,add_zero,row,count,rowSum,Nat.cast_sum] using H


private noncomputable def A (x : S) := x^2-2*x-1
private noncomputable def B (x : S) := x^2+2*x-1
private noncomputable def L (x : S) := 1-x^2
private noncomputable def Y : S := 2*X*F+L X
private noncomputable def p (x : S) := L x*A x*B x
private noncomputable def q (x : S) := (x^2+1)*(x^4+2*x^3-6*x^2-2*x+1)
private noncomputable def r (x : S) := (L x)^2*(x^2+1)
private noncomputable def eu (f : S) := X*derivative ℚ f

private theorem curve : B X*Y^2 = (L X)^2*A X := by
  have hz : (1-X^2-X*Z)*Z=X := by linear_combination Z_eq
  have hk : X*K=(1-X^2)*Z := by linear_combination Z*K_eq-K*hz
  have hy : Y*(1-Z)=L X*(1+Z) := by
    dsimp only [Y,L]; linear_combination 2*X*F_eq+2*hk
  have hs : B X*(1+Z)^2=A X*(1-Z)^2 := by
    dsimp only [A,B]; linear_combination -4*Z_eq
  have : (1-Z)^2*(B X*Y^2-(L X)^2*A X)=0 := by
    linear_combination B X*(Y*(1-Z)+L X*(1+Z))*hy + (L X)^2*hs
  have h : 1-Z ≠ 0 := by
    intro e; have c := congrArg (constantCoeff (R:=ℚ)) e; simp [Z] at c
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero _ h))

private lemma d2 : derivative ℚ (2:S)=0 := by
  rw [← map_ofNat (C (R:=ℚ)) 2,derivative_C]
private lemma d6 : derivative ℚ (6:S)=0 := by
  rw [← map_ofNat (C (R:=ℚ)) 6,derivative_C]

private theorem first_order : p X*eu F + q X*F = r X := by
  have d := congrArg (derivative ℚ) curve
  simp only [A,B,L,map_sub,map_add,Derivation.leibniz,derivative_X,derivative_one,
    derivative_pow,smul_eq_mul] at d
  norm_num [d2,d6] at d
  have D := congrArg (derivative ℚ) (show Y=2*X*F+L X by rfl)
  simp only [L,map_add,map_sub,Derivation.leibniz,derivative_X,derivative_one,derivative_pow,
    smul_eq_mul] at D
  norm_num [d2] at D
  have H : 4*Y*(p X*eu F+q X*F-r X)=0 := by
    let x : S := X
    let c := 2*(-2*x)*A x + L x*(2*x-2)
    dsimp only [p,q,r,eu,c,x,A,B,L]
    linear_combination (norm := (dsimp only [c,x,A,B,L,Y]; ring))
      L X*A X*d - c*curve - 2*B X*L X*A X*Y*D
  have hy : Y ≠ 0 := by intro e; have c := congrArg (constantCoeff (R:=ℚ)) e; simp [Y,L] at c
  exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (mul_ne_zero (by intro h; have h4 := congrArg (constantCoeff (R:=ℚ)) h; norm_num [map_ofNat] at h4) hy))

private noncomputable def p2 (x : S) := -(x+1)*A x*B x
private noncomputable def q2 (x : S) := -(x+1)^2*(3*x^3-5*x^2-x-1)
private noncomputable def r2 (x : S) := 2*(2*x^5+5*x^4+1)
private noncomputable def forcing (x : S) := 4*x^5+4*x^4+2*x^3+2*x^2+2*x+2

private theorem second_order : p2 X*eu (eu F)+q2 X*eu F+r2 X*F=forcing X := by
  have d := congrArg (derivative ℚ) first_order
  simp only [p,q,r,A,B,L,map_sub,map_add,Derivation.leibniz,derivative_X,derivative_one,
    derivative_pow,smul_eq_mul] at d
  norm_num [d2,d6] at d
  have H : (X-1)*(p2 X*eu (eu F)+q2 X*eu F+r2 X*F-forcing X)=0 := by
    linear_combination (norm := (dsimp only [p2,q2,r2,forcing,p,q,r,A,B,L,eu];ring)) X*d-2*first_order
  have h : (X:S)-1 ≠ 0 := by
    intro e; have c := congrArg (constantCoeff (R:=ℚ)) e; simp at c
  exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left h)

private lemma euler_coeff (f : S) (n : ℕ) : coeff n (eu f)=(n:ℚ)*coeff n f := by
  change coeff n (X*derivative ℚ f)=_
  rw [mul_comm,←pow_one (X:S),coeff_mul_X_pow']
  cases n with
  | zero => simp
  | succ n => simp [coeff_derivative,mul_comm]

private noncomputable def part (j : ℕ) (s b c : ℚ) :=
  (C s*eu (eu F)+C b*eu F+C c*F)*X^j

private lemma part_coeff (n j : ℕ) (s b c : ℚ) (hj : j≤n) :
    coeff n (part j s b c)=
      (s*((n:ℚ)-j)^2+b*((n:ℚ)-j)+c)*rowSum true (n-j) := by
  rw [part,coeff_mul_X_pow',if_pos hj,map_add,map_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,
    euler_coeff,euler_coeff,F_coeff,Nat.cast_sub hj]; ring

private lemma coeff_forcing (n : ℕ) (hn : 6≤n) : coeff n (forcing X)=0 := by
  have e : forcing X=C (4:ℚ)*X^5+C (4:ℚ)*X^4+C (2:ℚ)*X^3+C (2:ℚ)*X^2+
      C (2:ℚ)*X^1+C (2:ℚ)*X^0 := by simp only [forcing,map_ofNat,pow_one,pow_zero,mul_one]
  rw [e]
  simp (disch:=omega) only [map_add,coeff_C_mul_X_pow,if_neg,add_zero]

private theorem rec_tab (n : ℕ) (hn : 6≤n) : recurrenceValue (rowSum true) n=0 := by
  have H : part 0 (-1) 1 2+part 1 (-1) 3 0+part 2 6 8 0+part 3 6 8 0+
      part 4 (-1) (-1) 10+part 5 (-1) (-3) 4=forcing X := by
    have D := second_order
    dsimp only [p2,q2,r2,A,B] at D
    dsimp only [part]
    simp only [map_neg,map_ofNat,map_zero,map_one]
    linear_combination D
  have V := congrArg (coeff n) H
  simp only [map_add,coeff_forcing n hn] at V
  simp (disch:=omega) only [part_coeff] at V
  norm_num at V
  unfold recurrenceValue
  exact_mod_cast (show -((n:ℚ)+1)*(n-2:ℚ)*rowSum true n-((n:ℚ)-1)*(n-4:ℚ)*rowSum true (n-1)
    +2*(3*(n:ℚ)-2)*(n-2:ℚ)*rowSum true (n-2)+2*(3*(n:ℚ)-5)*(n-3:ℚ)*rowSum true (n-3)
    +(-(n:ℚ)^2+7*n-2)*rowSum true (n-4)-((n:ℚ)-1)*(n-6:ℚ)*rowSum true (n-5)=0 by
      linear_combination V)

private def lit (n h : ℕ) := (paths false n h).card

private theorem lit_ground (n : ℕ) : lit (n+1) 0=lit n 1 := by
  change (paths false (n+1) 0).card=_
  rw [paths.eq_def]
  cases n with
  | zero => simp [lit]
  | succ n => cases n <;> simp [lit]

private theorem lit_above_1 (h : ℕ) : lit 1 (h+1)=lit 0 h+lit 0 (h+2) := by
  change (paths false (0+1) (h+1)).card=_
  rw [paths,union_empty,card_union_of_disjoint (distinct_tags .up .down (by decide) _ _)]
  simp [lit]

private theorem lit_above (n h : ℕ) :
    lit (n+2) (h+1)=lit (n+1) h+lit (n+1) (h+2)+lit n (h+1) := by
  change (paths false ((n+1)+1) (h+1)).card=_
  rw [paths,card_union_of_disjoint (disjoint_union_left.mpr
    ⟨distinct_tags _ _ (by decide) _ _,distinct_tags _ _ (by decide) _ _⟩),
    card_union_of_disjoint (distinct_tags _ _ (by decide) _ _)]
  simp only [lit,card_map]

private theorem lit_parity (n h : ℕ) : lit n h % 2 =
    if h≤n ∧ h%2=n%2 then 1 else 0 := by
  induction n using Nat.strong_induction_on generalizing h with
  | h n ih =>
    match n,h with
    | 0,0 => simp [lit,paths]
    | 0,h+1 => simp [lit,paths]
    | n+1,0 =>
      rw [lit_ground,ih n (by omega)]
      split_ifs <;> omega
    | 1,h+1 =>
      rw [lit_above_1,Nat.add_mod,ih 0 (by omega),ih 0 (by omega)]
      split_ifs <;> omega
    | n+2,h+1 =>
      rw [lit_above,Nat.add_mod,Nat.add_mod (lit (n+1) h),
        ih (n+1) (by omega),ih (n+1) (by omega),ih n (by omega)]
      split_ifs <;> omega

private theorem parity_sum (n : ℕ) :
    (∑ h ∈ range (n+1), if h%2=n%2 then 1 else 0) = n/2+1 := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih _ =>
    simp only [show (n+2)%2=n%2 by omega,sum_range_succ (n := n+2),
      sum_range_succ (n := n+1)]
    rw [ih]
    split_ifs <;> omega

private theorem literal_parity (n : ℕ) : rowSum false n % 2 = (n/2+1)%2 := by
  change (∑ h ∈ range (n+1), lit n h)%2=_
  rw [Finset.sum_nat_mod]
  apply congrArg (· % 2)
  rw [←parity_sum n]
  apply sum_congr rfl
  intro h hh
  have hle : h≤n := by simpa using hh
  simp [lit_parity,hle]

private theorem fails (k : ℕ) : recurrenceValue (rowSum false) (4*k+5) % 4 = 2 := by
  let n := 4*k+5
  let u := rowSum false
  let a (j : ℕ) : ℤ := u (n-j)
  let t : ℤ := k
  let v := (-4*t^2-9*t-5)*a 0+(-4*t^2-5*t-1)*a 1+
    (24*t^2+44*t+19)*a 2+(24*t^2+32*t+10)*a 3+
    (-4*t^2-3*t+2)*a 4+(-4*t^2-3*t+1)*a 5
  have H : recurrenceValue u n = 4*v+2*(a 0+a 2) := by
    dsimp only [recurrenceValue,v,a,t,n,Nat.sub_zero]
    push_cast
    ring
  have h0 : u n % 2 = 1 := by
    rw [show u n % 2=(n/2+1)%2 from literal_parity n]; dsimp [n]; omega
  have h2 : u (n-2) % 2 = 0 := by
    rw [show u (n-2) % 2=((n-2)/2+1)%2 from literal_parity (n-2)]; dsimp [n]; omega
  change recurrenceValue u n % 4=2
  rw [H]
  dsimp only [a,Nat.sub_zero]
  omega


private theorem tab5 : rowSum true 0 = 1 ∧ rowSum true 1 = 1 ∧ rowSum true 2 = 2 ∧ rowSum true 3 = 4 ∧ rowSum true 4 = 10 ∧ rowSum true 5 = 20 := by
  have r0 (h : ℕ) : count 0 h = if h=0 then 1 else 0 := by
    exact count0 h
  have r1 (h : ℕ) : count 1 h = if h=1 then 1 else 0 := by
    cases h with
    | zero => rw [ground1]; norm_num [r0]
    | succ h =>
      rw [above0 h]
      by_cases hb : h ≤ 1
      · interval_cases h <;> norm_num [r0]
      · simp (disch:=omega) [r0] <;> simp [show h≠0 by omega,show h≠1 by omega]
  have r2 (h : ℕ) : count 2 h = if h=0 then 1 else if h=2 then 1 else 0 := by
    cases h with
    | zero => rw [ground2]; norm_num [r0,r1]
    | succ h =>
      rw [above 0 h]
      by_cases hb : h ≤ 2
      · interval_cases h <;> norm_num [r0,r1]
      · simp (disch:=omega) [r0,r1] <;> simp [show h≠0 by omega,show h≠1 by omega,show h≠2 by omega]
  have r3 (h : ℕ) : count 3 h = if h=1 then 3 else if h=3 then 1 else 0 := by
    cases h with
    | zero => rw [ground 0]; norm_num [r1,r2]
    | succ h =>
      rw [above 1 h]
      by_cases hb : h ≤ 3
      · interval_cases h <;> norm_num [r1,r2]
      · simp (disch:=omega) [r1,r2] <;> simp [show h≠0 by omega,show h≠1 by omega,show h≠2 by omega,show h≠3 by omega]
  have r4 (h : ℕ) : count 4 h = if h=0 then 4 else if h=2 then 5 else if h=4 then 1 else 0 := by
    cases h with
    | zero => rw [ground 1]; norm_num [r2,r3]
    | succ h =>
      rw [above 2 h]
      by_cases hb : h ≤ 4
      · interval_cases h <;> norm_num [r2,r3]
      · simp (disch:=omega) [r2,r3] <;> simp [show h≠0 by omega,show h≠1 by omega,show h≠2 by omega,show h≠3 by omega,show h≠4 by omega]
  have r5 (h : ℕ) : count 5 h = if h=1 then 12 else if h=3 then 7 else if h=5 then 1 else 0 := by
    cases h with
    | zero => rw [ground 2]; norm_num [r3,r4]
    | succ h =>
      rw [above 3 h]
      by_cases hb : h ≤ 5
      · interval_cases h <;> norm_num [r3,r4]
      · simp (disch:=omega) [r3,r4] <;> simp [show h≠0 by omega,show h≠1 by omega,show h≠2 by omega,show h≠3 by omega,show h≠4 by omega,show h≠5 by omega]
  repeat' apply And.intro
  · have E : (rowSum true 0:ℚ) = 1 := by
      unfold rowSum; rw [Nat.cast_sum]; change (∑ h ∈ range (0+1), count 0 h) = _
      norm_num [Finset.sum_range_succ,r0]
    exact_mod_cast E
  · have E : (rowSum true 1:ℚ) = 1 := by
      unfold rowSum; rw [Nat.cast_sum]; change (∑ h ∈ range (1+1), count 1 h) = _
      norm_num [Finset.sum_range_succ,r1]
    exact_mod_cast E
  · have E : (rowSum true 2:ℚ) = 2 := by
      unfold rowSum; rw [Nat.cast_sum]; change (∑ h ∈ range (2+1), count 2 h) = _
      norm_num [Finset.sum_range_succ,r2]
    exact_mod_cast E
  · have E : (rowSum true 3:ℚ) = 4 := by
      unfold rowSum; rw [Nat.cast_sum]; change (∑ h ∈ range (3+1), count 3 h) = _
      norm_num [Finset.sum_range_succ,r3]
    exact_mod_cast E
  · have E : (rowSum true 4:ℚ) = 10 := by
      unfold rowSum; rw [Nat.cast_sum]; change (∑ h ∈ range (4+1), count 4 h) = _
      norm_num [Finset.sum_range_succ,r4]
    exact_mod_cast E
  · have E : (rowSum true 5:ℚ) = 20 := by
      unfold rowSum; rw [Nat.cast_sum]; change (∑ h ∈ range (5+1), count 5 h) = _
      norm_num [Finset.sum_range_succ,r5]
    exact_mod_cast E
private theorem lit6 : rowSum false 0 = 1 ∧ rowSum false 1 = 1 ∧ rowSum false 2 = 2 ∧ rowSum false 3 = 4 ∧ rowSum false 4 = 9 ∧ rowSum false 5 = 19 ∧ rowSum false 6 = 44 := by
  have r0 (h : ℕ) : lit 0 h = if h=0 then 1 else 0 := by
    simp only [lit,paths]; split <;> simp
  have r1 (h : ℕ) : lit 1 h = if h=1 then 1 else 0 := by
    cases h with
    | zero => rw [lit_ground 0]; norm_num [r0]
    | succ h =>
      rw [lit_above_1 h]
      by_cases hb : h ≤ 1
      · interval_cases h <;> norm_num [r0]
      · simp (disch:=omega) [r0] <;> simp [show h≠0 by omega,show h≠1 by omega]
  have r2 (h : ℕ) : lit 2 h = if h=0 then 1 else if h=2 then 1 else 0 := by
    cases h with
    | zero => rw [lit_ground 1]; norm_num [r0,r1]
    | succ h =>
      rw [lit_above 0 h]
      by_cases hb : h ≤ 2
      · interval_cases h <;> norm_num [r0,r1]
      · simp (disch:=omega) [r0,r1] <;> simp [show h≠0 by omega,show h≠1 by omega,show h≠2 by omega]
  have r3 (h : ℕ) : lit 3 h = if h=1 then 3 else if h=3 then 1 else 0 := by
    cases h with
    | zero => rw [lit_ground 2]; norm_num [r1,r2]
    | succ h =>
      rw [lit_above 1 h]
      by_cases hb : h ≤ 3
      · interval_cases h <;> norm_num [r1,r2]
      · simp (disch:=omega) [r1,r2] <;> simp [show h≠0 by omega,show h≠1 by omega,show h≠2 by omega,show h≠3 by omega]
  have r4 (h : ℕ) : lit 4 h = if h=0 then 3 else if h=2 then 5 else if h=4 then 1 else 0 := by
    cases h with
    | zero => rw [lit_ground 3]; norm_num [r2,r3]
    | succ h =>
      rw [lit_above 2 h]
      by_cases hb : h ≤ 4
      · interval_cases h <;> norm_num [r2,r3]
      · simp (disch:=omega) [r2,r3] <;> simp [show h≠0 by omega,show h≠1 by omega,show h≠2 by omega,show h≠3 by omega,show h≠4 by omega]
  have r5 (h : ℕ) : lit 5 h = if h=1 then 11 else if h=3 then 7 else if h=5 then 1 else 0 := by
    cases h with
    | zero => rw [lit_ground 4]; norm_num [r3,r4]
    | succ h =>
      rw [lit_above 3 h]
      by_cases hb : h ≤ 5
      · interval_cases h <;> norm_num [r3,r4]
      · simp (disch:=omega) [r3,r4] <;> simp [show h≠0 by omega,show h≠1 by omega,show h≠2 by omega,show h≠3 by omega,show h≠4 by omega,show h≠5 by omega]
  have r6 (h : ℕ) : lit 6 h = if h=0 then 11 else if h=2 then 23 else if h=4 then 9 else if h=6 then 1 else 0 := by
    cases h with
    | zero => rw [lit_ground 5]; norm_num [r4,r5]
    | succ h =>
      rw [lit_above 4 h]
      by_cases hb : h ≤ 6
      · interval_cases h <;> norm_num [r4,r5]
      · simp (disch:=omega) [r4,r5] <;> simp [show h≠0 by omega,show h≠1 by omega,show h≠2 by omega,show h≠3 by omega,show h≠4 by omega,show h≠5 by omega,show h≠6 by omega]
  repeat' apply And.intro
  · change (∑ h ∈ range (0+1), lit 0 h) = _
    norm_num [Finset.sum_range_succ,r0]
  · change (∑ h ∈ range (1+1), lit 1 h) = _
    norm_num [Finset.sum_range_succ,r1]
  · change (∑ h ∈ range (2+1), lit 2 h) = _
    norm_num [Finset.sum_range_succ,r2]
  · change (∑ h ∈ range (3+1), lit 3 h) = _
    norm_num [Finset.sum_range_succ,r3]
  · change (∑ h ∈ range (4+1), lit 4 h) = _
    norm_num [Finset.sum_range_succ,r4]
  · change (∑ h ∈ range (5+1), lit 5 h) = _
    norm_num [Finset.sum_range_succ,r5]
  · change (∑ h ∈ range (6+1), lit 6 h) = _
    norm_num [Finset.sum_range_succ,r6]
theorem result : Statement := by
  obtain ⟨t0,t1,t2,t3,t4,t5⟩ := tab5
  obtain ⟨l0,l1,l2,l3,l4,l5,l6⟩ := lit6
  refine ⟨rec_tab,?_,?_,?_,fails⟩ <;> norm_num [recurrenceValue,t0,t1,t2,t3,t4,t5,l0,l1,l2,l3,l4,l5,l6]

end Schroeder

theorem OMA.solution : type_of% @OMA.S_oeis_a247630.main := Schroeder.result
