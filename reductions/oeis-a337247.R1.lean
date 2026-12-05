import OMAStatements.S_oeis_a337247

/-!
# Positive terms and odd-prime cancellation in Sun's A337247

A telescoping recurrence for the signed inner sum bounds its magnitude by
36^n/150 from n=13 onward. The normalized partial sums stay positive.
Lucas's theorem gives the exact parity of an odd-denominator representation.
Only cancellation modulo odd primes and lifting to their higher powers remain.

Source: https://oeis.org/A337247, conjectured by Zhi-Wei Sun.
Credit: @diptobiswas.
-/

namespace A337247Pos
open OMA.S_oeis_a337247

private def F (n j : ℕ) : ℚ :=
  if j≤n then (-1:ℚ)^j*20^(n-j)*(n+2*j).factorial /
      ((n-j).factorial*(j.factorial : ℚ)^3) else 0

private theorem fnz (n : ℕ) : (n.factorial : ℚ)≠0 := by exact_mod_cast n.factorial_ne_zero

private theorem stepN (n j : ℕ) :
    F n j = ((n:ℚ)+1-j)/(20*(n+1+2*j))*F (n+1) j := by
  by_cases h : j≤n
  · have h' : j≤n+1 := by omega
    simp only [F,if_pos h,if_pos h',show n+1-j=(n-j)+1 by omega,
      show n+1+2*j=(n+2*j)+1 by omega,Nat.factorial_succ,pow_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    have hj : ((n-j : ℕ):ℚ)=(n:ℚ)-j := Nat.cast_sub h
    have hn : (n:ℚ)+1+2*j ≠ 0 := by positivity
    have hn' : (((n-j:ℕ):ℚ)+1)≠0 := by positivity
    field_simp [fnz,hn,hn']
    push_cast
    rw [hj]
    ring
  · by_cases h' : j=n+1
    · subst j
      simp [F]
    · simp [F,h,show ¬j≤n+1 by omega]

private theorem stepJ (n j : ℕ) :
    F n (j+1) =
      -(((n:ℚ)-j)*(n+2*j+1)*(n+2*j+2))/(20*(j+1)^3)*F n j := by
  by_cases h : j+1≤n
  · have h' : j≤n := by omega
    have e : n-j=(n-(j+1))+1 := by omega
    simp only [F,if_pos h,if_pos h',show n+2*(j+1)=(n+2*j)+1+1 by omega,
      e,Nat.factorial_succ,pow_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    have hq : ((n-(j+1):ℕ):ℚ)=(n:ℚ)-(j+1) := by exact_mod_cast (Nat.cast_sub (R := ℚ) h)
    have hd : (((n-(j+1):ℕ):ℚ)+1)≠0 := by positivity
    field_simp [fnz,hd]
    push_cast
    rw [hq]
    ring
  · by_cases eq : j=n
    · subst j; simp [F]
    · simp [F,h,show ¬j≤n by omega]

private def c0 (n : ℚ) := -3*(n+1)*(n+2)^2
private def c1 (n : ℚ) := (n+1)*(99*n^2+257*n+200)
private def c2 (n : ℚ) := -40*(2*n+1)*(45*n^2+96*n+67)
private def c3 (n : ℚ) := 8000*(3*n^3+7*n-2)
private def c4 (n : ℚ) := 320000*(n-1)^2

/-- Certificate whose forward difference gives the five-term summand recurrence. -/
private def G (m j : ℕ) : ℚ :=
  let n : ℚ := m+2
  let x : ℚ := j
  let a := 6*(27*n^3+99*n^2+141*n+61)
  let b := 3*(27*n^4+99*n^3+69*n^2-83*n-64)
  let d : ℚ := m+4+2*x
  x^3*(a*x+b)/(d*(d-1)*(d-2)*(d-3))*F (m+4) j

set_option maxHeartbeats 2000000 in
private theorem telescope (m j : ℕ) :
    c0 (m+2)*F (m+4) j+c1 (m+2)*F (m+3) j+c2 (m+2)*F (m+2) j+
    c3 (m+2)*F (m+1) j+c4 (m+2)*F m j = G m (j+1)-G m j := by
  unfold G
  dsimp only
  rw [stepJ (m+4) j, stepN m j,stepN (m+1) j,stepN (m+2) j,stepN (m+3) j]
  push_cast
  have d1 : 0 < (m:ℚ)+4+2*j-1 := by linarith only [Nat.cast_nonneg (α := ℚ) m, Nat.cast_nonneg (α := ℚ) j]
  have d2 : 0 < (m:ℚ)+4+2*j-2 := by linarith only [Nat.cast_nonneg (α := ℚ) m, Nat.cast_nonneg (α := ℚ) j]
  have d3 : 0 < (m:ℚ)+4+2*j-3 := by linarith only [Nat.cast_nonneg (α := ℚ) m, Nat.cast_nonneg (α := ℚ) j]
  have e1 : 0 < (m:ℚ)+4+2*(j+1)-1 := by linarith only [Nat.cast_nonneg (α := ℚ) m, Nat.cast_nonneg (α := ℚ) j]
  have e2 : 0 < (m:ℚ)+4+2*(j+1)-2 := by linarith only [Nat.cast_nonneg (α := ℚ) m, Nat.cast_nonneg (α := ℚ) j]
  have e3 : 0 < (m:ℚ)+4+2*(j+1)-3 := by linarith only [Nat.cast_nonneg (α := ℚ) m, Nat.cast_nonneg (α := ℚ) j]
  unfold c0 c1 c2 c3 c4
  field_simp [d1.ne',d2.ne',d3.ne',e1.ne',e2.ne',e3.ne']
  ring

private def B (n : ℕ) : ℚ := ∑ j ∈ Finset.range (n+1), F n j

private theorem choose_q (n k : ℕ) (h : k≤n) :
    (n.choose k : ℚ) = n.factorial/(k.factorial*(n-k).factorial : ℚ) := by
  apply (eq_div_iff (mul_ne_zero (fnz _) (fnz _))).mpr
  have e := Nat.choose_mul_factorial_mul_factorial h
  exact_mod_cast (by simpa only [mul_assoc] using e :
    n.choose k*(k.factorial*(n-k).factorial) = n.factorial)

private theorem B_inner (n : ℕ) :
    B n=(-1:ℚ)^n*OMA.S_oeis_a337247.inner n := by
  unfold B OMA.S_oeis_a337247.inner
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have h : j≤n := by have := Finset.mem_range.mp hj; omega
  have sign : (-1:ℚ)^n*(-20:ℚ)^(n-j) = (-1:ℚ)^j*20^(n-j) := by
    calc
      _ = (-1:ℚ)^j*((-1:ℚ)^(n-j)*(-1:ℚ)^(n-j))*20^(n-j) := by
        conv_lhs => lhs; rw [show n=j+(n-j) by omega,pow_add]
        rw [show (-20:ℚ)=(-1)*20 by norm_num,mul_pow]
        ring
      _ = _ := by rw [←mul_pow]; norm_num
  simp only [F,if_pos h,choose_q n j h,
    choose_q (n+2*j) (2*j) (by omega),choose_q (2*j) j (by omega),
    show n+2*j-2*j=n by omega,show 2*j-j=j by omega]
  field_simp [fnz]
  linear_combination -sign

private theorem sum_extend (n m : ℕ) (h : n < m) :
    ∑ j ∈ Finset.range m, F n j = B n := by
  unfold B
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro j hj hsmall
  have hh : n < j := by simpa using hsmall
  simp [F,hh.not_ge]

private theorem recurrence (m : ℕ) :
    c0 (m+2)*B (m+4)+c1 (m+2)*B (m+3)+c2 (m+2)*B (m+2)+
    c3 (m+2)*B (m+1)+c4 (m+2)*B m = 0 := by
  have htel (l : ℕ) : ∑ j ∈ Finset.range l, (G m (j+1)-G m j) = G m l-G m 0 := by
    induction l with
    | zero => simp
    | succ l ih => rw [Finset.sum_range_succ,ih]; ring
  have h := Finset.sum_congr (s₁ := Finset.range (m+5)) rfl (fun j _ => telescope m j)
  rw [htel] at h
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at h
  rw [sum_extend _ _ (by omega),sum_extend _ _ (by omega),sum_extend _ _ (by omega),
    sum_extend _ _ (by omega),sum_extend _ _ (by omega)] at h
  simpa [G,F] using h

/-- Absolute coefficients after substituting the recurrence into its successor. -/
private def w0 (m : ℚ) : ℚ := 5841360+m*(8654628+m*(5257256+m*(1673875+m*(294065+m*(26937+m*(999))))))
private def w1 (m : ℚ) : ℚ := 538734400+m*(937682160+m*(674611560+m*(256793320+m*(54536040+m*(6126120+m*(284400))))))
private def w2 (m : ℚ) : ℚ := 2329344000+m*(4416640000+m*(3485072000+m*(1479016000+m*(354408000+m*(45144000+m*(2376000))))))
private def w3 (m : ℚ) : ℚ := 2383360000+m*(6451840000+m*(6152640000+m*(2514880000+m*(462400000+m*(31680000)))))
private def wd (m : ℚ) : ℚ := 43200+m*(64080+m*(39348+m*(12807+m*(2331+m*(225+m*(9))))))
private theorem recur2 (m : ℕ) :
    wd m*B (m+5) = -(w0 m)*B (m+3) - w1 m*B (m+2) + w2 m*B (m+1) + w3 m*B m := by
  have h := recurrence m
  have k := recurrence (m+1)
  push_cast at k
  unfold wd w0 w1 w2 w3 c0 c1 c2 c3 c4 at *
  linear_combination (norm := (unfold c1 c0; ring)) -(c1 ((m:ℚ)+3))*h + c0 ((m:ℚ)+2)*k

/-- The two-step recurrence preserves the geometric bound with base 36. -/
private theorem margin (m : ℕ) :
    w0 m*36^3+w1 m*36^2+w2 m*36+w3 m ≤ wd m*36^5 := by
  have e : wd m*36^5-(w0 m*36^3+w1 m*36^2+w2 m*36+w3 m) =
    1555164784640+(m:ℚ)*(2090195274752+(m:ℚ)*(1128028743552+(m:ℚ)*(307730405312+(m:ℚ)*(43326963776+(m:ℚ)*(2751801408+(m:ℚ)*(43467840)))))) := by unfold wd w0 w1 w2 w3; ring
  have h : 0 ≤ 1555164784640+(m:ℚ)*(2090195274752+(m:ℚ)*(1128028743552+(m:ℚ)*(307730405312+(m:ℚ)*(43326963776+(m:ℚ)*(2751801408+(m:ℚ)*(43467840)))))) := by positivity
  linarith only [e,h]

private theorem advance (m : ℕ)
    (h0 : |B m|≤(36:ℚ)^m/150)
    (h1 : |B (m+1)|≤(36:ℚ)^(m+1)/150)
    (h2 : |B (m+2)|≤(36:ℚ)^(m+2)/150)
    (h3 : |B (m+3)|≤(36:ℚ)^(m+3)/150) :
    |B (m+5)|≤(36:ℚ)^(m+5)/150 := by
  have p0 : 0 ≤ w0 m := by unfold w0; positivity
  have p1 : 0 ≤ w1 m := by unfold w1; positivity
  have p2 : 0 ≤ w2 m := by unfold w2; positivity
  have p3 : 0 ≤ w3 m := by unfold w3; positivity
  have pd : 0 < wd m := by unfold wd; positivity
  apply (le_of_mul_le_mul_left _ pd)
  calc
    wd m*|B (m+5)| = |wd m*B (m+5)| := by rw [abs_mul,abs_of_pos pd]
    _ ≤ w0 m*|B (m+3)|+w1 m*|B (m+2)|+w2 m*|B (m+1)|+w3 m*|B m| := by
      rw [recur2]
      have e1 := abs_add_le (-(w0 m)*B (m+3)) (-(w1 m*B (m+2)))
      rw [←sub_eq_add_neg] at e1
      have e2 := abs_add_le (-(w0 m)*B (m+3)-w1 m*B (m+2)) (w2 m*B (m+1))
      have e3 := abs_add_le (-(w0 m)*B (m+3)-w1 m*B (m+2)+w2 m*B (m+1)) (w3 m*B m)
      simp only [abs_mul,abs_neg,abs_of_nonneg p0,abs_of_nonneg p1,abs_of_nonneg p2,abs_of_nonneg p3] at e1 e2 e3
      linarith only [e1,e2,e3]
    _ ≤ w0 m*(36^(m+3)/150)+w1 m*(36^(m+2)/150)+w2 m*(36^(m+1)/150)+w3 m*(36^m/150) := by
      gcongr
    _ ≤ wd m*(36^(m+5)/150) := by
      have h := mul_le_mul_of_nonneg_right (margin m) (by positivity : 0 ≤ (36:ℚ)^m/150)
      simp only [pow_add]
      linarith only [h]

/-- Exact initial values, checked from the recurrence below. -/
private def reference (n : ℕ) : ℚ := ([1, 14, 10, -5080, -93350, 1372244, 92251216, 965592320, -49023422630, -1842695018500, -1822265468660, 1475115186367760, 35258671153510000, -440934029682378400, -40544896939651352000, -561585962758625351680, 22418962899951677136730, 1023615619974211422821900] : List ℚ).getD n 0

private theorem reference_eq (n : ℕ) (hn : n≤17) : B n=reference n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<4
    · interval_cases n <;> norm_num [B,F,reference,Finset.sum_range_succ,Nat.factorial]
    · obtain ⟨m,rfl⟩ : ∃ m, n=m+4 := ⟨n-4,by omega⟩
      have r := recurrence m
      rw [ih (m+3) (by omega) (by omega),ih (m+2) (by omega) (by omega),
        ih (m+1) (by omega) (by omega),ih m (by omega) (by omega)] at r
      have checked : c0 (m+2)*reference (m+4)+c1 (m+2)*reference (m+3)+
          c2 (m+2)*reference (m+2)+c3 (m+2)*reference (m+1)+c4 (m+2)*reference m = 0 := by
        have hm : m≤13 := by omega
        interval_cases m <;> norm_num [reference,c0,c1,c2,c3,c4]
      have nz : c0 (m+2)≠0 := by unfold c0; positivity
      apply (mul_left_cancel₀ nz)
      linarith only [r,checked]

private theorem bound (k : ℕ) : |B (k+13)| ≤ (36:ℚ)^(k+13)/150 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k<5
    · rw [reference_eq _ (by omega)]
      interval_cases k <;> norm_num [reference]
    · obtain ⟨j,rfl⟩ : ∃ j, k=j+5 := ⟨k-5,by omega⟩
      exact advance (j+13) (ih j (by omega)) (ih (j+1) (by omega))
        (ih (j+2) (by omega)) (ih (j+3) (by omega))

private def point (n : ℕ) : ℚ :=
  (4*n+1)*((2*n).choose n : ℚ)*B n/160^n

private def runningSum (n : ℕ) : ℚ := ∑ k ∈ Finset.range n, point k

private theorem original (n : ℕ) :
    a n=160^(n-1)*runningSum n/(n*((2*n).choose n : ℚ)) := by
  unfold a runningSum
  push_cast
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have lt := Finset.mem_range.mp hk
  have pw : (160:ℚ)^(n-1)=160^(n-1-k)*160^k := by rw [←pow_add,show n-1-k+k=n-1 by omega]
  unfold point
  rw [B_inner,pw]
  field_simp

/-- Bound for the tail starting at n, used through its exact first difference. -/
private def tail (n : ℕ) : ℚ := (40*n+370)*(9/10)^n/150

private theorem lower_point (n : ℕ) (hn : 13≤n) :
    -((4*(n:ℚ)+1)*(9/10)^n/150) ≤ point n := by
  have bn : |B n| ≤ (36:ℚ)^n/150 := by
    obtain ⟨k,rfl⟩ : ∃ k, n=k+13 := ⟨n-13,by omega⟩
    exact bound k
  have bin : ((2*n).choose n:ℚ) ≤ (4:ℚ)^n := by
    exact_mod_cast Nat.centralBinom_le_four_pow n
  have h : |point n| ≤ (4*(n:ℚ)+1)*(9/10)^n/150 := by
    unfold point
    rw [abs_div,abs_mul,abs_of_nonneg (show (0:ℚ)≤(4*n+1)*((2*n).choose n:ℚ) by positivity),
      abs_of_pos (show (0:ℚ)<160^n by positivity)]
    calc
      _ ≤ (4*(n:ℚ)+1)*4^n*(36^n/150)/160^n := by gcongr
      _ = _ := by
        rw [div_pow,show (9:ℚ)^n= (4^n*36^n)/(16:ℚ)^n by rw [←mul_pow,←div_pow]; norm_num]
        field_simp
        rw [show (160:ℚ)^n=16^n*10^n by rw [←mul_pow]; norm_num]
  exact (abs_le.mp h).1

private theorem small_partial (n : ℕ) (hn : 0<n) (hi : n≤13) :
    (n=13 → tail 13 < runningSum n) ∧ 0 < runningSum n := by
  have vals : runningSum n = ∑ k ∈ Finset.range n,
      (4*(k:ℚ)+1)*((2*k).choose k:ℚ)*reference k/160^k := by
    unfold runningSum point
    apply Finset.sum_congr rfl
    intro k hk
    rw [reference_eq _ (by have := Finset.mem_range.mp hk; omega)]
  rw [vals]
  interval_cases n <;> norm_num [tail,reference,Finset.sum_range_succ,Nat.choose]

private theorem positive_partial (n : ℕ) (hn : 0<n) : 0<runningSum n := by
  by_cases small : n≤13
  · exact (small_partial n hn small).2
  have margin_all (k : ℕ) : tail (k+13)<runningSum (k+13) := by
    induction k with
    | zero => exact (small_partial 13 (by decide) (by decide)).1 rfl
    | succ k ih =>
      let j := k+13
      have lo := lower_point j (by dsimp [j]; omega)
      have prev : tail j < runningSum j := ih
      change tail (j+1)<runningSum (j+1)
      have succ : runningSum (j+1)=runningSum j+point j := Finset.sum_range_succ _ _
      rw [succ]
      have eqn : tail (j+1) = tail j - (4*(j:ℚ)+1)*(9/10)^j/150 := by
        unfold tail
        push_cast
        rw [pow_succ]
        ring
      linarith only [eqn,lo,prev]
  obtain ⟨k,rfl⟩ : ∃ k, n=k+13 := ⟨n-13,by omega⟩
  have t : 0≤tail (k+13) := by unfold tail; positivity
  exact lt_of_le_of_lt t (margin_all k)

theorem positivity (n : ℕ) (hn : 1<n) : 0<a n := by
  rw [original]
  have ps := positive_partial n (by omega)
  have hc : (0:ℚ)<((2*n).choose n:ℚ) := by exact_mod_cast Nat.choose_pos (by omega : n≤2*n)
  have hq : (0:ℚ)<n := by exact_mod_cast (show 0<n by omega)
  positivity

end A337247Pos


namespace OMA.R_oeis_a337247_R1
open OMA.S_oeis_a337247

private theorem half_central (m : ℕ) :
    Nat.centralBinom (m+1) = 2*(2*m+1).choose m := by
  rw [Nat.centralBinom_eq_two_mul_choose,show 2*(m+1)=(m+1+m)+1 by omega,
    Nat.choose_succ_succ]
  have e := Nat.choose_symm_add (a := m+1) (b := m)
  rw [show m+1+m=2*m+1 by omega] at *
  change (2*m+1).choose m + (2*m+1).choose (m+1) = _
  rw [e]
  omega

private theorem half_parity (m : ℕ) :
    (2*m+1).choose m % 2 = 1 ↔ ∃ k : ℕ, m+1=2^k := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases z : m=0
    · subst m; exact iff_of_true (by decide) ⟨0,rfl⟩
    have luc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2*m+1) (k := m) (p := 2)
    change _ % 2 = _ % 2 at luc
    rw [show (2*m+1)%2=1 by omega,show (2*m+1)/2=m by omega] at luc
    by_cases par : m%2=0
    · rw [par] at luc
      have cent : 2 ∣ m.choose (m/2) := by
        have e := Nat.two_dvd_centralBinom_of_one_le (n := m/2) (by omega)
        simpa only [Nat.centralBinom_eq_two_mul_choose,show 2*(m/2)=m by omega] using e
      rw [Nat.choose_zero_right,one_mul,Nat.mod_eq_zero_of_dvd cent] at luc
      rw [luc]
      constructor
      · omega
      · rintro ⟨k,hk⟩
        cases k with
        | zero => simp at hk; omega
        | succ k => rw [pow_succ] at hk; omega
    · have par' : m%2=1 := by omega
      rw [par',Nat.choose_self,one_mul] at luc
      have eqm : m=2*(m/2)+1 := by omega
      rw [luc,show m.choose (m/2) = (2*(m/2)+1).choose (m/2) from congrArg (fun t => t.choose (m/2)) eqm,
        ih (m/2) (by omega)]
      constructor
      · rintro ⟨j,hj⟩
        exact ⟨j+1,by rw [pow_succ]; omega⟩
      · rintro ⟨k,hk⟩
        cases k with
        | zero => simp at hk; omega
        | succ j => exact ⟨j,by rw [pow_succ] at hk; omega⟩

private theorem inner_four (n : ℕ) :
    OMA.S_oeis_a337247.inner n ≡ ((n+2*n).choose (2*n) * (2*n).choose n : ℕ) [ZMOD 4] := by
  unfold OMA.S_oeis_a337247.inner
  rw [Finset.sum_range_succ]
  have rest : (4:ℤ) ∣ ∑ j ∈ Finset.range n,
      ((n.choose j * (n+2*j).choose (2*j) * (2*j).choose j : ℕ) : ℤ)*(-20:ℤ)^(n-j) := by
    apply Finset.dvd_sum
    intro j hj
    have e : 1≤n-j := by have := Finset.mem_range.mp hj; omega
    exact dvd_mul_of_dvd_right ((show (4:ℤ) ∣ -20 by decide).trans (dvd_pow_self _ (by omega))) _
  have h := Int.modEq_zero_iff_dvd.mpr rest
  simpa using h.add_right ((((n+2*n).choose (2*n) * (2*n).choose n : ℕ) : ℤ))

theorem inner_half (n : ℕ) (hn : 0<n) :
    ∃ t : ℤ, OMA.S_oeis_a337247.inner n = 2*t ∧ (Odd t ↔ ∃ k : ℕ, n=2^k) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let M := (m+1+2*(m+1)).choose (2*(m+1))
  let C := (2*m+1).choose m
  have four := (Int.modEq_iff_dvd.mp (inner_four (m+1)))
  have e := half_central m
  change (2*(m+1)).choose (m+1) = 2*C at e
  change (4:ℤ) ∣ ((M * ((2*(m+1)).choose (m+1)) : ℕ) : ℤ) - OMA.S_oeis_a337247.inner (m+1) at four
  obtain ⟨z,hz⟩ := four
  rw [e] at hz
  push_cast at hz
  refine ⟨(M:ℤ)*C-2*z,by linarith only [hz],?_⟩
  have hc := half_parity m
  change C%2=1 ↔ _ at hc
  constructor
  · intro h
    apply hc.mp
    by_contra! he
    have ev : Even C := Nat.even_iff.mpr (by omega)
    obtain ⟨u,hu⟩ := ev
    rw [hu] at h
    obtain ⟨v,hv⟩ := h
    push_cast at hv
    have impossible : 2*((M:ℤ)*u-z-v)=1 := by linarith only [hv]
    omega
  · rintro ⟨k,hk⟩
    change m+1=2^k at hk
    have cm := hc.mpr ⟨k,hk⟩
    have luc := Choose.choose_pow_mul_pow_mul_modEq_choose_nat (p := 2) (k := k) (a := 3) (b := 2)
    have mm : M%2=1 := by
      dsimp [M]
      rw [hk,show 2^k+2*2^k=2^k*3 by ring, mul_comm 2 (2^k)]
      exact luc
    obtain ⟨u,hu⟩ := Nat.odd_iff.mpr mm
    obtain ⟨v,hv⟩ := Nat.odd_iff.mpr cm
    refine ⟨2*(u:ℤ)*v+u+v-z,?_⟩
    rw [hu,hv]
    push_cast
    ring

private def term (n k : ℕ) : ℤ :=
  (-1:ℤ)^k*(4*k+1)*160^(n-1-k)*((2*k).choose k : ℤ)*OMA.S_oeis_a337247.inner k

private theorem recurrence (n : ℕ) (hn : 0 < n) :
    2*(2*(n:ℚ)+1)*a (n+1) = 160*n*a n+(-1:ℚ)^n*(4*n+1)*OMA.S_oeis_a337247.inner n := by
  have hs : (∑ k ∈ Finset.range (n+1), term (n+1) k) =
      160*(∑ k ∈ Finset.range n, term n k) +
      (-1:ℤ)^n*(4*n+1)*((2*n).choose n : ℤ)*OMA.S_oeis_a337247.inner n := by
    rw [Finset.sum_range_succ,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro k hk
      have h := Finset.mem_range.mp hk
      simp only [term,show n+1-1-k=(n-1-k)+1 by omega,pow_succ]
      ring
    · simp [term]
  have hq := congrArg (fun z : ℤ => (z : ℚ)) hs
  push_cast at hq
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : (((2*n).choose n : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : n≤2*n)).ne'
  have hden := Nat.succ_mul_centralBinom_succ n
  simp only [Nat.centralBinom_eq_two_mul_choose] at hden
  have hd := congrArg (fun z : ℕ => (z:ℚ)) hden
  push_cast at hd
  unfold a
  change 2*(2*(n:ℚ)+1)*((↑(∑ k ∈ Finset.range (n+1), term (n+1) k) : ℚ) /
    (↑(n+1) * ((2*(n+1)).choose (n+1) : ℚ))) =
    160*n*((↑(∑ k ∈ Finset.range n, term n k) : ℚ) /
    (↑n*((2*n).choose n : ℚ))) + _
  push_cast
  rw [hd]
  rw [hq]
  field_simp

theorem odd_representation (n : ℕ) (hn : 1<n) :
    ∃ d : ℕ, Odd d ∧ ∃ z : ℤ, (d:ℚ)*a n = z ∧
      (Odd z ↔ ∃ k : ℕ, n=2^k+1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨1,by decide,25,?_,iff_of_true (by decide) ⟨0,rfl⟩⟩
    norm_num [a,OMA.S_oeis_a337247.inner,Finset.sum_range_succ,Nat.choose]
  | succ n hn ih =>
    obtain ⟨d,hd,z,hz,_⟩ := ih
    obtain ⟨t,ht,hp⟩ := inner_half n (by omega)
    let u : ℤ := (-1:ℤ)^n*(4*n+1)*d
    have hu : Odd u := by
      dsimp [u]
      apply Odd.mul _ (by exact_mod_cast hd)
      exact Odd.mul ((show Odd (-1:ℤ) by decide).pow) ⟨2*n,by ring⟩
    have hrec := recurrence n (by omega)
    have htq := congrArg (fun i : ℤ => (i:ℚ)) ht
    push_cast at htq
    rw [htq] at hrec
    refine ⟨(2*n+1)*d,Odd.mul (show Odd (2*n+1) from ⟨n,rfl⟩) hd,80*n*z+u*t,?_,?_⟩
    · dsimp [u]
      push_cast
      linear_combination (d:ℚ)/2 * hrec + 80*(n:ℚ)*hz
    · have evenPart : Even (80*(n:ℤ)*z) := ⟨40*n*z,by ring⟩
      simp only [Int.odd_add',evenPart,iff_true,Int.odd_mul,hu,true_and,hp]
      constructor <;> rintro ⟨k,h⟩ <;> exact ⟨k,by omega⟩


/-- At the first power of a prime dividing the next odd recurrence denominator,
the integer numerator vanishes modulo that prime. -/
def H1 : Prop := ∀ n : ℕ, 1<n → ∀ z : ℤ, OMA.S_oeis_a337247.a n=z →
  ∀ p : ℕ, p.Prime → p ∣ 2*n+1 →
    (p:ℤ) ∣ 80*(n:ℤ)*z+(-1:ℤ)^n*(4*n+1)*(OMA.S_oeis_a337247.inner n/2)

/-- Cancellation lifts through each further prime power present in that denominator. -/
def H2 : Prop := ∀ n : ℕ, 1<n → ∀ z : ℤ, OMA.S_oeis_a337247.a n=z →
  ∀ p k : ℕ, p.Prime → 0<k → p^(k+1) ∣ 2*n+1 →
    (p:ℤ)^k ∣ 80*(n:ℤ)*z+(-1:ℤ)^n*(4*n+1)*(OMA.S_oeis_a337247.inner n/2) →
    (p:ℤ)^(k+1) ∣ 80*(n:ℤ)*z+(-1:ℤ)^n*(4*n+1)*(OMA.S_oeis_a337247.inner n/2)

theorem integer_step (base : H1) (lift : H2) (n : ℕ) (hn : 1<n)
    (z : ℤ) (hz : a n=z) : ∃ y : ℤ, a (n+1)=y := by
  let W : ℤ := 80*(n:ℤ)*z+(-1:ℤ)^n*(4*n+1)*(OMA.S_oeis_a337247.inner n/2)
  have whole : 2*n+1 ∣ W.natAbs := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p k hp
    induction k with
    | zero => simp
    | succ k ih =>
      intro dv
      rw [←Int.natCast_dvd]
      push_cast
      cases k with
      | zero => simpa only [Nat.zero_add,pow_one,W] using base n hn z hz p hp (by simpa only [Nat.zero_add,pow_one] using dv)
      | succ j =>
        apply lift n hn z hz p (j+1) hp (by omega) dv
        have small := ih ((pow_dvd_pow p (by omega : j+1≤j+1+1)).trans dv)
        exact_mod_cast Int.natCast_dvd.mpr small
  obtain ⟨y,hy⟩ := Int.natCast_dvd.mpr whole
  obtain ⟨t,ht,_⟩ := inner_half n (by omega)
  have half : OMA.S_oeis_a337247.inner n/2=t := by rw [ht]; omega
  have hr := recurrence n (by omega)
  rw [hz,ht] at hr
  push_cast at hr
  have he := congrArg (fun s : ℤ => (s:ℚ)) hy
  dsimp [W] at he
  rw [half] at he
  push_cast at he
  refine ⟨y,?_⟩
  apply (mul_left_cancel₀ (show 2*(2*(n:ℚ)+1)≠0 by positivity))
  linear_combination hr+2*he

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a337247.main := by
  intro base lift n hn
  have integral : ∀ k : ℕ, 1<k → ∃ z : ℤ, a k=z := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact ⟨25,by norm_num [a,OMA.S_oeis_a337247.inner,Finset.sum_range_succ,Nat.choose]⟩
    | succ k hk ih => obtain ⟨z,hz⟩ := ih; exact integer_step base lift k hk z hz
  obtain ⟨z,hz⟩ := integral n hn
  have pos := A337247Pos.positivity n hn
  rw [hz] at pos
  have ip : 0<z := by exact_mod_cast pos
  obtain ⟨d,hd,v,hv,hpar⟩ := odd_representation n hn
  rw [hz] at hv
  have e : (d:ℤ)*z=v := by exact_mod_cast hv
  have dodd : Odd (d:ℤ) := by exact_mod_cast hd
  simp only [←e,Int.odd_mul,dodd,true_and] at hpar
  refine ⟨z.toNat,by omega,hz.trans ?_,?_⟩
  · rw [←Int.cast_natCast,Int.toNat_of_nonneg ip.le]
  · convert hpar using 1
    have convertOdd : Odd (z.toNat : ℤ) ↔ Odd z := by rw [Int.toNat_of_nonneg ip.le]
    exact_mod_cast convertOdd

end OMA.R_oeis_a337247_R1
