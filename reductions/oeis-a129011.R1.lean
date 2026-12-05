import OMAStatements.S_oeis_a129011

-- Reduction of Churchhouse's question, OEIS A129011, by @masmt555.
-- The sufficiently-large result for fixed powers below 3/2 is due to
-- S. V. Konyagin, An Additive Problem with Fractional Powers (2003),
-- DOI 10.4213/mzm626. The explicit bound and the proof below use
-- elementary tangent inequalities and discrete lattice paths.

namespace Churchhouse
open OMA.S_oeis_a129011

theorem fourth_thirds (x : ℝ) (hx : 0≤x) : (x^(1/3:ℝ))^4 = x^(4/3:ℝ) := by
  rw [← Real.rpow_mul_natCast hx]; norm_num

theorem cube_of_third (x : ℝ) (hx : 0≤x) : (x^(1/3:ℝ))^3=x := by
  rw [← Real.rpow_mul_natCast hx]; norm_num

theorem floor_formula (i k : ℕ) : a i=k ↔ k^3 ≤ i^4 ∧ i^4 < (k+1)^3 := by
  rw [a,Nat.floor_eq_iff (by positivity)]
  have E : ((i:ℝ)^(4/3:ℝ))^3=(i:ℝ)^4 := by
    rw [←Real.rpow_mul_natCast (by positivity)]
    norm_num
  have h1 : (k:ℝ) ≤ (i:ℝ)^(4/3:ℝ) ↔ (k:ℝ)^3 ≤ (i:ℝ)^4 := by
    rw [←E, pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3≠0)]
  have h2 : (i:ℝ)^(4/3:ℝ) < (k:ℝ)+1 ↔ (i:ℝ)^4 < ((k:ℝ)+1)^3 := by
    rw [←E,pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3≠0)]
  rw [h1,h2]; norm_cast

theorem tangent {x y : ℝ} (hx : 0≤x) (hxy : x≤y) :
    4*x^(1/3:ℝ)*(y-x) ≤ 3*(y^(4/3:ℝ)-x^(4/3:ℝ)) ∧
    3*(y^(4/3:ℝ)-x^(4/3:ℝ)) ≤ 4*y^(1/3:ℝ)*(y-x) := by
  have hy := hx.trans hxy
  let u := y^(1/3:ℝ)
  let v := x^(1/3:ℝ)
  have eu : u^3=y := cube_of_third y hy
  have ev : v^3=x := cube_of_third x hx
  have up : 0≤u := Real.rpow_nonneg hy _
  have vp : 0≤v := Real.rpow_nonneg hx _
  rw [←fourth_thirds x hx,←fourth_thirds y hy]
  change 4*v*(y-x) ≤ 3*(u^4-v^4) ∧ 3*(u^4-v^4) ≤ 4*u*(y-x)
  rw [←eu,←ev]
  constructor
  · nlinarith only [mul_nonneg (sq_nonneg (u-v)) (show 0≤3*u^2+2*u*v+v^2 by positivity)]
  · nlinarith only [mul_nonneg (sq_nonneg (u-v)) (show 0≤u^2+2*u*v+3*v^2 by positivity)]

theorem increment_upper {s x k : ℕ} (h : 64*k^3*(x+k) ≤ 27*s^3) :
    a (x+k) ≤ a x+s := by
  have E := (tangent (x:=(x:ℝ)) (y:=((x+k:ℕ):ℝ)) (by positivity) (by exact_mod_cast Nat.le_add_right x k)).2
  have hs : 4*(k:ℝ)*(((x+k:ℕ):ℝ)^(1/3:ℝ))≤3*s := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3≠0)).mp
    rw [mul_pow,cube_of_third _ (by positivity),mul_pow,mul_pow]
    norm_num
    exact_mod_cast h
  unfold a
  rw [←Nat.floor_add_natCast (by positivity)]
  apply Nat.floor_mono
  push_cast at E hs ⊢
  linarith only [E,hs]

theorem increment_lower {s x : ℕ} (h : 27*s^3 ≤ 64*x) : a x+s ≤ a (x+1) := by
  have E := (tangent (x:=(x:ℝ)) (y:=((x+1:ℕ):ℝ)) (by positivity) (by exact_mod_cast Nat.le_add_right x 1)).1
  have hs : 3*(s:ℝ) ≤ 4*(x:ℝ)^(1/3:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3≠0)).mp
    rw [mul_pow,mul_pow,cube_of_third _ (by positivity)]
    norm_num
    exact_mod_cast h
  unfold a
  rw [←Nat.floor_add_natCast (by positivity)]
  apply Nat.floor_mono
  push_cast at E ⊢
  linarith only [E,hs]

theorem discrete_cover (f : ℕ→ℕ) (t N : ℕ) (lo : f 0 ≤ N) (hi : N ≤ f t)
    (walk : ∀ i<t, f (i+1) ≤ f i+1) : ∃ i≤t, f i=N := by
  induction t with
  | zero => exact ⟨0,le_rfl,le_antisymm lo hi⟩
  | succ t ih =>
    by_cases old : N≤f t
    · obtain ⟨i,b,e⟩ := ih old (fun j hj => walk j (by omega))
      exact ⟨i,by omega,e⟩
    · exact ⟨t+1,le_rfl,by have := walk t (by omega); omega⟩

theorem interval_cover (x y k t s N : ℕ) (ht : t≤y)
    (hu : 64*k^3*(x+k*t) ≤ 27*(s+1)^3) (hl : 27*s^3 ≤ 64*(y-t))
    (start : a x+a y≤N) (finish : N≤a (x+k*t)+a (y-t)) :
    ∃ i j, a i+a j=N := by
  let f (i : ℕ) := a (x+k*i)+a (y-i)
  obtain ⟨i,hi,e⟩ := discrete_cover f t N (by simpa [f] using start) finish (by
    intro j hj
    have e : x+k*(j+1)=(x+k*j)+k := by ring
    have I : 64*k^3*(x+k*j+k) ≤27*(s+1)^3 := by
      rw [←e]
      exact (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)).trans hu
    have J : 27*s^3≤64*(y-(j+1)) := hl.trans (Nat.mul_le_mul_left _ (by omega))
    have upper := increment_upper I
    have lower := increment_lower J
    have e' : y-(j+1)+1=y-j := by omega
    rw [e'] at lower
    dsimp [f]
    rw [e]
    omega)
  exact ⟨x+k*i,y-i,e⟩

end Churchhouse

namespace Churchhouse
open OMA.S_oeis_a129011

theorem drift (x y k t s d : ℕ) (ht : t≤y) (hd : 8*(d+2)≤t)
    (hx : 27*(16*s+13)^3 ≤ (64*k)^3*x)
    (hy : 64^3*y ≤ 27*(16*s+11)^3) :
    a x+a y+d ≤ a (x+k*t)+a (y-t) := by
  have low : (3:ℝ)*(16*s+13) ≤ 64*(k:ℝ)*(x:ℝ)^(1/3:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3≠0)).mp
    rw [mul_pow,mul_pow,cube_of_third _ (by positivity)]
    norm_num
    exact_mod_cast hx
  have high : 64*(y:ℝ)^(1/3:ℝ) ≤ (3:ℝ)*(16*s+11) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3≠0)).mp
    rw [mul_pow,mul_pow,cube_of_third _ (by positivity)]
    norm_num
    exact_mod_cast hy
  have E := (tangent (x:=(x:ℝ)) (y:=((x+k*t:ℕ):ℝ)) (by positivity) (by exact_mod_cast Nat.le_add_right x (k*t))).1
  have F := (tangent (x:=((y-t:ℕ):ℝ)) (y:=(y:ℝ)) (by positivity) (by exact_mod_cast Nat.sub_le y t)).2
  have get {r : ℕ} : (a r:ℝ)≤(r:ℝ)^(4/3:ℝ) ∧ (r:ℝ)^(4/3:ℝ)<(a r:ℝ)+1 :=
    ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩
  have up := (get (r:=x+k*t)).2
  have dn := (get (r:=y-t)).2
  have a0 := (get (r:=x)).1
  have b0 := (get (r:=y)).1
  have df : 8*((d:ℝ)+2)≤t := by exact_mod_cast hd
  have castSub : ((y-t:ℕ):ℝ)=(y:ℝ)-t := Nat.cast_sub ht
  rw [castSub] at F dn
  push_cast at E up
  have t0 := (Nat.cast_nonneg t : 0≤(t:ℝ))
  have W := mul_le_mul_of_nonneg_right low t0
  have V := mul_le_mul_of_nonneg_right high t0
  exact_mod_cast (show (a x:ℝ)+a y+d ≤ a (x+k*t)+a (y-t) from by
    linarith only [E,F,W,V,up,dn,a0,b0,df])

theorem row_cover (x0 x1 y k t s d : ℕ) (xx : x0≤x1) (ty : t≤y) (dd : 8*(d+2)≤t)
    (lo : 27*(16*s+13)^3 ≤ (64*k)^3*x0) (hi : 64^3*y ≤ 27*(16*s+11)^3)
    (eu : 64*k^3*(x1+k*t) ≤ 27*(s+1)^3) (el : 27*s^3≤64*(y-t))
    (ex : 64*(x1+1)≤27*d^3) {N : ℕ} (n0 : a x0+a y≤N) (n1 : N≤a x1+a y) :
    ∃ i j, a i+a j=N := by
  induction x1,xx using Nat.le_induction with
  | base => exact ⟨x0,y,by omega⟩
  | succ m hm ih =>
    by_cases done : N≤a m+a y
    · exact ih (by exact (Nat.mul_le_mul_left _ (by omega)).trans eu) (by omega) done
    · have e : 64*(m+1) ≤ 27*d^3 := by omega
      have inc := increment_upper (x:=m) (k:=1) (s:=d) (by simpa using e)
      have L := drift m y k t s d ty dd (lo.trans (Nat.mul_le_mul_left _ hm)) hi
      exact interval_cover m y k t s N ty ((Nat.mul_le_mul_left _ (by omega)).trans eu)
        el (by omega) (by omega)

theorem box_cover (x0 x1 y0 y1 k t s d : ℕ) (xx : x0≤x1) (yy : y0≤y1)
    (ty : t≤y0) (dd : 8*(d+2)≤t)
    (lo : 27*(16*s+13)^3 ≤ (64*k)^3*x0) (hi : 64^3*y1 ≤ 27*(16*s+11)^3)
    (eu : 64*k^3*(x1+k*t) ≤ 27*(s+1)^3) (el : 27*s^3≤64*(y0-t))
    (ex : 64*(x1+1)≤27*d^3) (span : a x0+(s+1)≤a x1)
    {N : ℕ} (n0 : a x0+a y0≤N) (n1 : N≤a x1+a y1) :
    ∃ i j, a i+a j=N := by
  induction y1,yy using Nat.le_induction with
  | base => exact row_cover x0 x1 y0 k t s d xx ty dd lo hi eu el ex n0 n1
  | succ m hm ih =>
    by_cases done : N≤a x1+a m
    · apply ih (by exact (Nat.mul_le_mul_left _ (by omega)).trans hi) done
    · have hw : 64*(m+1)≤27*(s+1)^3 := by
        have h := hi
        have v : 16*s+11≤16*(s+1) := by omega
        have vv := Nat.pow_le_pow_left v 3
        nlinarith only [h,vv]
      have inc := increment_upper (x:=m) (k:=1) (s:=s+1) (by simpa using hw)
      exact row_cover x0 x1 (m+1) k t s d xx (by omega) dd lo hi eu
        (el.trans (Nat.mul_le_mul_left _ (by omega))) ex (by omega) n1

end Churchhouse

namespace Churchhouse
open OMA.S_oeis_a129011

theorem ceil_enclose (a b : ℕ) (hb : 0 < b) :
    a ≤ b*((a+b-1)/b) ∧ b*((a+b-1)/b) ≤ a+b := by
  have hu := Nat.mod_add_div (a+b-1) b
  have hm := Nat.mod_lt (a+b-1) hb
  omega

theorem floor_model_up {x p d : ℕ} (h : d^3*x ≤ p^3) : d^4*a x ≤ p^4 := by
  have rr := cube_of_third (x:ℝ) (by positivity)
  have sl : (d:ℝ)*(x:ℝ)^(1/3:ℝ) ≤ p := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3≠0)).mp
    rw [mul_pow,rr]
    exact_mod_cast h
  have v := pow_le_pow_left₀ (by positivity) sl 4
  rw [mul_pow,fourth_thirds _ (by positivity)] at v
  have aw : (a x:ℝ) ≤ (x:ℝ)^(4/3:ℝ) := Nat.floor_le (by positivity)
  exact_mod_cast (mul_le_mul_of_nonneg_left aw (by positivity : 0 ≤ (d:ℝ)^4)).trans v

theorem floor_model_low {x p d : ℕ} (hd : 0<d) (h : p^3 ≤ d^3*x) : p^4 < d^4*(a x+1) := by
  have rr := cube_of_third (x:ℝ) (by positivity)
  have sl : (p:ℝ) ≤ d*(x:ℝ)^(1/3:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3≠0)).mp
    rw [mul_pow,rr]
    exact_mod_cast h
  have v := pow_le_pow_left₀ (by positivity) sl 4
  rw [mul_pow,fourth_thirds _ (by positivity)] at v
  have aw : (x:ℝ)^(4/3:ℝ)<(a x:ℝ)+1 := Nat.lt_floor_add_one _
  exact_mod_cast v.trans_lt (mul_lt_mul_of_pos_left aw (by positivity : 0<(d:ℝ)^4))

theorem span_four_k {x s k : ℕ} (hs : 1 ≤ s) (h : 27*(16*s+13)^3 ≤ (64*k)^3*x) :
    a x+(s+1) ≤ a (x+4*k) := by
  have low : (3:ℝ)*(16*s+13) ≤ 64*(k:ℝ)*(x:ℝ)^(1/3:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3≠0)).mp
    rw [mul_pow,mul_pow,cube_of_third _ (by positivity)]
    norm_num
    exact_mod_cast h
  have E := (tangent (x:=(x:ℝ)) (y:=((x+4*k:ℕ):ℝ)) (by positivity) (by exact_mod_cast Nat.le_add_right x (4*k))).1
  have ax : (a x:ℝ) ≤ (x:ℝ)^(4/3:ℝ) := Nat.floor_le (by positivity)
  have au : ((x+4*k:ℕ):ℝ)^(4/3:ℝ)<(a (x+4*k):ℝ)+1 := Nat.lt_floor_add_one _
  push_cast at E au
  have s0 : (1:ℝ) ≤ s := by exact_mod_cast hs
  exact_mod_cast (show (a x:ℝ)+(s+1) ≤ a (x+4*k) from by linarith only [E,ax,au,low,s0])

theorem param_bounds {k s : ℕ} (hk : 2 ≤ k) (hs : 36*k^3 ≤ s) :
    27*(16*s+13)^3+(64*k)^3*(1+4*k+8*s+32*k) ≤ 4096*27*(s+1)^3 ∧
    512*(27*s^3+64*(1+8*(s+4))) ≤ 27*(8*s+1)^3 ∧
    8*27*(8*s+5)^3+64^3 ≤ 27*(16*s+11)^3 ∧
    27*(8*s+1)^3 ≤ 27*(8*s+5)^3 ∧
    4096*(s+1)^4+k^4*(8*s+1)^4 ≤ 16*(1+k^4)*(4*s+1)^4 ∧
    2097152+81*256*(2*s+1)^4 ≤ 81*(8*s+5)^4 := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hk
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring_nf <;> omega

theorem band {N k s : ℕ} (hk : 2 ≤ k) (hs : 36*k^3 ≤ s)
    (NL : 81*(1+k^4)*(4*s+1)^4 ≤ 65536*k^4*N)
    (NU : 4096*k^4*N ≤ 81*(1+k^4)*(2*s+1)^4) : ∃ i j, a i+a j=N := by
  let D := (64*k)^3
  let A := 27*(16*s+13)^3
  let x := (A+D-1)/D
  let d := s/k+2
  let t := 8*(d+2)
  let y := (27*s^3+63)/64+t
  let z := 27*(16*s+11)^3/64^3
  have kp : 0<k := by omega
  have s1 : 1 ≤ s := by have : 1 ≤ k^3 := Nat.one_le_pow _ _ kp; omega
  have bounds := param_bounds hk hs
  obtain ⟨B1,B2,B3,B4,B5,B6⟩ := bounds
  obtain ⟨xlo,xhi⟩ := ceil_enclose A D (by dsimp [D]; positivity)
  change A ≤ D*x at xlo
  change D*x ≤ A+D at xhi
  obtain ⟨ylo,yhi⟩ := ceil_enclose (27*s^3) 64 (by decide)
  have yeq : 27*s^3+64-1=27*s^3+63 := by omega
  rw [yeq] at ylo yhi
  have z1 := Nat.mod_add_div (27*(16*s+11)^3) (64^3)
  have z2 := Nat.mod_lt (27*(16*s+11)^3) (by decide : 0<64^3)
  change _+64^3*z=_ at z1
  have q1 := Nat.mod_add_div s k
  have q2 := Nat.mod_lt s kp
  have q3 : s/k ≤ s := Nat.div_le_self _ _
  have kd : s+1 ≤ k*d := by dsimp [d]; rw [Nat.mul_add]; omega
  have kt : k*t ≤ 8*s+32*k := by dsimp [t,d]; nlinarith only [q1, Nat.zero_le (s%k)]
  have tt : t ≤ 8*(s+4) := by dsimp [t,d]; omega
  have yt : t ≤ y := by dsimp [y]; omega
  have hE : 64*k^3*(x+4*k+k*t) ≤ 27*(s+1)^3 := by
    have S := Nat.mul_le_mul_left D kt
    dsimp [D,A] at xhi S
    nlinarith only [xhi,S,B1]
  have yB : 32^3*y ≤ (3*(8*s+1))^3 := by
    dsimp [y]
    nlinarith only [yhi,tt,B2]
  have zB : (3*(8*s+5))^3 ≤ 32^3*z := by
    nlinarith only [z1,z2,B3]
  have yz : y ≤ z := by nlinarith only [yB,zB,B4]
  have hD : 64*(x+4*k+1) ≤ 27*d^3 := by
    have W := Nat.pow_le_pow_left kd 3
    have ht : 1 ≤ k*t := by dsimp [t,d]; exact Nat.succ_le_of_lt (by positivity)
    have M := Nat.mul_le_mul_left (64*k^3) (show x+4*k+1 ≤ x+4*k+k*t by omega)
    exact Nat.le_of_mul_le_mul_left (c:=k^3) (by nlinarith only [M,hE,W]) (by positivity)
  apply box_cover x (x+4*k) y z k t s d (by omega) yz yt (by rfl) xlo (by omega)
    hE (by dsimp [y]; simpa using ylo) hD (span_four_k s1 xlo)
  · have X := floor_model_up (x:=x) (p:=3*(s+1)) (d:=4*k) (by have vv := (Nat.mul_le_mul_left (64*k^3) (show x ≤ x+4*k+k*t by omega)).trans hE; nlinarith only [vv])
    have Y := floor_model_up yB
    have Y1 := Nat.mul_le_mul_left (k^4) Y
    have S := Nat.mul_le_mul_left 81 B5
    apply Nat.le_of_mul_le_mul_left (c:=k^4) _ (by positivity)
    nlinarith only [X,Y1,S,NL]
  · have X := floor_model_low (x:=x+4*k) (p:=3*(2*s+1)) (d:=8*k) (by positivity) (by
      dsimp [A,D] at xlo
      have Q : (16*s+8)^3 ≤ (16*s+13)^3 := Nat.pow_le_pow_left (by omega) 3
      nlinarith only [xlo,Q,Nat.zero_le (k^4)])
    have Y := floor_model_low (d:=32) (by decide) zB
    have Y1 := Nat.mul_lt_mul_of_pos_left Y (show 0<k^4 by positivity)
    have Diff := Nat.mul_le_mul_left (k^4) B6
    apply Nat.le_of_mul_le_mul_left (c:=k^4) _ (by positivity)
    nlinarith only [X,Y1,Diff,NU]
end Churchhouse

namespace Churchhouse

theorem fourth_sandwich {b T x y : ℝ} (hb : 1 ≤ b) (hT : 0 ≤ T) (hx : 0 ≤ x)
    (L : 4*b*x ≤ (4*b-1)*T) (U : (4*b+3)*T ≤ 4*(b+1)*y) :
    (b+1)*x^4 ≤ b*T^4 ∧ b*T^4 ≤ (b+1)*y^4 := by
  have bp : 0<b := by linarith
  have LL : (b+1)*(4*b-1)^4 ≤ b*(4*b)^4 := by
    obtain ⟨v,hv,e⟩ : ∃ v:ℝ, 0≤v ∧ b=1+v := ⟨b-1,by linarith,by ring⟩
    rw [e]
    apply sub_nonneg.mp
    ring_nf
    positivity
  have UU : b*(4*(b+1))^4 ≤ (b+1)*(4*b+3)^4 := by
    apply sub_nonneg.mp
    ring_nf
    positivity
  constructor
  · apply le_of_mul_le_mul_left (a:=(4*b)^4) _ (by positivity)
    calc
      _ = (b+1)*(4*b*x)^4 := by ring
      _ ≤ (b+1)*((4*b-1)*T)^4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) L 4) (by positivity)
      _ = ((b+1)*(4*b-1)^4)*T^4 := by ring
      _ ≤ _ := by simpa only [mul_assoc,mul_comm,mul_left_comm] using mul_le_mul_of_nonneg_right LL (by positivity : 0≤T^4)
  · apply le_of_mul_le_mul_left (a:=(4*(b+1))^4) _ (by positivity)
    calc
      _ = (b*(4*(b+1))^4)*T^4 := by ring
      _ ≤ ((b+1)*(4*b+3)^4)*T^4 := mul_le_mul_of_nonneg_right UU (by positivity)
      _ = (b+1)*((4*b+3)*T)^4 := by ring
      _ ≤ (b+1)*(4*(b+1)*y)^4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) U 4) (by positivity)
      _ = _ := by ring

theorem choice (T : ℝ) (hT : 1390896≤T) :
    ∃ k s : ℕ, 2≤k ∧ 36*k^3 ≤ s ∧
      (((k:ℝ)^4+1)*((s:ℝ)+1/4)^4 ≤ (k:ℝ)^4*T^4) ∧
      ((k:ℝ)^4*T^4 ≤ ((k:ℝ)^4+1)*((s:ℝ)+1/2)^4) := by
  have T0 : 0 ≤ T := by linarith
  let s := ⌊T-47/64⌋₊
  have ss : ((s:ℝ)+47/64) ≤ T ∧ T < (s:ℝ)+111/64 := by
    have aa := Nat.floor_le (show 0 ≤ T-47/64 by linarith)
    have bb := Nat.lt_floor_add_one (T-47/64)
    change (s:ℝ) ≤ _ at aa
    change _ < (s:ℝ)+1 at bb
    constructor <;> linarith
  let e := T-s-1/4
  have ep : 31/64≤e ∧ e<95/64 := by dsimp [e]; constructor <;> linarith
  have ex : ∃ j:ℕ, T≤4*e*(j:ℝ)^4 := by
    obtain ⟨j,hj⟩ := exists_nat_gt T
    refine ⟨j,?_⟩
    have jp : 1≤(j:ℝ) := by linarith
    have pow := le_self_pow₀ jp (by decide : 4≠0)
    nlinarith [mul_nonneg (show 0≤4*e-1 by linarith) (sq_nonneg ((j:ℝ)^2))]
  let k := Nat.find ex
  have above := Nat.find_spec ex
  change T≤4*e*(k:ℝ)^4 at above
  have hk : 23≤k := by
    by_contra! hk
    have he : (k:ℝ)≤22 := by exact_mod_cast (show k≤22 by omega)
    have w := pow_le_pow_left₀ (Nat.cast_nonneg k) he 4
    nlinarith only [above,hT, w, mul_nonneg (show 0≤95/64-e by linarith) (sq_nonneg ((k:ℝ)^2))]
  have prev := Nat.find_min ex (m:=k-1) (show k-1<k by omega)
  push Not at prev
  have kd : ((k-1:ℕ):ℝ)=(k:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤k)]; simp
  rw [kd] at prev
  have kr : 23≤(k:ℝ) := by exact_mod_cast hk
  have polynomial : (36:ℝ)*(k:ℝ)^3+2≤(31/16)*((k:ℝ)-1)^4 ∧
      6*((k:ℝ)^4+1-((k:ℝ)-1)^4)≤(k:ℝ)^4+1 := by
    obtain ⟨v,hv,hv'⟩ : ∃ v:ℝ, 0≤v ∧ (k:ℝ)=23+v := ⟨(k:ℝ)-23,by linarith,by ring⟩
    rw [hv']
    constructor <;> apply sub_nonneg.mp <;> ring_nf <;> positivity
  have wide : 36*(k:ℝ)^3 ≤ s := by
    nlinarith only [ss.2,prev,polynomial.1,mul_nonneg (show 0≤4*e-31/16 by linarith) (sq_nonneg (((k:ℝ)-1)^2))]
  refine ⟨k,s,by omega,by exact_mod_cast wide,?_⟩
  apply fourth_sandwich (by exact one_le_pow₀ (by linarith : 1≤(k:ℝ))) T0 (by positivity)
  · dsimp [e] at above
    nlinarith only [above, sq_nonneg ((k:ℝ)^2)]
  · have w : 0≤(k:ℝ)^4+1-((k:ℝ)-1)^4 := by
      have key := pow_le_pow_left₀ (show 0≤(k:ℝ)-1 by linarith) (show (k:ℝ)-1≤k by linarith) 4
      linarith
    have ee := mul_nonneg (show 0≤3/2-e by linarith) w
    dsimp [e] at ee prev
    nlinarith only [ee,prev,polynomial.2]

end Churchhouse

namespace Churchhouse
open OMA.S_oeis_a129011

theorem all_large {N : ℕ} (large : 2^80 ≤ N) : ∃ i j, a i+a j=N := by
  let R := (N:ℝ)^(1/4:ℝ)
  let T := (4/3:ℝ)*R
  have Rp : 0≤R := Real.rpow_nonneg (by positivity) _
  have nr : R^4=N := by dsimp [R]; rw [←Real.rpow_mul_natCast (by positivity)]; norm_num
  have low : (1048576:ℝ) ≤ R := by
    apply (pow_le_pow_iff_left₀ (by norm_num) Rp (by decide : 4≠0)).mp
    rw [nr]
    have hn : 1048576^4 ≤ N := by
      rw [show (1048576:ℕ)^4=2^80 by decide]
      exact large
    exact_mod_cast hn
  obtain ⟨k,s,hk,hs,hl,hu⟩ := choice T (by dsimp [T]; linarith)
  apply band hk hs
  · exact_mod_cast (show 81*(1+(k:ℝ)^4)*(4*(s:ℝ)+1)^4 ≤ 65536*(k:ℝ)^4*N from by
      dsimp [T] at hl
      rw [mul_pow,nr] at hl
      linarith only [hl])
  · exact_mod_cast (show 4096*(k:ℝ)^4*(N:ℝ) ≤ 81*(1+(k:ℝ)^4)*(2*(s:ℝ)+1)^4 from by
      dsimp [T] at hu
      rw [mul_pow,nr] at hu
      linarith only [hu])

end Churchhouse

namespace Churchhouse
open OMA.S_oeis_a129011

theorem symmetric_gain {x t : ℝ} (ht : 0≤t) (hx : 2*t≤x) :
    (4*((x+t)^(1/3:ℝ)-(x-t)^(1/3:ℝ)))*t ≤
    3*((x+2*t)^(4/3:ℝ)+(x-2*t)^(4/3:ℝ)-2*x^(4/3:ℝ)) := by
  have t1 := (tangent (x:=x+t) (y:=x+2*t) (by linarith) (by linarith)).1
  have t2 := (tangent (x:=x-2*t) (y:=x-t) (by linarith) (by linarith)).2
  have t3 := (tangent (x:=x) (y:=x+t) (by linarith) (by linarith)).1
  have t4 := (tangent (x:=x-t) (y:=x) (by linarith) (by linarith)).2
  linarith only [t1,t2,t3,t4]

theorem diagonal_gain {x u s : ℕ} (ht : 2*u≤x)
    (hu : 64*(x+2*u) ≤ 27*(s+1)^3)
    (hg : 81*(s+1)^2*(2*s+4) ≤ 128*u^2) :
    2*a x+2*(s+1) ≤ a (x+2*u)+a (x-2*u) := by
  let A := ((x:ℝ)+u)^(1/3:ℝ)
  let B := ((x:ℝ)-u)^(1/3:ℝ)
  let S := (3/4:ℝ)*((s:ℝ)+1)
  have ht' : 2*(u:ℝ)≤x := by exact_mod_cast ht
  have u0 := (Nat.cast_nonneg u : 0≤(u:ℝ))
  have A0 : 0≤A := Real.rpow_nonneg (by positivity) _
  have B0 : 0≤B := Real.rpow_nonneg (by linarith) _
  have a3 : A^3=(x:ℝ)+u := cube_of_third _ (by positivity)
  have b3 : B^3=(x:ℝ)-u := cube_of_third _ (by linarith)
  have ba : B≤A := (pow_le_pow_iff_left₀ B0 A0 (by decide : 3≠0)).mp (by rw [a3,b3]; linarith)
  have au : A≤S := by
    apply (pow_le_pow_iff_left₀ A0 (show 0≤S by dsimp [S]; positivity) (by decide : 3≠0)).mp
    have h : 64*((x:ℝ)+2*u)≤27*((s:ℝ)+1)^3 := by exact_mod_cast hu
    rw [a3]; dsimp [S]; linarith only [h,u0]
  have ab : A^2+A*B+B^2 ≤ 3*S^2 := by
    have bs:=ba.trans au
    nlinarith only [mul_self_le_mul_self A0 au,mul_self_le_mul_self B0 bs,
      mul_le_mul au bs B0 (A0.trans au)]
  have change_v : 2*(u:ℝ) ≤ 3*S^2*(A-B) := by
    nlinarith only [mul_le_mul_of_nonneg_right ab (sub_nonneg.mpr ba),a3,b3]
  have diff := symmetric_gain (x:=(x:ℝ)) (t:=(u:ℝ)) u0 ht'
  change 4*(A-B)*(u:ℝ)≤_ at diff
  have gain : 2*(s:ℝ)+4 ≤
      ((x:ℝ)+2*u)^(4/3:ℝ)+((x:ℝ)-2*u)^(4/3:ℝ)-2*(x:ℝ)^(4/3:ℝ) := by
    apply le_of_mul_le_mul_left (a:=81*((s:ℝ)+1)^2) _ (by positivity)
    have h : 81*((s:ℝ)+1)^2*(2*s+4) ≤ 128*(u:ℝ)^2 := by exact_mod_cast hg
    dsimp [S] at change_v
    nlinarith only [h,mul_le_mul_of_nonneg_right change_v u0,
      mul_le_mul_of_nonneg_right diff (show 0≤((s:ℝ)+1)^2 by positivity)]
  have L : (a x:ℝ)≤(x:ℝ)^(4/3:ℝ) := Nat.floor_le (by positivity)
  have R1 : (((x+2*u:ℕ):ℝ))^(4/3:ℝ)<(a (x+2*u):ℝ)+1 := Nat.lt_floor_add_one _
  have R2 : (((x-2*u:ℕ):ℝ))^(4/3:ℝ)<(a (x-2*u):ℝ)+1 := Nat.lt_floor_add_one _
  rw [Nat.cast_sub ht] at R2
  push_cast at R1 R2
  exact_mod_cast (show 2*(a x:ℝ)+2*((s:ℝ)+1) ≤ (a (x+2*u):ℝ)+a (x-2*u) from
    by linarith only [gain,L,R1,R2])

theorem diagonal_cover {x u s N : ℕ} (hu0 : 0<u) (ht : 2*u≤x)
    (lo : 27*s^3 ≤ 64*(x-2*u)) (hi : 64*(x+2*u) ≤ 27*(s+1)^3)
    (gain : 81*(s+1)^2*(2*s+4) ≤ 128*u^2)
    (Nx : 2*a x ≤ N) (Nx' : N < 2*a (x+1)) : ∃ i j, a i+a j=N := by
  have hu : 64*1^3*(x+1)≤27*(s+1)^3 := by omega
  have inc := increment_upper hu
  apply interval_cover x x 1 (2*u) s N ht (by simpa using hi) lo (by omega)
  have d := diagonal_gain ht hi gain
  simpa only [one_mul] using (show N ≤ a (x+2*u)+a (x-2*u) by omega)

end Churchhouse

namespace Churchhouse
open OMA.S_oeis_a129011

theorem self_le_a (m : ℕ) : m ≤ a m := by
  by_contra! h
  obtain ⟨_,b⟩ := (floor_formula m (a m)).mp rfl
  have e := Nat.pow_le_pow_left (show a m+1 ≤ m by omega) 3
  have f : m^3 ≤ m^4 := Nat.pow_le_pow_right (by omega : 0 < m) (by decide)
  omega

theorem centered (N : ℕ) : ∃ m, 2*a m ≤ N ∧ N < 2*a (m+1) := by
  classical
  have ex : ∃ i, N < 2*a i := ⟨N+1,by have := self_le_a (N+1); omega⟩
  let i := Nat.find ex
  have next : N < 2*a i := Nat.find_spec ex
  have zero : a 0=0 := (floor_formula _ _).mpr (by decide)
  have hp : 0 < i := by
    by_contra! e
    have w : i=0 := by omega
    rw [w,zero] at next
    omega
  have old := Nat.find_min ex (m:=i-1) (show i-1 < i by omega)
  exact ⟨i-1,by omega,by simpa [Nat.sub_add_cancel hp] using next⟩

theorem slope_cell (m : ℕ) : ∃ s : ℕ, 27*s^3 ≤ 64*m ∧ 64*m < 27*(s+1)^3 := by
  let s := Nat.nthRoot 3 (64*m/27)
  have h1 : s^3 ≤ 64*m/27 := (Nat.pow_nthRoot_le_iff).mpr (Or.inl (by decide))
  have h2 : 64*m/27  < (s+1)^3 :=
    (Nat.nthRoot_lt_iff (by decide : 3≠0)).mp (Nat.lt_succ_self _)
  refine ⟨s,?_,?_⟩  <;> omega

theorem outside_resonance {N m s : ℕ} (m0 : 2*a m  ≤  N) (m1 : N < 2*a (m+1))
    (hlo : 27*s^3+128*((s+1)*(Nat.sqrt (2*s+4)+1)) ≤ 64*m)
    (hhi : 64*m+128*((s+1)*(Nat.sqrt (2*s+4)+1)) ≤ 27*(s+1)^3) :
    ∃ i j, a i+a j=N := by
  let u := (s+1)*(Nat.sqrt (2*s+4)+1)
  have h := Nat.lt_succ_sqrt' (2*s+4)
  have hh := Nat.mul_le_mul_left ((s+1)^2) (Nat.le_of_lt h)
  have u0 : 0 < u := by dsimp [u]; positivity
  have hu : 2*u ≤ m := by change 27*s^3+128*u ≤ 64*m at hlo; omega
  apply diagonal_cover (s:=s) u0 hu _ _ _ m0 m1
  · change 27*s^3+128*u ≤ 64*m at hlo
    omega
  · change 64*m+128*u ≤ 27*(s+1)^3 at hhi
    omega
  · dsimp [u]
    rw [mul_pow]
    rw [Nat.mul_assoc]
    change _  ≤  _*(Nat.sqrt (2*s+4)+1)^2 at hh
    omega
end Churchhouse

namespace Churchhouse
open OMA.S_oeis_a129011

theorem numeric_eq (i : ℕ) : Nat.nthRoot 3 (i^4)=a i := by
  symm
  apply (floor_formula _ _).mpr
  exact ⟨(Nat.pow_nthRoot_le_iff).mpr (Or.inl (by decide)),
    (Nat.nthRoot_lt_iff (by decide : 3≠0)).mp (Nat.lt_succ_self _)⟩

end Churchhouse

namespace Churchhouse
open OMA.S_oeis_a129011

theorem linear_prefix (N A B : ℕ) :
    let q := fun i : ℕ => Nat.nthRoot 3 (i^4)
    let mask := fun (v k : ℕ) => Nat.rec (motive:=fun _=>ℕ) 0
      (fun i prev => prev ||| (v <<< q i)) k
    (mask (mask 1 B) A) % 2^N=2^N-1 → ∀ n<N, ∃ i j, a i+a j=n := by
  intro q mask check n hn
  have spec {v k b : ℕ} (h : (mask v k).testBit b) :
      ∃ i<k, ∃ j, v.testBit j ∧ a i+j=b := by
    induction k with
    | zero => change (0:ℕ).testBit b = true at h; simp at h
    | succ k ih =>
      change (mask v k ||| (v <<< q k)).testBit b = true at h
      rw [Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · obtain ⟨i,hi,j,hj,e⟩:=ih h
        exact ⟨i,by omega,j,hj,e⟩
      · rw [Nat.testBit_shiftLeft] at h
        simp only [Bool.and_eq_true,decide_eq_true_eq] at h
        have hk : q k=a k := numeric_eq _
        exact ⟨k,by omega,b-q k,h.2,by omega⟩
  have H := congrArg (fun z : ℕ => z.testBit n) check
  simp [Nat.testBit_mod_two_pow,hn] at H
  obtain ⟨i,_,j,hj,e⟩ := spec H
  obtain ⟨l,_,k,hk,e'⟩ := spec hj
  rw [show (1:ℕ)=2^0 by decide,Nat.testBit_two_pow] at hk
  simp at hk
  exact ⟨i,l,by omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem first_hundred_thousand : ∀ n ≤ 100000, ∃ i j, a i+a j=n := by
  have C := linear_prefix 100001 205 5625 (by decide +kernel)
  exact fun n hn => C n (by omega)
end Churchhouse

namespace Churchhouse
open OMA.S_oeis_a129011
theorem probe_of_representation {N : ℕ} (sol : ∃ i j, a i+a j=N) :
    ∃ i ≤ N, let v := Nat.nthRoot 3 (i^4)
             let q := N-v
             v ≤ N ∧ q^3 ≤ (Nat.nthRoot 4 ((q+1)^3-1))^4 := by
  obtain ⟨i,j,e⟩ := sol
  have v := numeric_eq i
  have vi := self_le_a i
  refine ⟨i,by omega,by omega,?_⟩
  have eqj : N-Nat.nthRoot 3 (i^4)=a j := by omega
  rw [eqj]
  obtain ⟨lo,hi⟩ := (floor_formula j (a j)).mp rfl
  have ch : j ≤ Nat.nthRoot 4 ((a j+1)^3-1) := (Nat.le_nthRoot_iff (by decide : 4≠0)).mpr (by omega)
  exact lo.trans (Nat.pow_le_pow_left ch 4)

theorem segment_of_representation {N : ℕ} (sol : ∃ i j, a i+a j=N) :
    ∃ x y k t h : ℕ, 0 < k ∧ t ≤ y ∧
    64*k^3*(x+k*t) ≤ 27*(h+1)^3 ∧ 27*h^3 ≤ 64*(y-t) ∧
    a x+a y ≤ N ∧ N ≤ a (x+k*t)+a (y-t) := by
  obtain ⟨x,y,hxy,e⟩ : ∃ x y, x ≤ y ∧ a x+a y=N := by
    obtain ⟨i,j,e⟩ := sol
    rcases le_total i j with h|h
    · exact ⟨i,j,h,e⟩
    · exact ⟨j,i,h,by omega⟩
  obtain ⟨h,lo,hi⟩ := slope_cell x
  refine ⟨x,y,1,0,h,by decide,by omega,?_,?_,by omega,?_⟩
  · simpa using hi.le
  · simp; omega
  · simpa using e.ge
end Churchhouse

namespace OMA.R_oeis_a129011_R1
open OMA.S_oeis_a129011 Churchhouse

-- A one-dimensional integer test for the computational range.  Once the
-- first index is chosen, only the largest fourth power below (q+1)^3
-- needs to be tested against q^3.
def H1 : Prop := ∀ N : ℕ, 100000 < N → N ≤ 2^28 →
  ∃ i ≤ N, let v := Nat.nthRoot 3 (i^4)
           let q := N-v
           v ≤ N ∧ q^3 ≤ (Nat.nthRoot 4 ((q+1)^3-1))^4

-- Above the tabulation range, only narrow strips next to the integer
-- derivative at the balanced pair survive.  The tilted bands that have
-- already been proved are also removed.  The requested certificate is
-- an integer line segment whose two endpoint sums straddle N.
def H2 : Prop := ∀ N m s : ℕ, 2^28 < N → N < 2^80 →
  2*a m ≤ N → N < 2*a (m+1) →
  27*s^3 ≤ 64*m → 64*m < 27*(s+1)^3 →
  (let u := (s+1)*(Nat.sqrt (2*s+4)+1)
   64*m < 27*s^3+128*u ∨ 27*(s+1)^3 < 64*m+128*u) →
  (∀ k h : ℕ, 2 ≤ k → 36*k^3 ≤ h →
    65536*k^4*N < 81*(1+k^4)*(4*h+1)^4 ∨
    81*(1+k^4)*(2*h+1)^4 < 4096*k^4*N) →
  ∃ x y k t h : ℕ, 0 < k ∧ t ≤ y ∧
    64*k^3*(x+k*t) ≤ 27*(h+1)^3 ∧ 27*h^3 ≤ 64*(y-t) ∧
    a x+a y ≤ N ∧ N ≤ a (x+k*t)+a (y-t)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a129011.main := by
  intro small sparse N hN
  by_cases P : N ≤ 100000
  · exact first_hundred_thousand N P
  by_cases M : N ≤ 2^28
  · obtain ⟨i,_,leN,lb⟩ := small N (by omega) M
    let v := Nat.nthRoot 3 (i^4)
    let q := N-v
    let j := Nat.nthRoot 4 ((q+1)^3-1)
    change v ≤ N at leN
    change q^3 ≤ j^4 at lb
    have ub : j^4 ≤ (q+1)^3-1 := (Nat.pow_nthRoot_le_iff).mpr (Or.inl (by decide))
    have qpos : 0 < (q+1)^3 := by positivity
    have hq : a j=q := (floor_formula _ _).mpr ⟨lb,by omega⟩
    have hv : a i=v := (numeric_eq _).symm
    exact ⟨i,j,by rw [hv,hq]; dsimp [q]; omega⟩
  by_cases L : 2^80 ≤ N
  · exact all_large L
  classical
  by_cases B : ∃ k h : ℕ, 2 ≤ k ∧ 36*k^3 ≤ h ∧
      81*(1+k^4)*(4*h+1)^4 ≤ 65536*k^4*N ∧ 4096*k^4*N ≤ 81*(1+k^4)*(2*h+1)^4
  · obtain ⟨k,h,hk,hs,hl,hu⟩ := B
    exact band hk hs hl hu
  obtain ⟨m,m0,m1⟩ := centered N
  obtain ⟨s,s0,s1⟩ := slope_cell m
  let u := (s+1)*(Nat.sqrt (2*s+4)+1)
  by_cases D : 27*s^3+128*u ≤ 64*m ∧ 64*m+128*u ≤ 27*(s+1)^3
  · exact outside_resonance m0 m1 D.1 D.2
  have near : 64*m < 27*s^3+128*u ∨ 27*(s+1)^3 < 64*m+128*u := by omega
  obtain ⟨x,y,k,t,h,_,ht,hu,hl,lo,hi⟩ := sparse N m s (by omega) (by omega) m0 m1 s0 s1 near
    (fun k h hk hs => by
      by_contra! e
      exact B ⟨k,h,hk,hs,e.1,e.2⟩)
  exact interval_cover x y k t h N ht hu hl lo hi
end OMA.R_oeis_a129011_R1
