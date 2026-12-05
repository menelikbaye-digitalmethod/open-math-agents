import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R2

/-! A cubic root gives primitive norms for the two Aurifeuillean factors. -/

-- Step H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1.R1.H2.R2 (reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1.R1.H2.R2.lean)
-- Credit: @julianibarz

section

private theorem rectangle (n : ℕ) (hn : 0<n) :
    let s := n.sqrt
    let t := n/(s+1)
    n < (s+1)*(t+1) ∧ s^2+s*t+t^2 < 3*n := by
  dsimp
  let s := n.sqrt
  let t := n/(s+1)
  change n < (s+1)*(t+1) ∧ s^2+s*t+t^2 < 3*n
  have hpos : 0<s+1 := by omega
  have division := Nat.mod_add_div n (s+1)
  have rem := Nat.mod_lt n hpos
  have dub : (s+1)*t≤n := Nat.mul_div_le _ _
  have upper : n<(s+1)^2 := Nat.lt_succ_sqrt' n
  have ts : t ≤ s := by
    by_contra! h
    have hmul := Nat.mul_le_mul_left (s+1) h
    nlinarith
  have lower : s^2 ≤ n := Nat.sqrt_le' n
  have cross : s*t<n := by
    by_cases tz : t=0
    · simp [tz,hn]
    · nlinarith
  have tsq : t^2 ≤ s^2 := Nat.pow_le_pow_left ts 2
  constructor
  · change n < (s+1)*(n/(s+1)+1)
    nlinarith
  · omega

private theorem short_vector {n a : ℕ} (hn : 0<n) :
    ∃ u v k : ℤ, (u≠0 ∨ v≠0) ∧ u=(a:ℤ)*v+(n:ℤ)*k ∧ ((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2) < 3*(n:ℤ) := by
  let s := n.sqrt
  let t := n/(s+1)
  let : NeZero n := ⟨hn.ne'⟩
  let f (b : Fin (s+1) × Fin (t+1)) : ZMod n := (b.1.val:ZMod n)-(a:ZMod n)*b.2.val
  have sizes := rectangle n hn
  change n < (s+1)*(t+1) ∧ s^2+s*t+t^2 < 3*n at sizes
  obtain ⟨b,c,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa only [ZMod.card,Fintype.card_prod,Fintype.card_fin] using sizes.1)
  let u : ℤ := (b.1.val:ℤ)-c.1.val
  let v : ℤ := (b.2.val:ℤ)-c.2.val
  have notzero : u≠0 ∨ v≠0 := by
    by_contra! both
    apply ne
    apply Prod.ext
    · apply Fin.ext
      dsimp [u] at both
      omega
    · apply Fin.ext
      dsimp [v] at both
      omega
  have dd : (n:ℤ) ∣ u-(a:ℤ)*v := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    dsimp [u,v]
    push_cast
    change (b.1.val:ZMod n)-a*b.2.val=c.1.val-a*c.2.val at same
    linear_combination same
  obtain ⟨k,hk⟩ := dd
  refine ⟨u,v,k,notzero,by linarith,?_⟩
  have b1 := b.1.isLt
  have c1 := c.1.isLt
  have b2 := b.2.isLt
  have c2 := c.2.isLt
  have hu : |u|≤(s:ℤ) := by rw [abs_le]; dsimp [u]; omega
  have hv : |v|≤(t:ℤ) := by rw [abs_le]; dsimp [v]; omega
  have hsq1 := mul_self_le_mul_self (abs_nonneg u) hu
  have hsq2 := mul_self_le_mul_self (abs_nonneg v) hv
  have hmix := mul_le_mul hu hv (abs_nonneg v) (Nat.cast_nonneg s)
  rw [←abs_mul,abs_mul_self] at hsq1 hsq2
  rw [←abs_mul] at hmix
  have uv := (le_abs_self (u*v)).trans hmix
  have lim : (s:ℤ)^2+(s:ℤ)*t+(t:ℤ)^2<3*(n:ℤ) := by exact_mod_cast sizes.2
  try dsimp only
  nlinarith

private theorem cannot_twice_odd {n : ℕ} (hn : n%2=1) (u v : ℤ) :
    ((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2) ≠ 2*(n:ℤ) := by
  intro he
  have hm := congrArg (fun z : ℤ => (z:ZMod 4)) he
  try dsimp only at hm
  push_cast at hm
  have nmod : (2:ZMod 4)*(n:ZMod 4)=2 := by
    have nn : n = 2*(n/2)+1 := by omega
    nth_rw 1 [nn]
    push_cast
    ring_nf
    rw [show (4:ZMod 4)=0 by decide,mul_zero,add_zero]
  rw [nmod] at hm
  have impossible : ∀ x y : ZMod 4, x^2+x*y+y^2≠2 := by decide
  exact impossible _ _ hm

/-- Every cubic root modulo a positive odd modulus produces a primitive
representation of that modulus by the Eisenstein norm, including prime powers. -/
private theorem primitive_norm {n a : ℕ} (hn : 0<n) (odd : n%2=1) (root : n ∣ a^2+a+1) :
    ∃ u v : ℤ, IsCoprime u v ∧ ((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2)=(n:ℤ) := by
  obtain ⟨u,v,k,nz,uv,upper⟩ := short_vector (a:=a) hn
  obtain ⟨c,hc⟩ := root
  have ac : (a:ℤ)^2+a+1=(n:ℤ)*c := by exact_mod_cast hc
  let b : ℤ := (c:ℤ)*v^2+(2*(a:ℤ)+1)*k*v+(n:ℤ)*k^2
  have eqn : ((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2)=(n:ℤ)*b := by
    rw [uv]
    dsimp [b]
    linear_combination v^2*ac
  have positive : 0<((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2) := by
    try dsimp only
    rcases nz with h | h
    · nlinarith [sq_pos_of_ne_zero h,sq_nonneg (u+v),sq_nonneg v]
    · nlinarith [sq_pos_of_ne_zero h,sq_nonneg (u+v),sq_nonneg u]
  have npositive : (0:ℤ)<n := by exact_mod_cast hn
  have bp : 0<b := pos_of_mul_pos_right (eqn ▸ positive) npositive.le
  have bs : b<3 := by
    rw [eqn,mul_comm (3:ℤ)] at upper
    exact (mul_lt_mul_iff_right₀ npositive).mp upper
  have bt : b≠2 := by
    intro h
    exact cannot_twice_odd odd u v (by rw [eqn,h,mul_comm])
  have b1 : b=1 := by omega
  have val : ((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2)=(n:ℤ) := by rw [eqn,b1,mul_one]
  refine ⟨u,v,?_,val⟩
  refine ⟨u*k^2, (c:ℤ)*v+(2*(a:ℤ)+1)*k+(u+v)*k^2,?_⟩
  dsimp [b] at b1
  rw [←val] at b1
  try dsimp only at b1
  linear_combination b1

private theorem even_second {u v n : ℤ} (hc : IsCoprime u v)
    (hn : u^2+u*v+v^2=n) :
    ∃ x b : ℤ, IsCoprime x b ∧ x^2+3*b^2=n := by
  have convert {r s : ℤ} (hp : IsCoprime r s) (he : s%2=0)
      (h : r^2+r*s+s^2=n) :
      ∃ x b : ℤ, IsCoprime x b ∧ x^2+3*b^2=n := by
    have hs : s=2*(s/2) := by omega
    obtain ⟨c,d,bezout⟩ := hp
    refine ⟨r+s/2,s/2,⟨c,2*d-c,?_⟩,?_⟩
    · linear_combination bezout - d*hs
    · linear_combination h - (r+s+2*(s/2))*hs
  by_cases hv : v%2=0
  · exact convert hc hv hn
  by_cases hu : u%2=0
  · exact convert hc.symm hu (by linear_combination hn)
  obtain ⟨c,d,bezout⟩ := hc
  refine convert (r := -u) (s := u+v) ⟨d-c,d,?_⟩ ?_ ?_
  · linear_combination bezout
  · omega
  · linear_combination hn

private theorem residues {x b n : ℤ} (hn : x^2+3*b^2=n) :
    ((n : ZMod 8)=1 → b%4=0) ∧ ((n : ZMod 8)=5 → b%4=2) := by
  have castNorm := congrArg (fun k : ℤ => (k : ZMod 8)) hn
  push_cast at castNorm
  have finite : ∀ x b : ZMod 8,
      (x^2+3*b^2=1 → (b.val : ℤ)%4=0) ∧
      (x^2+3*b^2=5 → (b.val : ℤ)%4=2) := by decide
  have check := finite (x : ZMod 8) (b : ZMod 8)
  rw [castNorm,ZMod.val_intCast] at check
  constructor
  · intro h
    have r := check.1 h
    omega
  · intro h
    have r := check.2 h
    omega

private theorem factor_data {u : ℕ} (hu : u%80=16) :
    ∃ A B : ℕ, 0<A ∧ 0<B ∧ A%2=1 ∧ B%2=1 ∧
      (A : ZMod 8)=1 ∧ (B : ZMod 8)=5 ∧
      2*(u : ℤ)^2-2*u+1=A ∧ 2*(u : ℤ)^2+2*u+1=5*(B : ℤ) ∧
      (4*u^4+1)/5=A*B := by
  let k := u/80
  have hu' : (u : ℤ)=80*(k : ℤ)+16 := by dsimp [k]; omega
  let A := 8*(1600*k^2+620*k)+481
  let B := 8*(320*k^2+132*k)+109
  have hA : 2*(u : ℤ)^2-2*u+1=A := by
    rw [hu']
    dsimp [A]
    ring
  have hB : 2*(u : ℤ)^2+2*u+1=5*(B : ℤ) := by
    rw [hu']
    dsimp [B]
    ring
  have hproduct : 4*(u : ℤ)^4+1=5*((A : ℤ)*B) := by
    calc
      _ = (2*(u : ℤ)^2-2*u+1)*(2*(u : ℤ)^2+2*u+1) := by ring
      _ = _ := by rw [hA,hB]; ring
  have hproductNat : 4*u^4+1=5*(A*B) := by exact_mod_cast hproduct
  refine ⟨A,B,by dsimp [A]; omega,by dsimp [B]; omega,
    by dsimp [A]; omega,by dsimp [B]; omega,?_,?_,hA,hB,?_⟩
  · dsimp [A]
    push_cast
    rw [show (8 : ZMod 8)=0 by decide,zero_mul,zero_add]
    decide
  · dsimp [B]
    push_cast
    rw [show (8 : ZMod 8)=0 by decide,zero_mul,zero_add]
    decide
  · omega

end


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R2.H1 := by
  intro u a hu hr
  obtain ⟨A,B,ha,hb,oa,ob,ma,mb,lower,upper,product⟩ := factor_data hu
  rw [product] at hr
  obtain ⟨r,s,hrs,hnrs⟩ := primitive_norm ha oa ((dvd_mul_right A B).trans hr)
  obtain ⟨t,v,htv,hntv⟩ := primitive_norm hb ob ((dvd_mul_left B A).trans hr)
  obtain ⟨x,b,hxb,nxb⟩ := even_second hrs hnrs
  obtain ⟨z,c,hzc,nzc⟩ := even_second htv hntv
  have rb := (residues nxb).1 (by simpa only [Int.cast_natCast] using ma)
  have rc := (residues nzc).2 (by simpa only [Int.cast_natCast] using mb)
  have eb : b=4*(b/4) := by omega
  have ec : c=4*(c/4)+2 := by omega
  rw [eb] at hxb nxb
  rw [ec] at hzc nzc
  exact ⟨x,b/4,z,c/4,hxb,hzc,lower.trans nxb.symm,upper.trans (congrArg (5 * ·) nzc.symm)⟩

