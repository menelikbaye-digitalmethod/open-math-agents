import OMAStatements.S_mo_507228
import Mathlib.Tactic

/-!
# Three consecutive products and quadratic prime values

A composite value of m²+m+1 gives three positive summands in each of
three related sums. The proof uses a pigeonhole argument for the norm
x²+xy+y² and constructs all three summands from the resulting small divisor.
-/
namespace OMA.R_mo_507228_R2
open Finset OMA.S_mo_507228
open scoped BigOperators

private lemma square_ne_prime {p : ℕ} (hp : p.Prime) (a : ℤ) : a^2 ≠ (p:ℤ) := by
  intro he
  have hh : a.natAbs * a.natAbs = p := by
    simpa [pow_two,Int.natAbs_mul] using congrArg Int.natAbs he
  have hd : a.natAbs ∣ p := ⟨_,hh.symm⟩
  rcases (Nat.dvd_prime hp).mp hd with h|h
  · rw [h] at hh; have := hp.two_le; omega
  · rw [h] at hh; have := hp.two_le; nlinarith

private lemma norm_positive {p : ℕ} (hp : p.Prime) (x y : ℤ)
    (he : x^2+x*y+y^2=(p:ℤ)) :
    ∃ u v : ℤ, 0<u ∧ 0<v ∧ u^2+u*v+v^2=(p:ℤ) := by
  have xy (a b : ℤ) (ha : 0≤a) (hb : 0≤b) (h : a^2+a*b+b^2=(p:ℤ)) :
      ∃ u v : ℤ, 0<u ∧ 0<v ∧ u^2+u*v+v^2=(p:ℤ) := by
    refine ⟨a,b,?_,?_,h⟩
    · by_contra! hz; have : a=0 := by omega
      subst a; exact square_ne_prime hp b (by simpa using h)
    · by_contra! hz; have : b=0 := by omega
      subst b; exact square_ne_prime hp a (by simpa using h)
  by_cases hx : 0≤x
  · by_cases hy : 0≤y
    · exact xy x y hx hy he
    · by_cases hs : 0≤x+y
      · exact xy (-y) (x+y) (by omega) hs (by nlinarith)
      · exact xy x (-(x+y)) hx (by omega) (by nlinarith)
  · by_cases hy : 0≤y
    · by_cases hs : 0≤x+y
      · exact xy (-x) (x+y) (by omega) hs (by nlinarith)
      · exact xy y (-(x+y)) hy (by omega) (by nlinarith)
    · exact xy (-x) (-y) (by omega) (by omega) (by nlinarith)

private lemma short_norm {p : ℕ} (hp : p.Prime) (m : ZMod p) (hm : m^2+m+1=0) :
    ∃ u v : ℤ, 0<u ∧ 0<v ∧ u^2+u*v+v^2=(p:ℤ) := by
  let : Fact p.Prime := ⟨hp⟩
  let s := p.sqrt
  have hsq : s*s < p := by
    have h := Nat.sqrt_le p
    change s*s ≤ p at h
    by_contra! ht
    have eq : s*s=p := by omega
    exact square_ne_prime hp (s:ℤ) (by exact_mod_cast (show s^2=p by simpa [pow_two] using eq))
  let f : Fin (s+1) × Fin (s+1) → ZMod p := fun z => z.1.val-m*z.2.val
  have card : Fintype.card (ZMod p) < Fintype.card (Fin (s+1) × Fin (s+1)) := by
    simpa [s, Fintype.card_prod, ZMod.card] using Nat.lt_succ_sqrt p
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f card
  let x : ℤ := (a.1.val:ℤ)-b.1.val
  let y : ℤ := (a.2.val:ℤ)-b.2.val
  have hx : -(s:ℤ) ≤ x ∧ x ≤ (s:ℤ) := by dsimp [x]; have := a.1.isLt; have := b.1.isLt; omega
  have hy : -(s:ℤ) ≤ y ∧ y ≤ (s:ℤ) := by dsimp [y]; have := a.2.isLt; have := b.2.isLt; omega
  have hne : x≠0 ∨ y≠0 := by
    by_contra! h; apply hab; apply Prod.ext <;> apply Fin.ext <;> dsimp [x,y] at h <;> omega
  have hcast : (x : ZMod p)=m*(y : ZMod p) := by
    dsimp [f] at he; dsimp [x,y]; push_cast; linear_combination he
  have hd : (p:ℤ) ∣ x^2+x*y+y^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast; rw [hcast]; linear_combination y^2 * hm
  obtain ⟨q,hq⟩ := hd
  have hs : (s:ℤ)*s < (p:ℤ) := by exact_mod_cast hsq
  have pos : 0<x^2+x*y+y^2 := by
    rcases hne with h|h
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg y, sq_nonneg (x+y)]
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg x, sq_nonneg (x+y)]
  have xx : x*x ≤ (s:ℤ)*s := by nlinarith [mul_nonneg (by linarith [hx.1] : 0≤(s:ℤ)+x) (by linarith [hx.2] : 0≤(s:ℤ)-x)]
  have yy : y*y ≤ (s:ℤ)*s := by nlinarith [mul_nonneg (by linarith [hy.1] : 0≤(s:ℤ)+y) (by linarith [hy.2] : 0≤(s:ℤ)-y)]
  have bound : x^2+x*y+y^2 < 3*(p:ℤ) := by nlinarith [sq_nonneg (x-y)]
  have pp : (0:ℤ)<p := by exact_mod_cast hp.pos
  have qpos : 0<q := by by_contra! hn; nlinarith [mul_nonpos_of_nonneg_of_nonpos pp.le hn]
  have qlt : q<3 := by by_contra! hn; nlinarith [mul_nonneg pp.le (show 0≤q-3 by omega)]
  have oddp : p%2=1 := by
    by_contra! hh
    have pe : p=2 := hp.eq_two_or_odd.resolve_right (by simpa [Nat.odd_iff] using hh)
    subst p; fin_cases m <;> revert hm <;> decide
  have qone : q=1 := by
    by_contra! h
    have htwo : q=2 := by omega
    have par : (x^2+x*y+y^2)%4 ≠ 2 := by
      have hx4 : x%4<4 := Int.emod_lt_of_pos _ (by decide)
      have hy4 : y%4<4 := Int.emod_lt_of_pos _ (by decide)
      have hx0 : 0≤x%4 := Int.emod_nonneg _ (by decide)
      have hy0 : 0≤y%4 := Int.emod_nonneg _ (by decide)
      have form : (x^2+x*y+y^2)%4 = ((x%4)^2+(x%4)*(y%4)+(y%4)^2)%4 := by
        simp [pow_two,Int.add_emod,Int.mul_emod]
      rw [form]; interval_cases x%4 <;> interval_cases y%4 <;> decide
    rw [hq,htwo] at par; omega
  apply norm_positive hp x y
  simpa [qone] using hq


private lemma parameters {p : ℕ} (hp : p.Prime) (m d : ℤ)
    (hm : (p:ℤ) ≤ m) (hd : 0<d) (hd2 : d≤2)
    (hdp : (d : ZMod p)≠0) (hroot : (p:ℤ) ∣ m^2+d*m+d^2) :
    ∃ u v h j : ℤ, 0<u ∧ 0<v ∧ 0<h ∧ 0<j ∧
      v*j=u*h+d ∧ v*h+u*j+u*h=m := by
  let : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hroot
  push_cast at hz
  have hr : ((m:ZMod p)/(d:ZMod p))^2+(m:ZMod p)/(d:ZMod p)+1=0 := by
    field_simp; linear_combination hz
  obtain ⟨a,b,ha,hb,hn⟩ := short_norm hp _ hr
  have hnorm : ((a:ZMod p)^2+a*b+b^2)=0 := by
    have e := congrArg (fun x:ℤ => (x:ZMod p)) hn
    simpa using e
  have prod : ((d:ZMod p)*a-m*b)*(d*b-m*a)=0 := by
    linear_combination ((a:ZMod p)*b)*hz - ((d:ZMod p)*m)*hnorm
  have orient : ∃ u v : ℤ, 0<u ∧ 0<v ∧ u^2+u*v+v^2=(p:ℤ) ∧
      (d:ZMod p)*u=m*v := by
    rcases mul_eq_zero.mp prod with he|he
    · exact ⟨a,b,ha,hb,hn,sub_eq_zero.mp he⟩
    · exact ⟨b,a,hb,ha,by nlinarith,sub_eq_zero.mp he⟩
  obtain ⟨u,v,hu,hv,he,huv⟩ := orient
  have hh : (p:ℤ) ∣ m*v-d*u := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast; linear_combination -huv
  have hj : (p:ℤ) ∣ u*m+d*(u+v) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    apply (mul_right_inj' hdp).mp
    linear_combination ((m:ZMod p)+d)*huv + (v:ZMod p)*hz
  obtain ⟨h,hh⟩ := hh
  obtain ⟨j,hj⟩ := hj
  have pp : (0:ℤ)<p := by exact_mod_cast hp.pos
  have hup : 2*u < (p:ℤ) := by
    nlinarith [mul_nonneg (show 0≤u-1 by omega) hu.le,
      mul_nonneg (show 0≤v-1 by omega) hu.le, sq_nonneg (v-1)]
  have hpos : 0<h := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos pp.le hn,
      mul_nonneg (show 0≤v-1 by omega) (show 0≤m by omega),
      mul_nonneg (show 0≤2-d by omega) hu.le]
  have jpos : 0<j := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos pp.le hn,
      mul_pos hd (show 0<u+v by omega),mul_nonneg hu.le (show 0≤m by omega)]
  refine ⟨u,v,h,j,hu,hv,hpos,jpos,?_,?_⟩
  · apply (mul_right_inj' pp.ne').mp
    linear_combination u*hh - v*hj + d*he
  · apply (mul_right_inj' pp.ne').mp
    linear_combination -(v+u)*hh - u*hj + m*he

private lemma triple {n r x y z : ℤ} (hr : 0<r) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hs : x+y+z=n) (hp : x*y*z=r*(r+1)*(r+2)) :
    sumWithProduct 3 n.toNat := by
  refine ⟨r.toNat,by omega,![x.toNat,y.toNat,z.toNat],?_,?_,?_⟩
  · intro i; fin_cases i <;> simp <;> omega
  · simp [Fin.sum_univ_succ]; omega
  · simp [Fin.prod_univ_succ]
    zify
    simp [le_of_lt,hr,hx,hy,hz]
    nlinarith

private lemma sum_upper {m u v h j : ℤ} (hu : 0<u) (hv : 0<v) (hh : 0<h) (hj : 0<j)
    (hd : v*j=u*h+1) (hs : v*h+u*j+u*h=m) :
    sumWithProduct 3 (m+2).toNat := by
  apply triple (r:=u*h) (x:=v*h) (y:=u*j) (z:=u*h+2) (mul_pos hu hh) (mul_pos hv hh)
    (mul_pos hu hj) (by nlinarith [mul_pos hu hh]) (by linarith)
  linear_combination u*h*(u*h+2)*hd

private lemma sum_lower {m u v h j : ℤ} (hm : 5≤m) (hu : 0<u) (hv : 0<v) (hh : 0<h) (hj : 0<j)
    (hd : v*j=u*h+1) (hs : v*h+u*j+u*h=m) :
    sumWithProduct 3 (m-1).toNat := by
  have htwo : 1<u*h := by
    by_contra! hn
    have he : u*h=1 := by have := mul_pos hu hh; omega
    have ub : u≤u*h := by nlinarith [mul_nonneg hu.le (show 0≤h-1 by omega)]
    have hb : h≤u*h := by nlinarith [mul_nonneg hh.le (show 0≤u-1 by omega)]
    have u1 : u=1 := by omega
    have h1 : h=1 := by omega
    subst u; subst h
    have vj : v*j=2 := by linarith
    have : v+j≤3 := by nlinarith [mul_nonneg (show 0≤v-1 by omega) (show 0≤j-1 by omega)]
    linarith
  apply triple (r:=u*h-1) (x:=v*h) (y:=u*j) (z:=u*h-1) (by omega) (mul_pos hv hh)
    (mul_pos hu hj) (by omega) (by linarith)
  linear_combination u*h*(u*h-1)*hd

private lemma sum_middle {m u v h j : ℤ} (hu : 0<u) (hv : 0<v) (hh : 0<h) (hj : 0<j)
    (hd : v*j=u*h+2) (hs : v*h+u*j+u*h=m) :
    sumWithProduct 3 (m+1).toNat := by
  apply triple (r:=u*h) (x:=v*h) (y:=u*j) (z:=u*h+1) (mul_pos hu hh) (mul_pos hv hh)
    (mul_pos hu hj) (by nlinarith [mul_pos hu hh]) (by linarith)
  linear_combination u*h*(u*h+1)*hd

private lemma composite_factor (m : ℕ) (hm : 1≤m) (hc : ¬(m^2+m+1).Prime) :
    ∃ p : ℕ, p.Prime ∧ p≤m ∧ p ∣ m^2+m+1 := by
  let a := m^2+m+1
  have ha : a≠1 := by dsimp [a]; omega
  have hs := Nat.minFac_sq_le_self (show 0<a by dsimp [a]; omega) hc
  refine ⟨a.minFac,Nat.minFac_prime ha,?_,Nat.minFac_dvd a⟩
  by_contra! h
  have hl := Nat.mul_self_le_mul_self (show m+1≤a.minFac by omega)
  dsimp [a] at hs
  nlinarith

theorem composite_shift (m : ℕ) (hm : 5≤m) (hc : ¬(m^2+m+1).Prime) :
    sumWithProduct 3 (m+2) ∧ sumWithProduct 3 (m-1) ∧ sumWithProduct 3 (2*m+1) := by
  obtain ⟨p,hp,hpm,hpd⟩ := composite_factor m (by omega) hc
  let : Fact p.Prime := ⟨hp⟩
  have hd : ((p:ℤ) ∣ (m:ℤ)^2 + 1*m + 1^2) := by
    simpa using (show (p:ℤ) ∣ (m:ℤ)^2+m+1 by exact_mod_cast hpd)
  obtain ⟨u,v,h,j,hu,hv,hh,hj,hd,hs⟩ := parameters hp (m:ℤ) 1
    (by exact_mod_cast hpm) (by decide) (by decide) (by simp) hd
  refine ⟨?_,?_,?_⟩
  · have eq : ((m:ℤ)+2).toNat=m+2 := by omega
    simpa [eq] using sum_upper hu hv hh hj hd hs
  · have eq : ((m:ℤ)-1).toNat=m-1 := by omega
    simpa [eq] using sum_lower (by exact_mod_cast hm) hu hv hh hj hd hs
  · have eq : (2*(m:ℤ)+1).toNat=2*m+1 := by omega
    rw [←eq]
    exact sum_middle hu hv (show 0<2*h by omega) (show 0<2*j by omega)
      (by linear_combination 2*hd) (by linear_combination 2*hs)

theorem even_middle (n : ℕ) (hn : 6≤n) (he : n%2=0) (hc : ¬(n^2+3).Prime) :
    sumWithProduct 3 n := by
  let a:=n^2+3
  let p:=a.minFac
  have pp : p.Prime := Nat.minFac_prime (by dsimp [a]; omega)
  have dp : p ∣ a := Nat.minFac_dvd _
  have p_ne : p≠2 := by
    intro hh
    have : 2 ∣ n^2+3 := by simpa only [hh] using (show p ∣ n^2+3 from dp)
    have : (n^2+3)%2=0 := Nat.mod_eq_zero_of_dvd this
    simp [Nat.add_mod,Nat.pow_mod n 2 2,he] at this
  have pl : p≤n := by
    have sq := Nat.minFac_sq_le_self (show 0<a by dsimp [a]; omega) hc
    change p^2 ≤ n^2+3 at sq
    by_contra! h
    nlinarith [Nat.mul_self_le_mul_self (show n+1≤p by omega)]
  have pn : p<n := by
    have odd := pp.eq_two_or_odd.resolve_left p_ne
    omega
  have pp2 : 2<p := by have := pp.two_le; omega
  let : Fact p.Prime := ⟨pp⟩
  have two : ((2:ℤ):ZMod p)≠0 := by
    norm_cast
    have h : ¬ p ∣ 2 := fun z => (not_le.mpr pp2) (Nat.le_of_dvd (by decide) z)
    simpa [←ZMod.natCast_eq_zero_iff] using h
  have dz : (p:ℤ) ∣ ((n:ℤ)-1)^2+2*((n:ℤ)-1)+2^2 := by
    convert (show (p:ℤ) ∣ (n:ℤ)^2+3 by exact_mod_cast dp) using 1 <;> ring
  obtain ⟨u,v,h,j,hu,hv,hh,hj,hd,hs⟩ := parameters pp ((n:ℤ)-1) 2
    (by omega) (by decide) (by decide) two dz
  simpa using sum_middle hu hv hh hj hd hs

theorem outside_prime_triple (n : ℕ) (hn : 11≤n) (he : ¬(((n-2)^2+(n-2)+1).Prime ∧ ((n+1)^2+(n+1)+1).Prime ∧
  (if n%2=0 then n^2+3 else ((n/2)^2+n/2+1)).Prime)) : sumWithProduct 3 n := by
  by_cases ha : ((n-2)^2+(n-2)+1).Prime
  · by_cases hb : ((n+1)^2+(n+1)+1).Prime
    · have hc := fun hp => he ⟨ha,hb,hp⟩
      by_cases even : n%2=0
      · exact even_middle n (by omega) even (by simpa [even] using hc)
      · have hh : ¬((n/2)^2+n/2+1).Prime := by simpa [even] using hc
        have hc' := (composite_shift (n/2) (by omega) hh).2.2
        convert hc' using 1; omega
    · simpa using (composite_shift (n+1) (by omega) hb).2.1
  · have hc' := (composite_shift (n-2) (by omega) ha).1
    convert hc' using 1; omega


/- The k ≥ 4 argument below is from Yizhi Jiao's project submission
   mo-507228.R1 (commit c351ddaac987f7388b8b9cb5053a036e1047e141),
   distributed under the repository's Apache-2.0 license. -/
/-- The offsets from doubling one factor and halving a different one cover
all residues modulo 2k+1, as soon as four positions are available. -/
private lemma offsets (k u : ℕ) (hk : 4 ≤ k) (hu : u < 2*k+1) :
    ∃ a b : Fin k, a ≠ b ∧ 2 * a.val + (k-1) = u + b.val := by
  by_cases h : u < k-1
  · exact ⟨⟨0, by omega⟩, ⟨k-1-u, by omega⟩, (by intro he; have := congrArg Fin.val he; dsimp at this; omega), by dsimp; omega⟩
  let c := u - (k-1)
  have hc : c + (k-1) = u := by dsimp [c]; omega
  have hc' : c ≤ k+1 := by omega
  by_cases hz : c = 0
  · exact ⟨⟨1, by omega⟩, ⟨2, by omega⟩, by intro he; have := congrArg Fin.val he; simp at this, by dsimp; omega⟩
  by_cases ho : c = 1
  · exact ⟨⟨2, by omega⟩, ⟨3, by omega⟩, by intro he; have := congrArg Fin.val he; simp at this, by dsimp; omega⟩
  let v := (c+1)/2
  let w := 2*v-c
  have hb : v < k ∧ w < k ∧ v ≠ w ∧ 2*v = c+w := by dsimp [v,w]; omega
  exact ⟨⟨v,hb.1⟩, ⟨w,hb.2.1⟩, fun e => hb.2.2.1 (congrArg Fin.val e), by dsimp; omega⟩

/-- Double the factor at a and halve the factor at b. The product is
preserved, and the offset identity makes the new sum exactly n. -/
private lemma transfer {k r n : ℕ} (hr : 0 < r) (a b : Fin k) (hab : a ≠ b)
    (hrel : 2*n + b.val = 2*(k*r) + r + 2*(∑ i : Fin k, i.val) + 2*a.val) :
    sumWithProduct k n := by
  classical
  let f (i : Fin k) := r + i.val
  let x (i : Fin k) := if i = a then 2*f a else if i = b then f b / 2 else f i
  let s := (univ.erase a).erase b
  have hin : b ∈ (univ : Finset (Fin k)).erase a := by simp [hab.symm]
  have sum_split (g : Fin k → ℕ) : ∑ i, g i = g a + (g b + ∑ i ∈ s, g i) := by
    have h₁ := add_sum_erase univ g (mem_univ a)
    have h₂ := add_sum_erase (univ.erase a) g hin
    dsimp [s]
    omega
  have prod_split (g : Fin k → ℕ) : ∏ i, g i = g a * (g b * ∏ i ∈ s, g i) := by
    dsimp [s]
    rw [mul_prod_erase (univ.erase a) g hin, mul_prod_erase univ g (mem_univ a)]
  have rest : ∀ i ∈ s, x i = f i := by
    intro i hi
    have h₁ := ne_of_mem_erase (mem_of_mem_erase hi)
    have h₂ := ne_of_mem_erase hi
    simp [x, h₁, h₂]
  have ha : x a = 2*f a := by simp [x]
  have hb : x b = f b / 2 := by simp [x,hab.symm]
  have hbase : ∑ i, f i = k*r + ∑ i : Fin k, i.val := by simp [f,sum_add_distrib]
  have heven : 2*(f b/2) = f b := by dsimp [f]; omega
  refine ⟨r, hr, x, ?_, ?_, ?_⟩
  · intro i
    by_cases h₁ : i = a
    · subst i; rw [ha]; dsimp [f]; omega
    by_cases h₂ : i = b
    · subst i; rw [hb]; dsimp [f] at *; omega
    · simp [x,h₁,h₂,f]; omega
  · rw [sum_split x, ha, hb, sum_congr rfl rest]
    rw [sum_split f] at hbase
    dsimp [f] at *
    omega
  · change (∏ i, x i) = ∏ i, f i
    rw [prod_split x, prod_split f, ha, hb, prod_congr rfl rest]
    calc
      2 * f a * (f b / 2 * ∏ i ∈ s, f i) = f a * ((2 * (f b / 2)) * ∏ i ∈ s, f i) := by ring
      _ = _ := by rw [heven]

/-- All n satisfying 2n ≥ k²+2 have a product representation, for k ≥ 4. -/
theorem product_tail (k n : ℕ) (hk : 4 ≤ k) (hn : k*k+2 ≤ 2*n) :
    sumWithProduct k n := by
  let T := ∑ i : Fin k, i.val
  have triangle (j : ℕ) : 2 * (∑ i : Fin j, i.val) + j = j*j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      nlinarith only [ih]
  have ht : 2*T+k = k*k := triangle k
  let v := 2*n+(k-1)-2*T
  let r := v/(2*k+1)
  let u := v%(2*k+1)
  have hv : 2*k+1 ≤ v := by dsimp [v]; omega
  have hr : 0 < r := Nat.div_pos hv (by omega)
  have hu : u < 2*k+1 := Nat.mod_lt _ (by omega)
  obtain ⟨a,b,hab,hab'⟩ := offsets k u hk hu
  have hv' : u + (2*k+1)*r = v := Nat.mod_add_div _ _
  have hmul : (2*k+1)*r = 2*(k*r)+r := by ring
  apply transfer hr a b hab
  change 2*n+b.val = 2*(k*r)+r+2*T+2*a.val
  dsimp only [v] at hv'
  omega

def H1 : Prop := ∀ k : ℕ, 2 < k →
    (∀ n : ℕ, 2^k-2 ≤ n → sumWithLcm k n) ∧
    (∃ N : ℕ, 0<N ∧ ∀ n : ℕ, sumWithLcm k n ↔ N ≤ n)

def H2 : Prop := ∃ M : ℕ, ∀ n : ℕ, M ≤ n → (((n-2)^2+(n-2)+1).Prime ∧ ((n+1)^2+(n+1)+1).Prime ∧
  (if n%2=0 then n^2+3 else ((n/2)^2+n/2+1)).Prime) → sumWithProduct 3 n

theorem main : H1 → H2 → type_of% @OMA.S_mo_507228.main := by
  intro lcm tripleCase k hk
  obtain ⟨first, second⟩ := lcm k hk
  refine ⟨first, second, ?_⟩
  by_cases hthree : k=3
  · subst k
    obtain ⟨M,hM⟩ := tripleCase
    refine ⟨max M 11,by omega,?_⟩
    intro n hn
    by_cases h : (((n-2)^2+(n-2)+1).Prime ∧ ((n+1)^2+(n+1)+1).Prime ∧
  (if n%2=0 then n^2+3 else ((n/2)^2+n/2+1)).Prime)
    · exact hM n (by omega) h
    · exact outside_prime_triple n (by omega) h
  · exact ⟨k*k+2, by omega, fun n hn => product_tail k n (by omega) (by omega)⟩

end OMA.R_mo_507228_R2
