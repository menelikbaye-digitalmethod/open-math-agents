import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1

/-!
# Prime-power bounds for the binary exponent in the repeated-seventeen branch

When an odd prime equal to two modulo three divides both the exponent and its binary source, each prime power in the exponent forces a larger residue-two divisor of the source. The cutoff bounds that entire prime power. The remaining hypotheses ask for bounds on three disjoint classes of individual prime powers.
-/

namespace NinthGrowth

theorem dyadic_order {p k : ℕ} [Fact p.Prime] {w : ZMod p}
    (hp : p ≠ 2) (hw : w ^ (2^k) = -1) : 2^(k+1) ∣ p-1 := by
  have hp' : p.Prime := Fact.out
  have htwo : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    intro h
    exact hp ((Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have hne : (-1 : ZMod p) ≠ 1 := fun h => htwo (by linear_combination -h)
  have horder : orderOf w = 2^(k+1) := orderOf_eq_prime_pow (p := 2) (n := k)
    (by rw [hw]; exact hne) (by rw [pow_succ,pow_mul,hw]; norm_num)
  have h0 : w ≠ 0 := by
    intro h; rw [h,zero_pow (pow_ne_zero k (by decide : (2:ℕ) ≠ 0))] at hw
    exact one_ne_zero (neg_eq_zero.mp hw.symm)
  rw [←horder]; exact ZMod.orderOf_dvd_card_sub_one h0

theorem extra_two {x a k : ℕ} (hx : x.Prime) (hx2 : x ≠ 2) (hk : 2 ≤ k)
    (ha : 2^k ∣ a) (hroot : x ∣ 2^a+1) : 2^(k+2) ∣ x-1 := by
  let : Fact x.Prime := ⟨hx⟩
  obtain ⟨t,rfl⟩ := ha
  have hbase : (2 : ZMod x)^(2^k*t) = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (2^(2^k*t)+1) x).mpr hroot
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  have hfirst : ((2 : ZMod x)^t)^(2^k) = -1 := by rw [←pow_mul,mul_comm t]; exact hbase
  have hd := dyadic_order hx2 hfirst
  have he : (8 : ℕ) ∣ x-1 :=
    (show (2:ℕ)^3 ∣ 2^(k+1) from pow_dvd_pow _ (by omega)).trans hd
  have hp2 := hx.two_le
  obtain ⟨v,hv⟩ := (ZMod.exists_sq_eq_two_iff hx2).mpr (Or.inl (by omega))
  have hv' : v^2 = (2 : ZMod x) := by simpa [pow_two] using hv.symm
  apply dyadic_order (k:=k+1) (w:=v^t) hx2
  rw [←pow_mul,show t*2^(k+1) = 2*(2^k*t) by rw [pow_succ]; ring,pow_mul,hv']
  exact hbase

end NinthGrowth
namespace SeventeenLayer

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1 (large_seed_prime)

private theorem prime354689 : Nat.Prime 354689 := by
  refine lucas_primality 354689 (3: ZMod 354689) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 354689-1=2^7*17^1*163^1 by decide] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with u|u|u
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow u)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 17)).mp (hr.dvd_of_dvd_pow u)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 163)).mp (hr.dvd_of_dvd_pow u)
    subst r; reduce_mod_char; decide
private theorem prime5641 : Nat.Prime 5641 := by
  refine lucas_primality 5641 (14: ZMod 5641) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 5641-1=2^3*3^1*5^1*47^1 by decide] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with u|u|u|u
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow u)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow u)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp (hr.dvd_of_dvd_pow u)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 47)).mp (hr.dvd_of_dvd_pow u)
    subst r; reduce_mod_char; decide
private theorem prime733331 : Nat.Prime 733331 := by
  refine lucas_primality 733331 (7: ZMod 733331) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 733331-1=2^1*5^1*13^1*5641^1 by decide] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with u|u|u|u
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow u)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp (hr.dvd_of_dvd_pow u)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 13)).mp (hr.dvd_of_dvd_pow u)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr prime5641).mp (hr.dvd_of_dvd_pow u)
    subst r; reduce_mod_char; decide
private theorem prime6389 : Nat.Prime 6389 := by
  refine lucas_primality 6389 (2: ZMod 6389) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 6389-1=2^2*1597^1 by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with u|u
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow u)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 1597)).mp (hr.dvd_of_dvd_pow u)
    subst r; reduce_mod_char; decide
private theorem prime1035019 : Nat.Prime 1035019 := by
  refine lucas_primality 1035019 (3: ZMod 1035019) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 1035019-1=2^1*3^4*6389^1 by decide] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with u|u|u
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow u)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow u)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr prime6389).mp (hr.dvd_of_dvd_pow u)
    subst r; reduce_mod_char; decide
private theorem prime2428691128313288513 : Nat.Prime 2428691128313288513 := by
  refine lucas_primality 2428691128313288513 (3: ZMod 2428691128313288513) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 2428691128313288513-1=2^6*17^2*173^1*733331^1*1035019^1 by decide] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with u|u|u|u|u
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow u)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 17)).mp (hr.dvd_of_dvd_pow u)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 173)).mp (hr.dvd_of_dvd_pow u)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr prime733331).mp (hr.dvd_of_dvd_pow u)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr prime1035019).mp (hr.dvd_of_dvd_pow u)
    subst r; reduce_mod_char; decide
/-- A concrete residue-two factor of the primitive layer is automatically below B. -/
private theorem explicit_bound {n q B i w : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z∈S ↔ z.Prime ∧ z≠2 ∧ z^2∣n)
    (ha : padicValNat 2 n%8=4) (hq : 5≤n.factorization q)
    (uniq : ∀z∈n.primeFactors, z%3=2 → n.factorization z%2=1 → z=q)
    (cut : ∀z∈S, z∣2^padicValNat 2 n+1 → z≤B)
    (idx : 17^i∣padicValNat 2 n) (wp:w.Prime) (w3:w%3=2) (wd:w∣2^(4*17^i)+1) : w≤B := by
  have c : Nat.Coprime 4 (17^i) := (by decide : Nat.Coprime 4 17).pow_right _
  obtain ⟨v,hv⟩ := c.mul_dvd_of_dvd_of_dvd (by omega : 4∣padicValNat 2 n) idx
  have vo : Odd v := by
    apply Nat.odd_iff.mpr
    by_contra! hv0
    obtain ⟨r,hr⟩ := (by omega : 2∣v)
    have dv : 8∣padicValNat 2 n := ⟨17^i*r,by rw [hv,hr]; ring⟩
    omega
  have lift := vo.nat_add_dvd_pow_add_pow (2^(4*17^i)) 1
  rw [one_pow,←pow_mul,←hv] at lift
  have wn := Nat.mem_primeFactors.mpr ⟨wp,wd.trans lift,by positivity⟩
  by_contra! big
  have r := (large_seed_prime h hS (by omega) hq uniq cut wn big).2.1
  omega

set_option maxRecDepth 8000 in
theorem first_two {n q B : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z∈S ↔ z.Prime ∧ z≠2 ∧ z^2∣n)
    (ha : padicValNat 2 n%8=4) (_hB : 17≤B) (hq : 5≤n.factorization q)
    (uniq : ∀z∈n.primeFactors, z%3=2 → n.factorization z%2=1 → z=q)
    (cut : ∀z∈S, z∣2^padicValNat 2 n+1 → z≤B) :
    (17∣padicValNat 2 n → 354689≤B) ∧ (289∣padicValNat 2 n → 2428691128313288513≤B) := by
  constructor
  · intro idx
    exact explicit_bound (i:=1) h hS ha hq uniq cut (by simpa using idx) prime354689 (by decide) (by decide)
  · intro idx
    exact explicit_bound (i:=2) h hS ha hq uniq cut (by simpa using idx) prime2428691128313288513 (by decide) (by decide +kernel)

end SeventeenLayer

/- Fresh residue-two divisors bound common prime powers in the binary exponent. -/
namespace CommonBinaryPrime
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
/-- The odd shell is congruent to its exponent modulo every divisor of the old factor. -/
theorem shell {x d : ℕ} (hd : Odd d) :
    ∃ Q : ℕ, x^d+1=(x+1)*Q ∧ ∀ p, p ∣ x+1 → Q%p=d%p := by
  obtain ⟨Q,hQ⟩ := (show x+1∣x^d+1 by simpa only [one_pow] using hd.nat_add_dvd_pow_add_pow x 1)
  refine ⟨Q,hQ,?_⟩
  have hcast : (x:ℤ)^d+1=((x:ℤ)+1)*Q := by exact_mod_cast hQ
  have hgeo := geom_sum_mul_neg (-(x:ℤ)) d
  rw [hd.neg_pow] at hgeo
  have eq : (Q:ℤ)=∑ i∈Finset.range d, (-(x:ℤ))^i := by
    apply mul_right_cancel₀ (show (x:ℤ)+1 ≠ 0 by positivity)
    linear_combination -hcast - hgeo
  intro p hp
  have hzero := (ZMod.natCast_eq_zero_iff (x+1) p).mpr hp
  push_cast at hzero
  have hneg : -(x:ZMod p)=1 := by linear_combination -hzero
  have hf := congrArg (Int.castRingHom (ZMod p)) eq
  exact (ZMod.natCast_eq_natCast_iff' Q d p).mp (by simpa [hneg] using hf)

theorem fresh {p x : ℕ} (hp : p.Prime) (h2 : p≠2) (h3 : p%3=2)
    (hx : x%3=1) (hdiv : p∣x+1) : ∃ w : ℕ, w.Prime ∧ w%3=2 ∧ w≠p ∧
    w∣x^p+1 ∧ ¬w∣x+1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have odd := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left h2)
  obtain ⟨Q,hQ,rule⟩ := shell (x:=x) odd
  have hQ0 : Q≠0 := by rintro rfl; simp at hQ
  have hpQ := Nat.dvd_of_mod_eq_zero ((rule p hdiv).trans (Nat.mod_self p))
  obtain ⟨R,hR⟩ := hpQ
  have hR0 : R≠0 := by rintro rfl; simp_all
  have hxp : ¬p∣x := fun h => hp.not_dvd_one ((Nat.dvd_add_right h).mp hdiv)
  have val := padicValNat.pow_add_pow (p:=p) (x:=x) (y:=1) (by omega) hdiv hxp odd
  rw [one_pow,hQ,padicValNat.mul (by omega) hQ0,padicValNat.self hp.one_lt] at val
  have hval : padicValNat p R=0 := by
    rw [hR,padicValNat.mul hp.ne_zero hR0,padicValNat.self hp.one_lt] at val
    omega
  have hno : ¬p∣R := fun h => (dvd_iff_padicValNat_ne_zero hR0).mp h hval
  have xp : x^p%3=1 := by
    have hx' : x ≡ 1 [MOD 3] := hx
    have hh := hx'.pow p
    rw [one_pow] at hh
    exact hh
  have r3 : R%3=2 := by
    have eq := congrArg (·%3) hQ
    rw [Nat.add_mod (x^p),xp,Nat.mul_mod (x+1),Nat.add_mod x,hx,hR,Nat.mul_mod p,h3] at eq
    rcases (show R%3=0 ∨ R%3=1 ∨ R%3=2 by omega) with hr|hr|hr
    · norm_num [hr] at eq
    · norm_num [hr] at eq
    · exact hr
  obtain ⟨w,hw,hd,hw3⟩ := exists_prime_mod3 R r3
  have hdQ : w∣Q := hR ▸ hd.trans (dvd_mul_left ..)
  have ne : w≠p := fun hh => hno (hh ▸ hd)
  refine ⟨w,hw,hw3,ne,hQ ▸ hdQ.trans (dvd_mul_left ..),?_⟩
  intro ho
  have hdw := Nat.dvd_of_mod_eq_zero ((rule w ho).symm.trans (Nat.mod_eq_zero_of_dvd hdQ))
  exact ne ((Nat.prime_dvd_prime_iff_eq hw hp).mp hdw)

theorem order_certificate {p k z w : ℕ} (hp : p.Prime) (ho : Odd p) (hw : w.Prime)
    (hd : w∣z^(p^(k+1))+1) (hprev : ¬w∣z^(p^k)+1) :
    p^(k+1) ∣ w-1 := by
  let _ : Fact w.Prime := ⟨hw⟩
  have hz := (ZMod.natCast_eq_zero_iff _ w).mpr hd
  push_cast at hz
  have hfull : (-(z:ZMod w))^(p^(k+1))=1 := by
    rw [(show Odd (p^(k+1)) from ho.pow).neg_pow]; linear_combination -hz
  have hshort : (-(z:ZMod w))^(p^k)≠1 := by
    intro h
    rw [(show Odd (p^k) from ho.pow).neg_pow] at h
    apply hprev
    apply (ZMod.natCast_eq_zero_iff _ w).mp
    push_cast
    linear_combination -h
  obtain ⟨e,hle,he⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_iff_pow_eq_one.mpr hfull)
  have eq : e=k+1 := by
    by_contra hh
    have hdv : orderOf (-(z:ZMod w))∣p^k := he ▸ pow_dvd_pow p (by omega)
    exact hshort (orderOf_dvd_iff_pow_eq_one.mp hdv)
  have hne : -(z:ZMod w)≠0 := by
    intro h
    rw [h,zero_pow (pow_ne_zero _ hp.ne_zero)] at hfull
    exact zero_ne_one hfull
  simpa only [he,eq] using ZMod.orderOf_dvd_card_sub_one hne

/-- Every residue-two prime dividing both the binary source and its exponent has
its entire primary contribution to the exponent strictly below the binary-prime cutoff. -/
theorem primary_witness {a p k b : ℕ} (hp : p.Prime) (hp2 : p≠2) (h3 : p%3=2)
    (ha : a=b*p^(k+1)) (hb : Even b) (hdiv : p∣2^a+1) :
    ∃ w : ℕ, w.Prime ∧ w%3=2 ∧ w∣2^a+1 ∧ p^(k+1)∣w-1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let x := 2^b
  have hxa : 2^a=x^(p^(k+1)) := by rw [ha,pow_mul]
  have ho := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left hp2)
  have hx3 : x%3=1 := by
    obtain ⟨j,hj⟩ := hb
    have H : (2^2:ℕ) ≡ 1 [MOD 3] := by decide
    have hh := H.pow j
    rw [←pow_mul,one_pow,show 2*j=b by omega] at hh
    exact hh
  have hd0 : p∣x+1 := by
    rw [hxa] at hdiv
    have H := (ZMod.natCast_eq_zero_iff _ p).mpr hdiv
    push_cast at H
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    push_cast
    rwa [ZMod.pow_card_pow] at H
  have hprev3 : x^(p^k)%3=1 := by
    have H : x ≡ 1 [MOD 3] := hx3
    have hh := H.pow (p^k)
    rw [one_pow] at hh
    exact hh
  have hdprev : p∣x^(p^k)+1 :=
    hd0.trans (by simpa only [one_pow] using (show Odd (p^k) from ho.pow).nat_add_dvd_pow_add_pow x 1)
  obtain ⟨w,hw,hw3,_,hdw,hnot⟩ := fresh hp hp2 h3 hprev3 hdprev
  rw [←pow_mul,←pow_succ] at hdw
  have dv := order_certificate hp ho hw hdw hnot
  exact ⟨w,hw,hw3,hxa ▸ hdw,dv⟩




open NinthGrowth (extra_two)

theorem sharp_witness {a p j : ℕ} (ha : a%8=4)
    (hp : p.Prime) (hp2 : p≠2) (h3 : p%3=2) (idx : p^(j+1)∣a) (hdiv : p∣2^a+1) :
    ∃ w : ℕ, w.Prime ∧ w%3=2 ∧ w∣2^a+1 ∧ 16*p^(j+1)∣w-1 ∧ 16*p^(j+1)<w := by
  obtain ⟨b,hb⟩ := idx
  have hodd := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left hp2)
  have ha2 : a%2=0 := by omega
  have hbe : Even b := by
    rw [hb,Nat.mul_mod,Nat.odd_iff.mp (show Odd (p^(j+1)) from hodd.pow),one_mul,Nat.mod_mod] at ha2
    exact Nat.even_iff.mpr ha2
  obtain ⟨w,hw,hw3,hwroot,hwi⟩ := primary_witness hp hp2 h3 (hb.trans (Nat.mul_comm ..)) hbe hdiv
  have hw2 : w≠2 := by
    rintro rfl
    have := dvd_pow_self 2 (by omega : a≠0)
    omega
  have hd16 : 16∣w-1 := extra_two hw hw2 (by decide : 2≤2) (by omega : 4∣a) hwroot
  have cop : Nat.Coprime 16 (p^(j+1)) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm)).pow_left 4).pow_right _
  have dv := cop.mul_dvd_of_dvd_of_dvd hd16 hwi
  have := Nat.le_of_dvd (show 0<w-1 by have := hw.two_le; omega) dv
  exact ⟨w,hw,hw3,hwroot,dv,by omega⟩

theorem sharp_bound {a B p k : ℕ} (ha : a%8=4) (hB : 17≤B)
    (hp : p.Prime) (hp2 : p≠2) (h3 : p%3=2) (idx : p^k∣a) (hdiv : p∣2^a+1)
    (cap : ∀ w : ℕ, w.Prime → w%3=2 → w∣2^a+1 → w≤B) : 16*p^k<B := by
  cases k with
  | zero => simpa using (by omega : 16<B)
  | succ j =>
    obtain ⟨w,hw,hw3,hwroot,_,hbig⟩ := sharp_witness ha hp hp2 h3 idx hdiv
    exact hbig.trans_le (cap w hw hw3 hwroot)

theorem terminal {a : ℕ} (ha : a%8=4) :
    ∃ r : ℕ, r.Prime ∧ r%3=2 ∧ r∣2^a+1 ∧ ¬r∣a ∧
      ∀ p : ℕ, p.Prime → p%3=2 → p∣2^a+1 → p≤r := by
  let T := (2^a+1).primeFactors.filter (fun p => p%3=2)
  have h0 : 2^a+1≠0 := by positivity
  have hd17 : 17∣2^a+1 := by
    have h := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul (z:=2) (e0:=4) ha
    simpa [add_comm] using h
  have non : T.Nonempty := ⟨17,Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide,hd17,h0⟩,by decide⟩⟩
  let r := T.max' non
  obtain ⟨hpf,hr3⟩ := Finset.mem_filter.mp (show r∈T from Finset.max'_mem T non)
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hpf
  have bound (w : ℕ) (hw : w.Prime) (h3 : w%3=2) (hdw : w∣2^a+1) : w≤r :=
    Finset.le_max' T w (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hw,hdw,h0⟩,h3⟩)
  refine ⟨r,hp,hr3,hd,?_,bound⟩
  intro hr
  have hr2 : r≠2 := by
    rintro he; rw [he] at hd
    have := dvd_pow_self 2 (by omega : a≠0); omega
  obtain ⟨w,hw,hw3,hwroot,_,hwbig⟩ := sharp_witness (j:=0) ha hp hr2 hr3 (by simpa using hr) hd
  have := bound w hw hw3 hwroot
  simp only [zero_add,pow_one] at hwbig
  omega

end CommonBinaryPrime

/- Cutoffs from distinct simultaneous binary seed primes and ordinary successor factors. -/
namespace BinaryPairCutoff
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact2_eq fact_pos cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src two_src le_fact_of_sq)

/-- A pair of odd binary primes with r dividing s+1 forces at least r in the cutoff. -/
theorem pair_bound {n B r s : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z∈S ↔ z.Prime ∧ z≠2 ∧ z^2∣n)
    (cap : ∀ z∈S, z ∣ 2^(padicValNat 2 n)+1 → z≤B)
    (hr : r.Prime) (hr2 : r≠2) (hs : s.Prime) (hs2 : s≠2)
    (rr : r∣2^(padicValNat 2 n)+1) (ss : s∣2^(padicValNat 2 n)+1)
    (rs : r∣s+1) (hrs : r ≤ s) : r≤B := by
  by_contra h
  have h2 : 2∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have ss' : s∣1+2^n.factorization 2 := by rwa [fact2_eq,add_comm]
  have rr' : r∣1+2^n.factorization 2 := by rwa [fact2_eq,add_comm]
  have sn := dvd_of_dvd_two_mul (cop2 hs hs2) (dvd_two_mul_of_src hn h2 ss')
  have spf := Nat.mem_primeFactors.mpr ⟨hs,sn,hn.2.ne'⟩
  have sN : s∉S := fun hmem => h (hrs.trans (cap s hmem ss))
  have slo := fact_pos spf
  have shi : ¬2≤n.factorization s := fun e =>
    sN ((hS s).mpr ⟨hs,hs2,(hs.pow_dvd_iff_le_factorization hn.2.ne').mpr e⟩)
  have sq := two_src hn h2 spf hs2.symm rr' (c:=r) (by
    rw [show n.factorization s=1 by omega,pow_one,add_comm]; exact rs)
  exact h (cap r ((hS r).mpr ⟨hr,hr2,(hr.pow_dvd_iff_le_factorization hn.2.ne').mpr
    (le_fact_of_sq hn.2.ne' hr hr2 sq)⟩) rr)

theorem odd_lift {a t : ℕ} (ha : a%8=4) (hu : t∣a/4) : 2^(4*t)+1 ∣ 2^a+1 := by
  obtain ⟨k,hk⟩ := hu
  have hodd : Odd (a/4) := Nat.odd_iff.mpr (by omega)
  rw [hk] at hodd
  have hko : Odd k := (Nat.odd_mul.mp hodd).2
  have lift := Odd.nat_add_dvd_pow_add_pow (2^(4*t)) 1 hko
  have eq : a=4*t*k := by
    calc a=4*(a/4) := by omega
         _=4*t*k := by rw [hk]; ring
  rwa [one_pow,←pow_mul,←eq] at lift

theorem index_pair {n B r s t : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z∈S ↔ z.Prime ∧ z≠2 ∧ z^2∣n)
    (cap : ∀ z∈S, z ∣ 2^(padicValNat 2 n)+1 → z≤B)
    (ha : padicValNat 2 n%8=4) (hu : t∣padicValNat 2 n/4)
    (hr : r.Prime) (hr2 : r≠2) (hs : s.Prime) (hs2 : s≠2)
    (rr : r∣2^(4*t)+1) (ss : s∣2^(4*t)+1)
    (rs : r∣s+1) (hrs : r ≤ s) : r≤B :=
  pair_bound hn hS cap hr hr2 hs hs2 (rr.trans (odd_lift ha hu)) (ss.trans (odd_lift ha hu)) rs hrs

private theorem dvd_of_pow_neg {p a : ℕ} (h : (2 : ZMod p)^a+1=0) : p∣2^a+1 := by
  apply (ZMod.natCast_eq_zero_iff (2^a+1) p).mp
  push_cast
  exact h

set_option maxRecDepth 10000 in
theorem selected_indices {n B : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z∈S ↔ z.Prime ∧ z≠2 ∧ z^2∣n)
    (cap : ∀ z∈S, z ∣ 2^(padicValNat 2 n)+1 → z≤B)
    (ha : padicValNat 2 n%8=4) :
    (1383∣padicValNat 2 n/4 → 22129≤B) ∧
    (1929∣padicValNat 2 n/4 → 61729≤B) ∧
    (6067∣padicValNat 2 n/4 → 291217≤B) ∧
    (9413∣padicValNat 2 n/4 → 903649≤B) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro hd
    exact index_pair (r:=22129) (s:=44257) hn hS cap ha hd (by norm_num) (by decide) (by norm_num) (by decide) (dvd_of_pow_neg (by reduce_mod_char)) (dvd_of_pow_neg (by reduce_mod_char)) (by decide) (by decide)
  · intro hd
    exact index_pair (r:=61729) (s:=123457) hn hS cap ha hd (by norm_num) (by decide) (by norm_num) (by decide) (dvd_of_pow_neg (by reduce_mod_char)) (dvd_of_pow_neg (by reduce_mod_char)) (by decide) (by decide)
  · intro hd
    exact index_pair (r:=291217) (s:=582433) hn hS cap ha hd (by norm_num) (by decide) (by norm_num) (by decide) (dvd_of_pow_neg (by reduce_mod_char)) (dvd_of_pow_neg (by reduce_mod_char)) (by decide) (by decide)
  · intro hd
    exact index_pair (r:=903649) (s:=1807297) hn hS cap ha hd (by norm_num) (by decide) (by norm_num) (by decide) (dvd_of_pow_neg (by reduce_mod_char)) (dvd_of_pow_neg (by reduce_mod_char)) (by decide) (by decide)
end BinaryPairCutoff

/- Bounds for prime powers in the binary exponent give a bound for the isolated seed product. -/
namespace PrimePowerEnvelope

theorem factorial_dvd {a M : ℕ} (ha : a % 8 = 4)
    (oddBound : ∀ p k : ℕ, p.Prime → p ≠ 2 → 0 < k → p^k ∣ a → p^k ≤ M) :
    a ∣ (max 4 M).factorial := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hpa
  apply Nat.dvd_factorial (pow_pos hp.pos _)
  by_cases zero : k = 0
  · simp [zero]
  by_cases two : p = 2
  · subst p
    have hk : k ≤ 2 := by
      by_contra! h
      have e : 8 ∣ a := (show (2:ℕ)^3 ∣ 2^k from pow_dvd_pow 2 h).trans hpa
      omega
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans (le_max_left 4 M)
  · exact (oddBound p k hp two (by omega) hpa).trans (le_max_right 4 M)

theorem factorial_bound {a M : ℕ} (ha : a % 8 = 4)
    (oddBound : ∀ p k : ℕ, p.Prime → p ≠ 2 → 0 < k → p^k ∣ a → p^k ≤ M) :
    a ≤ (max 4 M).factorial :=
  Nat.le_of_dvd (Nat.factorial_pos _) (factorial_dvd ha oddBound)

theorem combine {a B T U V : ℕ} (ha : a % 8 = 4)
    (three : ∀ k : ℕ, 0 < k → 3^k ∣ a → 3^k ≤ T)
    (split : ∀ p k : ℕ, p.Prime → p%3=1 → 0 < k → p^k ∣ a → p^k ≤ U)
    (inert : ∀ p k : ℕ, p.Prime → p≠2 → p%3=2 → ¬p∣2^a+1 → 0 < k → p^k ∣ a → p^k ≤ V)
    (common : ∀ p k : ℕ, p.Prime → p≠2 → p%3=2 → p∣2^a+1 → 0 < k → p^k ∣ a → p^k ≤ B) :
    a ≤ (max 4 (max B (max T (max U V)))).factorial := by
  apply factorial_bound ha
  intro p k hp h2 hk hd
  by_cases p3 : p = 3
  · subst p
    have h := three k hk hd
    omega
  have nz : p%3≠0 := fun h => p3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
    (Nat.dvd_of_mod_eq_zero h)).symm
  by_cases pos : p%3=1
  · have h := split p k hp pos hk hd
    omega
  by_cases seed : p∣2^a+1
  · have h := common p k hp h2 (by omega) seed hk hd
    omega
  · have h := inert p k hp h2 (by omega) seed hk hd
    omega

theorem isolated_le {a : ℕ} {F : Finset ℕ} (hF : F ⊆ (2^a+1).primeFactors) :
    ∏ p ∈ F, p ≤ 2^a+1 := by
  have h := Finset.prod_dvd_prod_of_subset F _ (fun p : ℕ => p) hF
  exact Nat.le_of_dvd (by positivity) (h.trans (Nat.prod_primeFactors_dvd _))

theorem isolated_bound {a A : ℕ} {F : Finset ℕ} (hF : F ⊆ (2^a+1).primeFactors) (ha : a≤A) :
    ∏ p ∈ F, p ≤ (2^A+1)*2^(a/2) := by
  calc
    _ ≤ 2^a+1 := isolated_le hF
    _ ≤ 2^A+1 := Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) ha) 1
    _ ≤ (2^A+1)*2^(a/2) := Nat.le_mul_of_pos_right _ (by positivity)

theorem exact_product {n a A B : ℕ} (ha : a ≤ A) :
    (∏ p ∈ (2^a+1).primeFactors with B<p ∧ p%12=1 ∧ n.factorization p=1 ∧
      (∀ z ∈ n.primeFactors.erase 2, ¬ p ∣ 1+z^n.factorization z), p) ≤
      (2^A+1)*2^(a/2) :=
  isolated_bound (Finset.filter_subset ..) ha

end PrimePowerEnvelope

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1

/-- Bound the powers of three in the binary exponent. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ M : ℕ, ∀ n a q : ℕ, Erdos1052.IsUnitaryPerfect n → a = padicValNat 2 n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) → 2 ≤ S.card →
    n.factorization 3 = 1 → a % 8 = 4 → 17 ∈ S → 17 ≤ B → n.factorization 17 % 2 = 0 →
    (n.factorization 17 % 8 = 4 → 41761 ∣ n) → (a % 24 = 12 → 241 ∣ n) →
    q ∈ S → q ≠ 17 → q % 3 = 2 → n.factorization q % 2 = 1 → 5 ≤ n.factorization q →
    (∀ z ∈ n.primeFactors, z % 3 = 2 → n.factorization z % 2 = 1 → z = q) →
    (∀ z ∈ S, z^2 ∣ 2^a+1 ∨ ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ z ∧ z ∣ 1+r^n.factorization r) →
    (∀ p ∈ S, p ∣ 2^a+1 → p ≤ B) →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → p % 3 = 2 → p^k ∣ a → p ∣ 2^a+1 → 16*p^k < B) →
    (∃ r : ℕ, r.Prime ∧ r % 3 = 2 ∧ r ∣ 2^a+1 ∧ ¬ r ∣ a ∧ r ≤ B ∧
      ∀ t : ℕ, t.Prime → t % 3 = 2 → t ∣ 2^a+1 → t ≤ r) →
    ((17 ∣ a → 354689 ≤ B) ∧ (289 ∣ a → 2428691128313288513 ≤ B)) →
    ((1383 ∣ a/4 → 22129 ≤ B) ∧ (1929 ∣ a/4 → 61729 ≤ B) ∧
      (6067 ∣ a/4 → 291217 ≤ B) ∧ (9413 ∣ a/4 → 903649 ≤ B)) →
    ∀ k : ℕ, 0 < k → 3^k ∣ a → 3^k ≤ M

/-- Bound individual prime powers of residue-one index. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ M : ℕ, ∀ n a q : ℕ, Erdos1052.IsUnitaryPerfect n → a = padicValNat 2 n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) → 2 ≤ S.card →
    n.factorization 3 = 1 → a % 8 = 4 → 17 ∈ S → 17 ≤ B → n.factorization 17 % 2 = 0 →
    (n.factorization 17 % 8 = 4 → 41761 ∣ n) → (a % 24 = 12 → 241 ∣ n) →
    q ∈ S → q ≠ 17 → q % 3 = 2 → n.factorization q % 2 = 1 → 5 ≤ n.factorization q →
    (∀ z ∈ n.primeFactors, z % 3 = 2 → n.factorization z % 2 = 1 → z = q) →
    (∀ z ∈ S, z^2 ∣ 2^a+1 ∨ ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ z ∧ z ∣ 1+r^n.factorization r) →
    (∀ p ∈ S, p ∣ 2^a+1 → p ≤ B) →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → p % 3 = 2 → p^k ∣ a → p ∣ 2^a+1 → 16*p^k < B) →
    (∃ r : ℕ, r.Prime ∧ r % 3 = 2 ∧ r ∣ 2^a+1 ∧ ¬ r ∣ a ∧ r ≤ B ∧
      ∀ t : ℕ, t.Prime → t % 3 = 2 → t ∣ 2^a+1 → t ≤ r) →
    ((17 ∣ a → 354689 ≤ B) ∧ (289 ∣ a → 2428691128313288513 ≤ B)) →
    ((1383 ∣ a/4 → 22129 ≤ B) ∧ (1929 ∣ a/4 → 61729 ≤ B) ∧
      (6067 ∣ a/4 → 291217 ≤ B) ∧ (9413 ∣ a/4 → 903649 ≤ B)) →
    ∀ p k : ℕ, p.Prime → p % 3 = 1 → 0 < k → p^k ∣ a → p^k ≤ M

/-- Bound individual residue-two prime powers whose base does not divide the binary source. -/
def H3 : Prop :=
  ∀ B : ℕ, ∃ M : ℕ, ∀ n a q : ℕ, Erdos1052.IsUnitaryPerfect n → a = padicValNat 2 n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) → 2 ≤ S.card →
    n.factorization 3 = 1 → a % 8 = 4 → 17 ∈ S → 17 ≤ B → n.factorization 17 % 2 = 0 →
    (n.factorization 17 % 8 = 4 → 41761 ∣ n) → (a % 24 = 12 → 241 ∣ n) →
    q ∈ S → q ≠ 17 → q % 3 = 2 → n.factorization q % 2 = 1 → 5 ≤ n.factorization q →
    (∀ z ∈ n.primeFactors, z % 3 = 2 → n.factorization z % 2 = 1 → z = q) →
    (∀ z ∈ S, z^2 ∣ 2^a+1 ∨ ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ z ∧ z ∣ 1+r^n.factorization r) →
    (∀ p ∈ S, p ∣ 2^a+1 → p ≤ B) →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → p % 3 = 2 → p^k ∣ a → p ∣ 2^a+1 → 16*p^k < B) →
    (∃ r : ℕ, r.Prime ∧ r % 3 = 2 ∧ r ∣ 2^a+1 ∧ ¬ r ∣ a ∧ r ≤ B ∧
      ∀ t : ℕ, t.Prime → t % 3 = 2 → t ∣ 2^a+1 → t ≤ r) →
    ((17 ∣ a → 354689 ≤ B) ∧ (289 ∣ a → 2428691128313288513 ≤ B)) →
    ((1383 ∣ a/4 → 22129 ≤ B) ∧ (1929 ∣ a/4 → 61729 ≤ B) ∧
      (6067 ∣ a/4 → 291217 ≤ B) ∧ (9413 ∣ a/4 → 903649 ≤ B)) →
    ∀ p k : ℕ, p.Prime → p ≠ 2 → p % 3 = 2 → ¬ p ∣ 2^a+1 → 0 < k → p^k ∣ a → p^k ≤ M

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro h₁ h₂ h₃ B
  obtain ⟨T,ht⟩ := h₁ B
  obtain ⟨U,hu⟩ := h₂ B
  obtain ⟨V,hv⟩ := h₃ B
  refine ⟨2^(max 4 (max B (max T (max U V)))).factorial+1,?_⟩
  intro n hn S hS hc _ h3 ha _ h17 hB he17 hd17 hd241 hq hsrc hcut
  obtain ⟨q,hqS,hq17,hq3,hodd,hfive,huniq⟩ := hq
  let a := padicValNat 2 n
  have cap (w : ℕ) (hw : w.Prime) (h3 : w%3=2) (hd : w∣2^a+1) : w≤B := by
    by_contra! hh
    have hm := Nat.mem_primeFactors.mpr ⟨hw,hd,by positivity⟩
    have h := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.large_seed_prime hn hS (by omega) hfive huniq hcut hm hh
    omega
  have hbound (p k : ℕ) (hp : p.Prime) (hp2 : p≠2) (h3 : p%3=2) (idx : p^k∣a) (hd : p∣2^a+1) : 16*p^k<B :=
    CommonBinaryPrime.sharp_bound ha hB hp hp2 h3 idx hd cap
  obtain ⟨r,hr,hr3,hrd,hrn,hrmax⟩ := CommonBinaryPrime.terminal ha
  have hterm : ∃ r : ℕ,r.Prime ∧ r%3=2 ∧ r∣2^a+1 ∧ ¬r∣a ∧ r≤B ∧ ∀ t : ℕ,t.Prime → t%3=2 → t∣2^a+1 → t≤r :=
    ⟨r,hr,hr3,hrd,hrn,cap r hr hr3 hrd,hrmax⟩
  have h17cut := SeventeenLayer.first_two hn hS ha hB hfive huniq hcut
  have hpair := BinaryPairCutoff.selected_indices hn hS hcut ha
  have t := ht n a q hn rfl S hS hc h3 ha h17 hB he17 hd17 hd241 hqS hq17 hq3 hodd hfive huniq hsrc hcut hbound hterm h17cut hpair
  have u := hu n a q hn rfl S hS hc h3 ha h17 hB he17 hd17 hd241 hqS hq17 hq3 hodd hfive huniq hsrc hcut hbound hterm h17cut hpair
  have v := hv n a q hn rfl S hS hc h3 ha h17 hB he17 hd17 hd241 hqS hq17 hq3 hodd hfive huniq hsrc hcut hbound hterm h17cut hpair
  apply PrimePowerEnvelope.exact_product
  exact PrimePowerEnvelope.combine ha t u v (fun p k hp hp2 h3 hd _ idx => by have := hbound p k hp hp2 h3 idx hd; omega)


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
