import OMAReductions.R_oeis_a230596_R1
import Mathlib

/-!
Zhi-Wei Sun's A230596(i), in the progression n = 7 mod 15.

A quadratic norm detects exactly when there is a representation with first
summand 1. An odd prime divisor of 8n-15 or 8n+17 with sufficiently large
cofactor supplies another explicit representation. The exceptions to the
original representation property have natural density zero by a totient sieve.

All 199 terms of this progression from 22 through 2992 have individually
checked witnesses. H1 is the residual prime case for 8n-15. H2 is the residual balanced
semiprime case. Both involve only prime values of 1+2(n-1)^2, and both can
use the integral conic corresponding to an odd prime p at least 5.

Source: https://oeis.org/A230596
-/

namespace OMA.R_oeis_a230596_R1_H2_R1

open Finset Filter

def H1 : Prop := ∀ n : ℕ, n%15=7 → 2992 < n →
    (1+2*(n-1)*(n-1)).Prime → (8*n-15).Prime →
    (∀ a b : ℕ, a.Prime → a*b=8*n+17 → b<3*a+10) → (∃ p x A B : ℕ, p.Prime ∧ 5 ≤ p ∧ 8*x+1=p^2 ∧ Odd A ∧
    B%2=(n-x)%2 ∧ 2*x+B ≤ n-x ∧ A^2+2*x*B^2=1+2*x*(n-x)^2)

def H2 : Prop := ∀ n a b : ℕ, n%15=7 → 2992 < n →
    (1+2*(n-1)*(n-1)).Prime → a.Prime → b.Prime → 7≤a → a≤b →
    b<3*a+10 → 8*n-15=a*b →
    (∀ c d : ℕ, c.Prime → c*d=8*n+17 → d<3*c+10) → (∃ p x A B : ℕ, p.Prime ∧ 5 ≤ p ∧ 8*x+1=p^2 ∧ Odd A ∧
    B%2=(n-x)%2 ∧ 2*x+B ≤ n-x ∧ A^2+2*x*B^2=1+2*x*(n-x)^2)

lemma triangular (t v : ℕ) (h : t * (t + 1) = 2 * v) : v = t * (t + 1) / 2 := by
  rw [h, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]

lemma plus (r k x : ℕ) (hr : 0 < r) (hx : 2*x = r*(r+1))
    (ho : x ≤ r*k+1) (hp : (2*r+1).Prime) : (∃ first second third prime index : ℕ, 0 < first ∧ first ≤ second ∧ second ≤ third ∧ first + second + third = (x+(2*r+1)*k+2) ∧
    first * second * third = index * (index + 1) / 2 ∧ prime.Prime ∧ prime ≠ 2 ∧ 8 * first + 1 = prime ^ 2) := by
  refine ⟨x, r*k+1, (r+1)*k+1, 2*r+1, r*((r+1)*k+1), ?_, ho, ?_, ?_, ?_, hp, by omega, ?_⟩
  · have hpos : 0 < r*(r+1) := Nat.mul_pos hr (by omega)
    omega
  · nlinarith
  · ring
  · apply triangular
    calc
      _ = (r*(r+1))*(r*k+1)*((r+1)*k+1) := by ring
      _ = _ := by rw [← hx]; ring
  · nlinarith [hx]

lemma minus (r k x : ℕ) (hr : 0 < r) (hk : 0 < k) (hx : 2*x = r*(r+1))
    (ho : x ≤ r*k-1) (hp : (2*r+1).Prime) : (∃ first second third prime index : ℕ, 0 < first ∧ first ≤ second ∧ second ≤ third ∧ first + second + third = (x+(2*r+1)*k-2) ∧
    first * second * third = index * (index + 1) / 2 ∧ prime.Prime ∧ prime ≠ 2 ∧ 8 * first + 1 = prime ^ 2) := by
  have hy : 1 ≤ r*k := Nat.mul_pos hr hk
  have hz : 1 ≤ (r+1)*k := Nat.mul_pos (by omega) hk
  have hy' : r*k - 1 + 1 = r*k := by omega
  have hz' : (r+1)*k - 1 + 1 = (r+1)*k := by omega
  set y := r*k - 1
  set z := (r+1)*k - 1
  change y+1 = r*k at hy'
  change z+1 = (r+1)*k at hz'
  have hcon : (r+1)*y + 1 = r*z := by nlinarith [congrArg (fun m => r*m) hz', congrArg (fun m => (r+1)*m) hy']
  refine ⟨x, y, z, 2*r+1, (r+1)*y, ?_, ho, ?_, ?_, ?_, hp, by omega, ?_⟩
  · have hpos : 0 < r*(r+1) := Nat.mul_pos hr (by omega)
    omega
  · nlinarith [hy', hz']
  · have hs : x+y+z+2 = x+(2*r+1)*k := by nlinarith [hy',hz']
    omega
  · apply triangular
    rw [hcon]
    calc
      _ = (r*(r+1))*y*z := by ring
      _ = _ := by rw [← hx]; ring
  · nlinarith [hx]

lemma oddSquareModEight {p : ℕ} (hp : Odd p) : (p*p)%8 = 1 := by
  obtain ⟨r, hr⟩ := hp
  have hh : p%8 = 1 ∨ p%8 = 3 ∨ p%8 = 5 ∨ p%8 = 7 := by omega
  rw [Nat.mul_mod]
  rcases hh with h | h | h | h <;> rw [h]

lemma congruentFactors {p q : ℕ} (hp : Odd p) (he : (p*q)%8 = 1) : q%8=p%8 := by
  calc
    q%8 = ((p*p)*q)%8 := by rw [Nat.mul_mod, oddSquareModEight hp, one_mul, Nat.mod_mod]
    _ = (p*(p*q))%8 := by rw [Nat.mul_assoc]
    _ = p%8 := by rw [Nat.mul_mod, he, mul_one, Nat.mod_mod]

lemma factorWitness {n p q : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hq : 3*p+10 ≤ q) (hab : p*q+15 = 8*n ∨ 8*n+17 = p*q) : (∃ first second third prime index : ℕ, 0 < first ∧ first ≤ second ∧ second ≤ third ∧ first + second + third = n ∧
    first * second * third = index * (index + 1) / 2 ∧ prime.Prime ∧ prime ≠ 2 ∧ 8 * first + 1 = prime ^ 2) := by
  have he : (p*q)%8 = 1 := by rcases hab with h|h <;> omega
  obtain hcon := congruentFactors (hp.odd_of_ne_two hodd) he
  obtain ⟨r, hr⟩ := hp.odd_of_ne_two hodd
  change p = 2*r+1 at hr
  obtain ⟨x, hx⟩ := Nat.even_mul_succ_self r
  have hxx : 2*x=r*(r+1) := by omega
  let k := (q-p)/8
  have hq' : q=p+8*k := by dsimp [k]; omega
  have hsmall : r+3 ≤ 2*k := by omega
  have hrpos : 0<r := by have := hp.two_le; omega
  have hkpos : 0<k := by omega
  have horder : x+1 ≤ r*k := by
    have h := Nat.mul_le_mul_left r hsmall
    nlinarith [h, hxx]
  have hnum : p*q=8*(x+p*k)+1 := by rw [hq', hr]; nlinarith [hxx]
  rcases hab with h|h
  · have hn : n=x+(2*r+1)*k+2 := by rw [← hr]; omega
    rw [hn]
    exact plus r k x hrpos hxx (by omega) (hr ▸ hp)
  · have hn : n=x+(2*r+1)*k-2 := by rw [← hr]; omega
    rw [hn]
    exact minus r k x hrpos hkpos hxx (by omega) (hr ▸ hp)


lemma normPositive {y : (Zsqrtd (-2))} (hy : y ≠ 0) : 0 < y.norm :=
  lt_of_le_of_ne (Zsqrtd.norm_nonneg (by decide) y) (Ne.symm (fun h => hy ((Zsqrtd.norm_eq_zero_iff (by decide) y).mp h)))

lemma bmodSquare (a : ℤ) (m : ℕ) (hm : 0 < m) :
    4*a.bmod m*a.bmod m ≤ (m:ℤ)*m := by
  have h1 := Int.le_bmod (x:=a) hm
  have h2 := Int.bmod_lt (x:=a) hm
  have hx : 0 ≤ (m:ℤ) + 2*a.bmod m := by omega
  have hy : 0 ≤ (m:ℤ) - 2*a.bmod m := by omega
  nlinarith [mul_nonneg hx hy]

lemma hasEuclideanQuotient (x y : (Zsqrtd (-2))) (hy : y ≠ 0) :
    ∃ q : (Zsqrtd (-2)), (x-y*q).norm < y.norm := by
  let roundedQuotient (x y : (Zsqrtd (-2))) : (Zsqrtd (-2)) :=
    let a := x * star y
    let m := y.norm.natAbs
    ⟨a.re.bdiv m, a.im.bdiv m⟩
  refine ⟨roundedQuotient x y, ?_⟩
  let a := x*star y
  let m := y.norm.natAbs
  have hpos := normPositive hy
  have hcast : (m:ℤ)=y.norm := Int.natAbs_of_nonneg hpos.le
  have hm : 0 < m := by omega
  have hprod : (x-y*roundedQuotient x y)*star y =
      (⟨a.re.bmod m,a.im.bmod m⟩ : (Zsqrtd (-2))) := by
    calc
      _ = a - (y.norm:(Zsqrtd (-2)))*roundedQuotient x y := by dsimp [a]; rw [Zsqrtd.norm_eq_mul_conj]; ring
      _ = _ := by
        ext
        · change a.re-(y.norm*(a.re.bdiv m)+(-2)*0*(a.im.bdiv m)) = a.re.bmod m
          rw [← hcast, Int.bmod_eq_self_sub_mul_bdiv]; ring
        · change a.im-(y.norm*(a.im.bdiv m)+0*(a.re.bdiv m)) = a.im.bmod m
          rw [← hcast, Int.bmod_eq_self_sub_mul_bdiv]; ring
  have hn := congrArg Zsqrtd.norm hprod
  rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj] at hn
  change _ = a.re.bmod m*a.re.bmod m-(-2)*a.im.bmod m*a.im.bmod m at hn
  have h1 := bmodSquare a.re m hm
  have h2 := bmodSquare a.im m hm
  rw [hcast] at h1 h2
  have hlt : (x-y*roundedQuotient x y).norm*y.norm < y.norm*y.norm := by
    nlinarith [mul_pos hpos hpos]
  exact (mul_lt_mul_iff_left₀ hpos).mp hlt

lemma irreduciblePrime {b : (Zsqrtd (-2))} (hir : Irreducible b) : Prime b := by
  classical
  let quo (x y : (Zsqrtd (-2))) : (Zsqrtd (-2)) := if hy : y = 0 then 0 else Classical.choose (hasEuclideanQuotient x y hy)
  letI : EuclideanDomain (Zsqrtd (-2)) := {
    (inferInstance : CommRing (Zsqrtd (-2))), (inferInstance : Nontrivial (Zsqrtd (-2))) with
    quotient := quo
    remainder := fun x y => x-y*quo x y
    quotient_zero := fun x => by simp [quo]
    quotient_mul_add_remainder_eq := fun x y => by ring
    r := fun x y => x.norm.natAbs < y.norm.natAbs
    r_wellFounded := (measure (Int.natAbs ∘ Zsqrtd.norm)).wf
    remainder_lt := fun x y hy => by
      have h : (x-y*quo x y).norm < y.norm := by simpa [quo,hy] using Classical.choose_spec (hasEuclideanQuotient x y hy)
      have h1 := Zsqrtd.norm_nonneg (by decide) (x-y*quo x y)
      have h2 := Zsqrtd.norm_nonneg (by decide) y
      omega
    mul_left_not_lt := fun x y hy => by
      rw [Zsqrtd.norm_mul, Int.natAbs_mul]
      have hp : 0<y.norm.natAbs := by have := normPositive hy; omega
      exact not_lt_of_ge (Nat.le_mul_of_pos_right _ hp) }
  exact irreducible_iff_prime.mp hir

lemma baseNorm (s : ℕ) : ((⟨1,s⟩ : (Zsqrtd (-2)))).norm = (1+2*s*s:ℕ) := by
  change 1*1 - (-2)*(s:ℤ)*s = _
  push_cast; ring

lemma baseDvdCast {s k : ℕ} (hd : (⟨1,s⟩ : (Zsqrtd (-2))) ∣ (k:(Zsqrtd (-2)))) : (1+2*s*s) ∣ k := by
  obtain ⟨b,hb⟩ := hd
  have hr := congrArg Zsqrtd.re hb
  have hi := congrArg Zsqrtd.im hb
  change (k:ℤ) = 1*b.re+(-2)*(s:ℤ)*b.im at hr
  change 0 = 1*b.im+(s:ℤ)*b.re at hi
  apply Int.natCast_dvd_natCast.mp
  refine ⟨b.re, ?_⟩
  push_cast
  nlinarith [congrArg (fun x : ℤ => 2*(s:ℤ)*x) hi]

lemma compositeFactors {s : ℕ} (hs : 0 < s) (hc : ¬(1+2*s*s).Prime) :
    ∃ u v : (Zsqrtd (-2)), (⟨1,s⟩ : (Zsqrtd (-2)))=u*v ∧ ¬ IsUnit u ∧ ¬ IsUnit v := by
  let N := 1+2*s*s
  have hn : 1<N := by dsimp [N]; nlinarith [Nat.mul_pos hs hs]
  change ¬N.Prime at hc
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpd : p ∣ N := Nat.minFac_dvd _
  have hlt : p<N := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hpd) (fun he => hc (he ▸ hp))
  obtain ⟨q,hq⟩ := hpd
  have hqpos : 0 < q := by
    by_contra! h
    have h0 : q=0 := by omega
    rw [h0, mul_zero] at hq
    omega
  have hql : q<N := by rw [hq]; have := hp.two_le; nlinarith [Nat.mul_le_mul_right q hp.two_le]
  have hnu : ¬IsUnit ((⟨1,s⟩ : (Zsqrtd (-2)))) := by
    intro h
    have hh := (Zsqrtd.norm_eq_one_iff' (by decide) ((⟨1,s⟩ : (Zsqrtd (-2))))).mpr h
    rw [baseNorm] at hh
    omega
  have hir : ¬Irreducible ((⟨1,s⟩ : (Zsqrtd (-2)))) := by
    intro hir
    have hd : (⟨1,s⟩ : (Zsqrtd (-2))) ∣ (p:(Zsqrtd (-2)))*(q:(Zsqrtd (-2))) := by
      have h : (p:(Zsqrtd (-2)))*(q:(Zsqrtd (-2))) = (((⟨1,s⟩ : (Zsqrtd (-2)))).norm:(Zsqrtd (-2))) := by rw [baseNorm, Int.cast_natCast]; exact_mod_cast hq.symm
      rw [h,Zsqrtd.norm_eq_mul_conj]
      exact dvd_mul_right _ _
    rcases (irreduciblePrime hir).dvd_or_dvd hd with h|h
    · have h := Nat.le_of_dvd hp.pos (baseDvdCast h); omega
    · have h := Nat.le_of_dvd hqpos (baseDvdCast h); omega
  by_contra h
  apply hir
  refine ⟨hnu, ?_⟩
  intro u v huv
  by_contra hUV
  exact h ⟨u,v,huv,fun hu => hUV (Or.inl hu),fun hv => hUV (Or.inr hv)⟩

lemma imaginaryNonzero {s : ℕ} {u v : (Zsqrtd (-2))} (he : (⟨1,s⟩ : (Zsqrtd (-2)))=u*v) (hu : ¬IsUnit u) :
    u.im ≠ 0 := by
  intro h
  have hre := congrArg Zsqrtd.re he
  change 1=u.re*v.re+(-2)*u.im*v.im at hre
  rw [h] at hre
  have huv : u.re*v.re=1 := by linarith
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp huv with ⟨ha, _⟩|⟨ha,_⟩ <;>
    apply hu <;> apply (Zsqrtd.norm_eq_one_iff' (by decide) u).mp <;>
    simp [Zsqrtd.norm, h, ha]

lemma alternateNorm {s : ℕ} (hs : 0 < s) (hc : ¬(1+2*s*s).Prime) :
    ∃ X Y : ℕ, 1 < X ∧ X%2=1 ∧ Y%2=s%2 ∧ X*X+2*Y*Y=1+2*s*s := by
  obtain ⟨u,v,hb,hu,hv⟩ := compositeFactors hs hc
  have himu := imaginaryNonzero hb hu
  have himv := imaginaryNonzero (hb.trans (mul_comm u v)) hv
  let b := u*star v
  have h0 := congrArg Zsqrtd.re hb
  change 1=u.re*v.re+(-2)*u.im*v.im at h0
  have h1 := congrArg Zsqrtd.im hb
  change (s:ℤ)=u.re*v.im+u.im*v.re at h1
  have hre : b.re=1+4*(u.im*v.im) := by
    change u.re*v.re+(-2)*u.im*(-v.im)=_
    linarith
  have him : b.im=(s:ℤ)-2*(u.re*v.im) := by
    change u.re*(-v.im)+u.im*v.re=_
    linarith
  have hne : u.im*v.im ≠ 0 := mul_ne_zero himu himv
  have hn : b.norm=((⟨1,s⟩ : (Zsqrtd (-2)))).norm := by
    change (u*star v).norm=((⟨1,s⟩ : (Zsqrtd (-2)))).norm
    rw [hb, Zsqrtd.norm_mul, Zsqrtd.norm_mul, Zsqrtd.norm_conj]
  rw [baseNorm] at hn
  change b.re*b.re-(-2)*b.im*b.im=(1+2*s*s:ℕ) at hn
  push_cast at hn
  refine ⟨b.re.natAbs,b.im.natAbs,?_,?_,?_,?_⟩
  · omega
  · omega
  · omega
  · exact_mod_cast (show (b.re.natAbs:ℤ)*b.re.natAbs+2*b.im.natAbs*b.im.natAbs = 1+2*(s:ℤ)*s by
      rw [Int.natCast_natAbs, Int.natCast_natAbs]
      nlinarith [sq_abs b.re,sq_abs b.im])

lemma representsOneOfComposite {s : ℕ} (hs : 0 < s) (hc : ¬(1+2*s*s).Prime) :
    ∃ y z t : ℕ, 1 ≤ y ∧ y ≤ z ∧ y+z=s ∧ y*z=t*(t+1)/2 := by
  obtain ⟨X,Y,hX,hodd,hpar,hn⟩ := alternateNorm hs hc
  have hY : Y<s := by
    by_contra hf
    have hh : s*s ≤ Y*Y := Nat.mul_le_mul (by omega) (by omega)
    nlinarith [Nat.mul_le_mul hX hX]
  let y := (s-Y)/2
  let z := (s+Y)/2
  let t := (X-1)/2
  have hX' : X=2*t+1 := by dsimp [t]; omega
  have hs' : s=y+z := by dsimp [y,z]; omega
  have hY' : z=y+Y := by dsimp [y,z]; omega
  refine ⟨y,z,t,by dsimp [y]; omega,by omega,hs'.symm,triangular _ _ ?_⟩
  rw [hX',hs',hY'] at hn
  rw [hY']; nlinarith

lemma representsOfComposite {s : ℕ} (hs : 0 < s) (hc : ¬(1+2*s*s).Prime) : (∃ first second third prime index : ℕ, 0 < first ∧ first ≤ second ∧ second ≤ third ∧ first + second + third = (s+1) ∧
    first * second * third = index * (index + 1) / 2 ∧ prime.Prime ∧ prime ≠ 2 ∧ 8 * first + 1 = prime ^ 2) := by
  obtain ⟨y,z,t,hy,hyz,hsum,hprod⟩ := representsOneOfComposite hs hc
  exact ⟨1,y,z,3,t,by decide,hy,hyz,by omega,by simpa using hprod,Nat.prime_three,by decide,by decide⟩


lemma primeNormIsIrreducible {b : (Zsqrtd (-2))} {p : ℕ} (hn : b.norm=p) (hp : p.Prime) : Irreducible b := by
  refine ⟨?_,?_⟩
  · intro hu
    have h := (Zsqrtd.norm_eq_one_iff' (by decide) b).mpr hu
    have := hp.two_le
    omega
  · intro u v he
    have hmul : u.norm.natAbs*v.norm.natAbs=p := by
      have h := congrArg Int.natAbs (show u.norm*v.norm=(p:ℤ) by rw [← Zsqrtd.norm_mul, ← he, hn])
      simpa [Int.natAbs_mul] using h
    have hd : u.norm.natAbs ∣ p := ⟨v.norm.natAbs,hmul.symm⟩
    rcases (Nat.dvd_prime hp).mp hd with h|h
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp h)
    · right
      apply Zsqrtd.norm_eq_one_iff.mp
      rw [h] at hmul
      exact (Nat.mul_left_cancel hp.pos (hmul.trans (Nat.mul_one p).symm))

lemma unitReal {u : (Zsqrtd (-2))} (h : IsUnit u) : u.im=0 ∧ (u.re=1 ∨ u.re = -1) := by
  have hn := (Zsqrtd.norm_eq_one_iff' (by decide) u).mpr h
  change u.re*u.re-(-2)*u.im*u.im=1 at hn
  have hi : u.im=0 := by
    by_contra h0
    have hs : 0 < u.im*u.im := mul_self_pos.mpr h0
    nlinarith [sq_nonneg u.re]
  refine ⟨hi,?_⟩
  rw [hi] at hn
  have hh : u.re*u.re=1 := by linarith
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hh with ⟨a,_⟩|⟨a,_⟩
  · exact Or.inl a
  · exact Or.inr a

lemma realOfBaseFactor {s : ℕ} {b : (Zsqrtd (-2))} (hd : (⟨1,s⟩ : (Zsqrtd (-2))) ∣ b) (he : b.norm=((⟨1,s⟩ : (Zsqrtd (-2)))).norm) :
    b.re=1 ∨ b.re = -1 := by
  obtain ⟨u,hu⟩ := hd
  have hb : 0 < ((⟨1,s⟩ : (Zsqrtd (-2)))).norm := by rw [baseNorm]; positivity
  have hn : u.norm=1 := by
    rw [hu,Zsqrtd.norm_mul] at he
    exact mul_left_cancel₀ hb.ne' (he.trans (mul_one _).symm)
  obtain ⟨hi, hr⟩ := unitReal ((Zsqrtd.norm_eq_one_iff' (by decide) u).mp hn)
  have hh := congrArg Zsqrtd.re hu
  change b.re=1*u.re+(-2)*(s:ℤ)*u.im at hh
  rw [hi] at hh
  rcases hr with h|h <;> omega

lemma compositeOfRepresentsOne {s y z t : ℕ} (hy : 0 < y) (hyz : y≤z) (hs : y+z=s)
    (ht : y*z=t*(t+1)/2) : ¬(1+2*s*s).Prime := by
  intro hp
  have htri : 2*(y*z)=t*(t+1) := by
    obtain ⟨a,ha⟩ := Nat.even_mul_succ_self t
    rw [ht,ha]; omega
  have htpos : 0 < t := by
    have h := Nat.mul_pos hy (show 0 < z by omega)
    by_contra h0
    have : t=0 := by omega
    rw [this] at htri; omega
  let b : (Zsqrtd (-2)) := ⟨2*(t:ℤ)+1,(z:ℤ)-y⟩
  have he : b.norm=((⟨1,s⟩ : (Zsqrtd (-2)))).norm := by
    rw [baseNorm]
    change (2*(t:ℤ)+1)*(2*t+1)-(-2)*((z:ℤ)-y)*(z-y) = (1+2*s*s:ℕ)
    push_cast
    have h2 : 2*((y:ℤ)*z)=(t:ℤ)*(t+1) := by exact_mod_cast htri
    rw [← hs]; push_cast; nlinarith
  have hpbase := irreduciblePrime (primeNormIsIrreducible (baseNorm s) hp)
  have hd : (⟨1,s⟩ : (Zsqrtd (-2))) ∣ b*star b := by
    rw [← Zsqrtd.norm_eq_mul_conj, he, Zsqrtd.norm_eq_mul_conj]
    exact dvd_mul_right _ _
  have hreal : b.re=1 ∨ b.re = -1 := by
    rcases hpbase.dvd_or_dvd hd with h|h
    · exact realOfBaseFactor h he
    · simpa only [Zsqrtd.re_star] using realOfBaseFactor h ((Zsqrtd.norm_conj b).trans he)
  change 2*(t:ℤ)+1=1 ∨ 2*(t:ℤ)+1 = -1 at hreal
  omega

theorem representsOneIffComposite {s : ℕ} (hs : 0 < s) :
    (∃ y z t : ℕ, 1 ≤ y ∧ y ≤ z ∧ y+z=s ∧ y*z=t*(t+1)/2) ↔ ¬(1+2*s*s).Prime := by
  constructor
  · rintro ⟨y,z,t,hy,hyz,hsum,ht⟩
    exact compositeOfRepresentsOne hy hyz hsum ht
  · exact representsOneOfComposite hs


lemma totientMulBound (k d : ℕ) (hk : 0 < k) (hd : 0 < d) :
    (k*d).totient ≤ 2*k*d.totient := by
  calc
    (k*d).totient ≤ ((Ico 0 (0+k*d)).filter (fun n => d.Coprime n)).card := by
      rw [Nat.totient_eq_card_coprime, zero_add, ← range_eq_Ico]
      apply card_le_card
      intro n hn
      obtain ⟨hr, hc⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨hr, hc.of_dvd_left (dvd_mul_left d k)⟩
    _ ≤ d.totient*((k*d)/d+1) := Nat.Ico_filter_coprime_le 0 (k*d) hd.ne'
    _ ≤ 2*k*d.totient := by
      rw [Nat.mul_div_cancel _ hd]
      nlinarith [Nat.mul_le_mul_right d.totient (show k+1 ≤ 2*k by omega)]

lemma factorialTotientHarmonic (l : ℕ) :
    (l.factorial.totient:ℝ) * (∑ i ∈ range l, (1/(i+1):ℝ)) ≤ 2*l.factorial := by
  let m := l.factorial
  have hm : 0 < m := Nat.factorial_pos _
  have hdvd (i : ℕ) (hi : i∈range l) : i+1 ∣ m := Nat.dvd_factorial (by omega) (by simpa using hi)
  have hsub : (range l).image (fun i => i+1) ⊆ m.divisors := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨hdvd i hi, hm.ne'⟩
  change (m.totient:ℝ) * _ ≤ 2*m
  rw [mul_sum]
  calc
    _ ≤ ∑ i ∈ range l, (2:ℝ)*((m/(i+1)).totient:ℝ) := by
      apply sum_le_sum
      intro i hi
      have hd := hdvd i hi
      have he : (i+1)*(m/(i+1)) = m := Nat.mul_div_cancel' hd
      have hdpos : 0 < m/(i+1) := Nat.div_pos (Nat.le_of_dvd hm hd) (by omega)
      have hb := totientMulBound (i+1) (m/(i+1)) (by omega) hdpos
      rw [he] at hb
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      have hh : (m.totient:ℝ) ≤ 2 * (↑i+1) * ((m/(i+1)).totient:ℝ) := by exact_mod_cast hb
      linarith
    _ = ∑ d ∈ (range l).image (fun i => i+1), (2:ℝ)*((m/d).totient:ℝ) := by
      rw [sum_image]; intro a ha b hb h; dsimp at h; omega
    _ ≤ ∑ d ∈ m.divisors, (2:ℝ)*((m/d).totient:ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ = 2*m := by
      rw [← mul_sum, Nat.sum_div_divisors m (fun v => (v.totient:ℝ))]
      congr 1
      exact_mod_cast Nat.sum_totient m

lemma arbitrarilySmallTotientRatio (d : ℕ) : ∃ m : ℕ, 0 < m ∧ 16*d*m.totient ≤ m := by
  obtain ⟨l,hl⟩ := (Filter.tendsto_atTop.1 Real.tendsto_sum_range_one_div_nat_succ_atTop (32*(d:ℝ))).exists
  refine ⟨l.factorial, Nat.factorial_pos _, ?_⟩
  have h := factorialTotientHarmonic l
  have h' := mul_le_mul_of_nonneg_left hl (show 0 ≤ (l.factorial.totient:ℝ) by positivity)
  have goal : 16*(d:ℝ)*l.factorial.totient ≤ l.factorial := by nlinarith
  exact_mod_cast goal

lemma coprimeOfFailure {m n : ℕ} (hm : 0 < m) (hn : m*(3*m+10) ≤ 8*n+17)
    (hbad : ¬(∃ first second third prime index : ℕ, 0 < first ∧ first ≤ second ∧ second ≤ third ∧ first + second + third = n ∧
    first * second * third = index * (index + 1) / 2 ∧ prime.Prime ∧ prime ≠ 2 ∧ 8 * first + 1 = prime ^ 2)) : m.Coprime (8*n+17) := by
  by_contra hc
  obtain ⟨p,hp,hpm,q,hq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hple := Nat.le_of_dvd hm hpm
  have hodd : p ≠ 2 := by rintro rfl; omega
  have hprod : p*(3*p+10) ≤ p*q := by
    rw [← hq]
    exact (Nat.mul_le_mul hple (by omega)).trans hn
  have hlarge := Nat.le_of_mul_le_mul_left hprod hp.pos
  exact hbad (factorWitness hp hodd hlarge (Or.inr hq))

lemma sieveBound (E : ℕ → Prop) [DecidablePred E]
    (hE : ∀ n, E n → ¬(∃ first second third prime index : ℕ, 0 < first ∧ first ≤ second ∧ second ≤ third ∧ first + second + third = n ∧
    first * second * third = index * (index + 1) / 2 ∧ prime.Prime ∧ prime ≠ 2 ∧ 8 * first + 1 = prime ^ 2)) (m N : ℕ) (hm : 0 < m) :
    ((range N).filter E).card ≤ m*(3*m+10)+m.totient*((8*N+17)/m+1) := by
  classical
  let B := m*(3*m+10)
  let large := (range N).filter (fun n => E n ∧ B ≤ n)
  have hsub : (range N).filter E ⊆ range B ∪ large := by
    intro n hn
    obtain ⟨hn,hbad⟩ := mem_filter.mp hn
    by_cases h : n < B
    · exact mem_union_left _ (mem_range.mpr h)
    · exact mem_union_right _ (mem_filter.mpr ⟨hn,hbad,by omega⟩)
  have hlarge : large.card ≤ ((Ico 0 (0+(8*N+17))).filter (fun n => m.Coprime n)).card := by
    apply card_le_card_of_injOn (fun n => 8*n+17)
    · intro n hn
      obtain ⟨hn,hbad,hB⟩ := mem_filter.mp hn
      have hn' := mem_range.mp hn
      change 8*n+17 ∈ (Ico 0 (0+(8*N+17))).filter (fun v => m.Coprime v)
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, coprimeOfFailure hm (by dsimp [B] at hB; omega) (hE n hbad)⟩
    · intro a ha b hb h; dsimp at h; omega
  calc
    ((range N).filter E).card ≤ (range B ∪ large).card := card_le_card hsub
    _ ≤ (range B).card+large.card := card_union_le _ _
    _ ≤ _ := by rw [card_range]; exact Nat.add_le_add_left (hlarge.trans (Nat.Ico_filter_coprime_le 0 _ hm.ne')) B

theorem densityZero (E : ℕ → Prop) [DecidablePred E]
    (hE : ∀ n, E n → ¬(∃ first second third prime index : ℕ, 0 < first ∧ first ≤ second ∧ second ≤ third ∧ first + second + third = n ∧
    first * second * third = index * (index + 1) / 2 ∧ prime.Prime ∧ prime ≠ 2 ∧ 8 * first + 1 = prime ^ 2)) (d : ℕ) : ∃ N₀, ∀ N ≥ N₀, d*((range N).filter E).card ≤ N := by
  obtain ⟨m, hm, hratio⟩ := arbitrarilySmallTotientRatio d
  let B := m*(3*m+10)
  let C := m*B+m.totient*(17+m)
  refine ⟨2*d*C, ?_⟩
  intro N hN
  have hb := Nat.mul_le_mul_left m (sieveBound E hE m N hm)
  have hdiv := Nat.div_mul_le_self (8*N+17) m
  have hdiv' := Nat.mul_le_mul_left m.totient hdiv
  have hmain : m*((range N).filter E).card ≤ C+8*m.totient*N := by
    dsimp [C,B]
    nlinarith
  have hmain' := Nat.mul_le_mul_left (2*d) hmain
  have hratio' := Nat.mul_le_mul_right N hratio
  have hcover : 2*d*C ≤ m*N := hN.trans (Nat.le_mul_of_pos_left N hm)
  have htotal : (2*m)*(d*((range N).filter E).card) ≤ (2*m)*N := by nlinarith
  exact Nat.le_of_mul_le_mul_left htotal (by positivity)


set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
lemma finiteRange (n : ℕ) (hr : n%15=7) (hn : 7<n) (hbound : n≤2992) : (∃ first second third prime index : ℕ, 0 < first ∧ first ≤ second ∧ second ≤ third ∧ first + second + third = n ∧
    first * second * third = index * (index + 1) / 2 ∧ prime.Prime ∧ prime ≠ 2 ∧ 8 * first + 1 = prime ^ 2) := by
  let rows : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
    (3, 5, 14, 5, 20), (3, 5, 29, 5, 29), (1, 9, 42, 3, 27),
    (3, 9, 55, 5, 54), (1, 15, 66, 3, 44), (6, 34, 57, 7, 152),
    (1, 6, 105, 3, 35), (1, 36, 90, 3, 80), (1, 66, 75, 3, 99),
    (21, 66, 70, 13, 440), (1, 6, 165, 3, 44), (3, 14, 170, 5, 119),
    (6, 15, 181, 7, 180), (1, 21, 195, 3, 90), (1, 12, 219, 3, 72),
    (1, 45, 201, 3, 134), (1, 57, 204, 3, 152), (1, 105, 171, 3, 189),
    (1, 36, 255, 3, 135), (3, 59, 245, 5, 294), (6, 50, 266, 7, 399),
    (1, 30, 306, 3, 135), (3, 9, 340, 5, 135), (3, 25, 339, 5, 225),
    (1, 69, 312, 3, 207), (1, 21, 375, 3, 125), (1, 75, 336, 3, 224),
    (15, 95, 317, 11, 950), (6, 45, 391, 7, 459), (3, 65, 389, 5, 389),
    (1, 222, 249, 3, 332), (3, 69, 415, 5, 414), (1, 150, 351, 3, 324),
    (1, 27, 489, 3, 162), (1, 69, 462, 3, 252), (1, 6, 540, 3, 80),
    (1, 45, 516, 3, 215), (1, 84, 492, 3, 287), (1, 39, 552, 3, 207),
    (3, 44, 560, 5, 384), (3, 169, 450, 5, 675), (21, 170, 446, 13, 1784),
    (1, 9, 642, 3, 107), (3, 95, 569, 5, 569), (1, 36, 645, 3, 215),
    (1, 291, 405, 3, 485), (1, 15, 696, 3, 144), (1, 111, 615, 3, 369),
    (1, 135, 606, 3, 404), (6, 97, 654, 7, 872), (1, 330, 441, 3, 539),
    (3, 10, 774, 5, 215), (1, 42, 759, 3, 252), (1, 210, 606, 3, 504),
    (1, 6, 825, 3, 99), (1, 186, 660, 3, 495), (1, 231, 630, 3, 539),
    (1, 21, 855, 3, 189), (1, 252, 639, 3, 567), (1, 87, 819, 3, 377),
    (1, 24, 897, 3, 207), (3, 35, 899, 5, 434), (3, 174, 775, 5, 899),
    (1, 51, 915, 3, 305), (1, 12, 969, 3, 152), (1, 231, 765, 3, 594),
    (3, 20, 989, 5, 344), (1, 42, 984, 3, 287), (1, 189, 852, 3, 567),
    (1, 144, 912, 3, 512), (1, 195, 876, 3, 584), (1, 57, 1029, 3, 342),
    (1, 15, 1086, 3, 180), (1, 27, 1089, 3, 242), (3, 64, 1065, 5, 639),
    (3, 79, 1065, 5, 710), (1, 30, 1131, 3, 260), (3, 320, 854, 5, 1280),
    (3, 170, 1019, 5, 1019), (1, 219, 987, 3, 657), (1, 21, 1200, 3, 224),
    (1, 165, 1071, 3, 594), (1, 66, 1185, 3, 395), (1, 114, 1152, 3, 512),
    (1, 126, 1155, 3, 539), (1, 495, 801, 3, 890), (3, 74, 1235, 5, 740),
    (3, 189, 1135, 5, 1134), (1, 561, 780, 3, 935), (3, 9, 1345, 5, 269),
    (1, 72, 1299, 3, 432), (6, 17, 1364, 7, 527), (1, 255, 1146, 3, 764),
    (1, 666, 750, 3, 999), (3, 70, 1359, 5, 755), (1, 210, 1236, 3, 720),
    (1, 321, 1140, 3, 855), (1, 9, 1467, 3, 162), (1, 105, 1386, 3, 539),
    (3, 39, 1465, 5, 585), (1, 555, 966, 3, 1035), (1, 6, 1530, 3, 135),
    (1, 417, 1134, 3, 972), (1, 285, 1281, 3, 854), (1, 585, 996, 3, 1079),
    (6, 84, 1507, 7, 1232), (1, 246, 1365, 3, 819), (1, 681, 945, 3, 1134),
    (3, 234, 1405, 5, 1404), (1, 87, 1569, 3, 522), (1, 150, 1521, 3, 675),
    (1, 207, 1479, 3, 782), (1, 309, 1392, 3, 927), (3, 204, 1510, 5, 1359),
    (1, 315, 1416, 3, 944), (1, 6, 1740, 3, 144), (6, 135, 1621, 7, 1620),
    (1, 759, 1017, 3, 1242), (15, 209, 1568, 11, 3135), (1, 12, 1794, 3, 207),
    (1, 96, 1725, 3, 575), (3, 500, 1334, 5, 2000), (1, 759, 1092, 3, 1287),
    (1, 39, 1827, 3, 377), (1, 21, 1860, 3, 279), (1, 72, 1824, 3, 512),
    (6, 130, 1776, 7, 1664), (1, 66, 1860, 3, 495), (1, 102, 1839, 3, 612),
    (3, 279, 1675, 5, 1674), (1, 255, 1716, 3, 935), (1, 831, 1155, 3, 1385),
    (1, 84, 1917, 3, 567), (3, 5, 2009, 5, 245), (1, 369, 1662, 3, 1107),
    (3, 259, 1785, 5, 1665), (1, 375, 1686, 3, 1124), (1, 456, 1620, 3, 1215),
    (3, 994, 1095, 5, 2555), (1, 60, 2046, 3, 495), (1, 51, 2070, 3, 459),
    (3, 284, 1850, 5, 1775), (3, 970, 1179, 5, 2619), (1, 231, 1935, 3, 945),
    (1, 60, 2121, 3, 504), (1, 30, 2166, 3, 360), (6, 31, 2175, 7, 899),
    (1, 96, 2130, 3, 639), (1, 855, 1386, 3, 1539), (1, 180, 2076, 3, 864),
    (1, 66, 2205, 3, 539), (1, 150, 2136, 3, 800), (1, 741, 1560, 3, 1520),
    (1, 195, 2121, 3, 909), (3, 635, 1694, 5, 2540), (3, 335, 2009, 5, 2009),
    (1, 57, 2304, 3, 512), (1, 21, 2355, 3, 314), (1, 21, 2370, 3, 315),
    (6, 22, 2379, 7, 792), (1, 1071, 1350, 3, 1700), (1, 15, 2421, 3, 269),
    (3, 169, 2280, 5, 1520), (1, 477, 1989, 3, 1377), (1, 612, 1869, 3, 1512),
    (1, 381, 2115, 3, 1269), (1, 132, 2379, 3, 792), (1, 459, 2067, 3, 1377),
    (3, 154, 2385, 5, 1484), (1, 465, 2091, 3, 1394), (3, 150, 2419, 5, 1475),
    (1, 732, 1854, 3, 1647), (1, 234, 2367, 3, 1052), (1, 339, 2277, 3, 1242),
    (1, 1101, 1530, 3, 1835), (1, 174, 2472, 3, 927), (3, 69, 2590, 5, 1035),
    (1, 141, 2535, 3, 845), (1, 6, 2685, 3, 179), (3, 65, 2639, 5, 1014),
    (1, 6, 2715, 3, 180), (3, 529, 2205, 5, 2645), (3, 369, 2380, 5, 2295),
    (1, 1302, 1464, 3, 1952), (15, 193, 2574, 11, 3860), (1, 147, 2649, 3, 882),
    (3, 29, 2780, 5, 695), (3, 770, 2054, 5, 3080), (1, 39, 2802, 3, 467),
    (1, 519, 2337, 3, 1557), (1, 771, 2100, 3, 1799), (1, 525, 2361, 3, 1574),
    (3, 34, 2865, 5, 764), (1, 1221, 1695, 3, 2034), (3, 175, 2754, 5, 1700),
    (1, 21, 2925, 3, 350), (1, 156, 2805, 3, 935), (1, 1260, 1716, 3, 2079),
    (1, 456, 2535, 3, 1520)]
  let entry (j : ℕ) := rows[j]?.getD (0,0,0,0,0)
  let valid (j : ℕ) := let w := entry j
    0<w.1 ∧ w.1≤w.2.1 ∧ w.2.1≤w.2.2.1 ∧ w.1+w.2.1+w.2.2.1=22+15*j ∧
    w.1*w.2.1*w.2.2.1=w.2.2.2.2*(w.2.2.2.2+1)/2 ∧ w.2.2.2.1.Prime ∧
    w.2.2.2.1≠2 ∧ 8*w.1+1=w.2.2.2.1^2
  have hevidence : ∀ j : Fin 199, valid j.val := by decide
  let j : Fin 199 := ⟨(n-22)/15, by omega⟩
  have hsum : 22+15*j.val=n := by dsimp [j]; omega
  have h := hevidence j
  dsimp only [valid] at h
  rw [hsum] at h
  let w := entry j.val
  exact ⟨w.1,w.2.1,w.2.2.1,w.2.2.2.1,w.2.2.2.2,h⟩


lemma ofConic {n : ℕ} (h : (∃ p x A B : ℕ, p.Prime ∧ 5 ≤ p ∧ 8*x+1=p^2 ∧ Odd A ∧
    B%2=(n-x)%2 ∧ 2*x+B ≤ n-x ∧ A^2+2*x*B^2=1+2*x*(n-x)^2)) : (∃ first second third prime index : ℕ, 0 < first ∧ first ≤ second ∧ second ≤ third ∧ first + second + third = n ∧
    first * second * third = index * (index + 1) / 2 ∧ prime.Prime ∧ prime ≠ 2 ∧ 8 * first + 1 = prime ^ 2) := by
  obtain ⟨p,x,A,B,hp,hp5,hx,⟨t,ht⟩,hpar,hB,hn⟩ := h
  have hxpos : 0 < x := by
    rw [pow_two] at hx
    nlinarith [Nat.mul_le_mul hp5 hp5]
  let s := n-x
  change B%2=s%2 at hpar
  change 2*x+B ≤ s at hB
  change A^2+2*x*B^2=1+2*x*s^2 at hn
  let y := (s-B)/2
  let z := (s+B)/2
  have hs : s=y+z := by dsimp [y,z]; omega
  have hz : z=y+B := by dsimp [y,z]; omega
  have hspos : x≤n := by dsimp [s] at hB; omega
  refine ⟨x,y,z,p,t,hxpos,by dsimp [y]; omega,by omega,by dsimp [s] at hs; omega,
    triangular _ _ ?_,hp,by omega,hx⟩
  rw [ht,hs,hz] at hn
  rw [hz]; nlinarith only [hn]

lemma balancedFactors {f : ℕ} (hf : 1<f) (hnp : ¬f.Prime)
    (hsmall : ∀ p q : ℕ, p.Prime → p*q=f → q<3*p+10)
    (hlow : ∀ p : ℕ, p.Prime → p ∣ f → 7≤p) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 7≤p ∧ p≤q ∧ q<3*p+10 ∧ f=p*q := by
  let p := f.minFac
  let q := f/p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ f := Nat.minFac_dvd _
  have he : p*q=f := Nat.mul_div_cancel' hd
  have h7 := hlow p hp hd
  have hpq : p≤q := Nat.minFac_le_div (by omega) hnp
  have hqsmall := hsmall p q hp he
  have hqpos : 0 < q := by omega
  have hprime : q.Prime := by
    by_contra hnot
    have hr : q.minFac.Prime := Nat.minFac_prime (by omega)
    have hrdiv : q.minFac ∣ f := dvd_trans (Nat.minFac_dvd q) (he ▸ dvd_mul_left q p)
    have hrp : p ≤ q.minFac := Nat.minFac_le_of_dvd hr.two_le hrdiv
    have hpow := Nat.minFac_sq_le_self hqpos hnot
    have hpp := Nat.mul_le_mul hrp hrp
    nlinarith [Nat.mul_le_mul_right p h7]
  exact ⟨p,q,hp,hprime,h7,hpq,hqsmall,he.symm⟩

theorem main : H1 → H2 → OMA.R_oeis_a230596_R1.H2 := by
  intro h1 h2 n hr hn
  by_cases hbound : n ≤ 2992
  · exact finiteRange n hr hn hbound
  have hnlarge : 2992 < n := by omega
  by_cases hc : (1+2*(n-1)*(n-1)).Prime
  · by_cases hg : ∀ p q : ℕ, p.Prime → p*q=8*n+17 → q<3*p+10
    · by_cases hf : (8*n-15).Prime
      · exact ofConic (h1 n hr hnlarge hc hf hg)
      · by_cases hsmall : ∀ p q : ℕ, p.Prime → p*q=8*n-15 → q<3*p+10
        · have hlow (p : ℕ) (hp : p.Prime) (hd : p ∣ 8*n-15) : 7≤p := by
            by_contra! h
            obtain ⟨k,hk⟩ := hd
            interval_cases p <;> norm_num [Nat.prime_def_lt] at hp <;> omega
          obtain ⟨a,b,ha,hb,h7,hab,hsmall',he⟩ := balancedFactors (by omega) hf hsmall hlow
          exact ofConic (h2 n a b hr hnlarge hc ha hb h7 hab hsmall' he hg)
        · push Not at hsmall
          obtain ⟨p,q,hp,he,hq⟩ := hsmall
          have hodd : p≠2 := by rintro rfl; omega
          exact factorWitness hp hodd hq (Or.inl (by omega))
    · push Not at hg
      obtain ⟨p,q,hp,he,hq⟩ := hg
      have hodd : p≠2 := by rintro rfl; omega
      exact factorWitness hp hodd hq (Or.inr he.symm)
  · have h := representsOfComposite (s:=n-1) (by omega) hc
    simpa [Nat.sub_add_cancel (show 1≤n by omega)] using h


end OMA.R_oeis_a230596_R1_H2_R1
