import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1
import Mathlib

/-!
# Prime divisors shared with the two square-exponent quotients

A counterexample admits a fixed dyadic base and a growing sequence of prime
indices in one primitive residue class. A fixed prime of the core divides one
or both marked successors. Each case has its own finite-prefix valuation
inequality. The two external cases also satisfy a finite modular sieve.

Credit @defvs for the dyadic-base observation and @Progren for the unitary
product factorization. The geometric quotient and order lemmas come from
the merged parent #58349. Notes #299030 and #300175 give the computations.
-/
-- uses note #297026
-- uses note #299030
-- uses note #300175
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H4_R1
open Finset Filter Topology Classical

/-- A prime of the Fermat cofactor supplies both shifts. Their common valuation is exact. -/
def H1 : Prop :=
  ∀ (c u t j : ℕ) (s Y Z : ℕ → ℕ) (S : ℕ → Finset ℕ) (L : Set ℕ),
    let x := 2^(2^u)
    let σ (v : ℕ) := ∏q∈v.primeFactors,(1+q^v.factorization q)
    Odd c → (∀q∈c.primeFactors,2≤c.factorization q) → t∈c.primeFactors → j.Coprime (t-1) →
    (∀n, let a:=2^u*s n*s n
         let v:=2^a*c
         (s n).Prime ∧ Odd (s n) ∧ max (x+1) t<s n ∧ s n%(t-1)=j ∧
         x^(s n)+1=(x+1)*Y n ∧ (x^(s n))^(s n)+1=(x^(s n)+1)*Z n ∧
         Y n∈S n ∧ Z n∈S n ∧ Y n≠Z n ∧ 4≤(S n).card ∧ S n⊆Icc 3 (σ v) ∧
         (∀q∈S n,q.Prime ∧ ¬q∣v) ∧ σ v*(∏q∈S n,(1+q))=2*v*(∏q∈S n,q)) →
    (∀q,∀ᶠ n in atTop,q∈S n ↔ q∈L) →
    Tendsto (fun K : ℕ => ∏q∈(range (2^K)).filter (·∈L),((q:ℝ)+1)/q) atTop (𝓝 (2*(c:ℝ)/σ c)) →
    (∃(I D : Finset ℕ)(Q e : ℕ → ℕ → ℕ),2≤I.card ∧ L=(D:Set ℕ)∪{q | ∃i∈I,q∈Set.range (Q i)} ∧
      (∀i∈I,∀n,Q i n∉D) ∧ (∀i∈I,∀j∈I,i≠j → Disjoint (Set.range (Q i)) (Set.range (Q j))) ∧
      ∀i∈I,∀n,0<e i n ∧ Q i (n+1)+1=2^(e i n)*Q i n) →
    t∣x+1 → (t∈([3,5,7,13,17,31,41,61,89,97,113,127,151,157,193,223,229,233,241,257] : List ℕ) → t=x+1 ∧ t∈([3,5,17,257] : List ℕ)) → (∀n,t∣s n+1 ∧ ∀k : ℕ,(t^k∣Y n+1 ∧ t^k∣Z n+1) ↔ t^k∣x+1 ∧ t^k∣s n+1) →
    (∀E : Finset ℕ,(E:Set ℕ)⊆L → (σ c*(∏q∈E,(1+q))).factorization t+((x+1).factorization t+2)≤c.factorization t) →
    ¬Tendsto s atTop atTop

/-- An external prime supplies exactly one shift and lies outside the twenty excluded primes. -/
def H2 : Prop :=
  ∀ (c u t j : ℕ) (s Y Z : ℕ → ℕ) (S : ℕ → Finset ℕ) (L : Set ℕ),
    let x := 2^(2^u)
    let σ (v : ℕ) := ∏q∈v.primeFactors,(1+q^v.factorization q)
    Odd c → (∀q∈c.primeFactors,2≤c.factorization q) → t∈c.primeFactors → j.Coprime (t-1) →
    (∀n, let a:=2^u*s n*s n
         let v:=2^a*c
         (s n).Prime ∧ Odd (s n) ∧ max (x+1) t<s n ∧ s n%(t-1)=j ∧
         x^(s n)+1=(x+1)*Y n ∧ (x^(s n))^(s n)+1=(x^(s n)+1)*Z n ∧
         Y n∈S n ∧ Z n∈S n ∧ Y n≠Z n ∧ 4≤(S n).card ∧ S n⊆Icc 3 (σ v) ∧
         (∀q∈S n,q.Prime ∧ ¬q∣v) ∧ σ v*(∏q∈S n,(1+q))=2*v*(∏q∈S n,q)) →
    (∀q,∀ᶠ n in atTop,q∈S n ↔ q∈L) →
    Tendsto (fun K : ℕ => ∏q∈(range (2^K)).filter (·∈L),((q:ℝ)+1)/q) atTop (𝓝 (2*(c:ℝ)/σ c)) →
    (∃(I D : Finset ℕ)(Q e : ℕ → ℕ → ℕ),2≤I.card ∧ L=(D:Set ℕ)∪{q | ∃i∈I,q∈Set.range (Q i)} ∧
      (∀i∈I,∀n,Q i n∉D) ∧ (∀i∈I,∀j∈I,i≠j → Disjoint (Set.range (Q i)) (Set.range (Q j))) ∧
      ∀i∈I,∀n,0<e i n ∧ Q i (n+1)+1=2^(e i n)*Q i n) →
    ¬t∣x+1 → t∉([3,5,7,13,17,31,41,61,89,97,113,127,151,157,193,223,229,233,241,257] : List ℕ) →
    (∀n,(t∣Y n+1 ∧ ¬t∣Z n+1) ∨ (t∣Z n+1 ∧ ¬t∣Y n+1)) →
    (∀E : Finset ℕ,(E:Set ℕ)⊆L → (σ c*(∏q∈E,(1+q))).factorization t+1≤c.factorization t) →
    ¬Tendsto s atTop atTop

/-- An external prime supplies both shifts and the exponent acts as a nontrivial involution. -/
def H3 : Prop :=
  ∀ (c u t j : ℕ) (s Y Z : ℕ → ℕ) (S : ℕ → Finset ℕ) (L : Set ℕ),
    let x := 2^(2^u)
    let σ (v : ℕ) := ∏q∈v.primeFactors,(1+q^v.factorization q)
    Odd c → (∀q∈c.primeFactors,2≤c.factorization q) → t∈c.primeFactors → j.Coprime (t-1) →
    (∀n, let a:=2^u*s n*s n
         let v:=2^a*c
         (s n).Prime ∧ Odd (s n) ∧ max (x+1) t<s n ∧ s n%(t-1)=j ∧
         x^(s n)+1=(x+1)*Y n ∧ (x^(s n))^(s n)+1=(x^(s n)+1)*Z n ∧
         Y n∈S n ∧ Z n∈S n ∧ Y n≠Z n ∧ 4≤(S n).card ∧ S n⊆Icc 3 (σ v) ∧
         (∀q∈S n,q.Prime ∧ ¬q∣v) ∧ σ v*(∏q∈S n,(1+q))=2*v*(∏q∈S n,q)) →
    (∀q,∀ᶠ n in atTop,q∈S n ↔ q∈L) →
    Tendsto (fun K : ℕ => ∏q∈(range (2^K)).filter (·∈L),((q:ℝ)+1)/q) atTop (𝓝 (2*(c:ℝ)/σ c)) →
    (∃(I D : Finset ℕ)(Q e : ℕ → ℕ → ℕ),2≤I.card ∧ L=(D:Set ℕ)∪{q | ∃i∈I,q∈Set.range (Q i)} ∧
      (∀i∈I,∀n,Q i n∉D) ∧ (∀i∈I,∀j∈I,i≠j → Disjoint (Set.range (Q i)) (Set.range (Q j))) ∧
      ∀i∈I,∀n,0<e i n ∧ Q i (n+1)+1=2^(e i n)*Q i n) →
    ¬t∣x+1 → (t≤257 → (t=79 ∧ (x%79=4 ∨ x%79=73) ∧ j%39=25 ∧ u%6=1) ∨ (t=131 ∧ x%131=91 ∧ j%65=14 ∧ u%12=10)) →
    (∀n, let d:=orderOf (x:ZMod t);
         t∣Y n+1 ∧ t∣Z n+1 ∧ d∣s n*s n-1 ∧ ¬d∣s n-1 ∧ ¬d∣s n+1) →
    (∀E : Finset ℕ,(E:Set ℕ)⊆L → (σ c*(∏q∈E,(1+q))).factorization t+2≤c.factorization t) →
    ¬Tendsto s atTop atTop

section Proof
private theorem big_odd_quotient {x s : ℕ} (hx : 2 ≤ x) (hs : 3 ≤ s) (odd : Odd s) :
    ∃ A : ℕ, x^s+1=(x+1)*A ∧ x+1 ≤ A := by
  obtain ⟨A,hA⟩ := (show x+1 ∣ x^s+1 by simpa using odd.nat_add_dvd_pow_add_pow x 1)
  refine ⟨A,hA,?_⟩
  have mono := Nat.pow_le_pow_right (by omega : 0<x) hs
  have sq : (x+1)*(x+1) ≤ x^3+1 := by
    nlinarith [Nat.mul_le_mul_right (x*x) hx, Nat.mul_le_mul_right x hx]
  have h : (x+1)*(x+1) ≤ (x+1)*A := by omega
  exact Nat.le_of_mul_le_mul_left h (by omega)

private theorem quotient_sum {x s Q : ℕ} (odd : Odd s) (eq : x^s+1=(x+1)*Q) :
    (Q:ℤ) = ∑ i ∈ range s, (-(x:ℤ))^i := by
  have e : (x:ℤ)^s+1=((x:ℤ)+1)*(Q:ℤ) := by exact_mod_cast eq
  have g := geom_sum_mul_neg (-(x:ℤ)) s
  rw [odd.neg_pow] at g
  have ne : (x:ℤ)+1 ≠ 0 := by positivity
  apply mul_right_cancel₀ ne
  linear_combination -e - g

private theorem quotient_dvd_large {x s Q l : ℕ} (lp : l.Prime) (sp : s.Prime) (os : Odd s) (nd : ¬l ∣ x)
    (eq : x^s+1=(x+1)*Q) (hit : l ∣ Q) : s ≤ l := by
  by_contra! less
  letI : Fact l.Prime := ⟨lp⟩
  let z : ZMod l := -(x:ZMod l)
  have zero := (ZMod.natCast_eq_zero_iff Q l).mpr hit
  have h := congrArg (Int.cast : ℤ → ZMod l) (quotient_sum os eq)
  push_cast at h
  change (Q:ZMod l) = ∑ i ∈ range s,z^i at h
  have nz : z ≠ 0 := by simpa [z,ZMod.natCast_eq_zero_iff] using nd
  have total : ∑ i ∈ range s,z^i = 0 := h.symm.trans zero
  have sum := geom_sum_mul_neg z s
  rw [total,zero_mul] at sum
  have power : z^s=1 := (sub_eq_zero.mp sum.symm).symm
  have orderS := orderOf_dvd_of_pow_eq_one power
  rcases (Nat.dvd_prime sp).mp orderS with a|a
  · have one : z=1 := orderOf_eq_one_iff.mp a
    have sc : (s:ZMod l)=0 := by simpa [one] using total
    have d := (ZMod.natCast_eq_zero_iff s l).mp sc
    exact less.ne ((Nat.prime_dvd_prime_iff_eq lp sp).mp d)
  · have orderL := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
    rw [a] at orderL
    have sz := Nat.le_of_dvd (by have := lp.two_le; omega : 0 < l-1) orderL
    omega

private theorem lower_quot {A d s U Y : ℕ} (lo : 2≤A) (dl : 3≤d) (sl : 3≤ s)
    (one : A^s+1=(A+1)*U) (two : (A^d)^s+1=(A^d+1)*Y) : U<Y := by
  have up : 0<U := by
    by_contra! h
    have z : U=0 := by omega
    rw [z,mul_zero] at one
    omega
  have Ule : U≤A^s := by
    have lower := Nat.mul_le_mul_right U (show 2≤A+1 by omega)
    omega
  have ad : A^d+1≤A^(d+1) := by
    rw [pow_succ];have pos : 0<A^d := by positivity
    nlinarith only [pos,Nat.mul_le_mul_left (A^d) lo]
  have lt : d+1+s<d*s := by nlinarith only [dl,sl,Nat.zero_le ((d-3)*(s-3)),Nat.mul_le_mul (show 2≤d-1 by omega) (show 2≤ s-1 by omega),Nat.sub_add_cancel (show 1≤d by omega),Nat.sub_add_cancel (show 1≤ s by omega),congrArg (fun t : ℕ => (d-1)*t) (Nat.sub_add_cancel (show 1≤ s by omega)),congrArg (fun t : ℕ => t*s) (Nat.sub_add_cancel (show 1≤d by omega))]
  have cmp : (A^d+1)*U < (A^d)^s := calc
    _ ≤ A^(d+1)*A^s := Nat.mul_le_mul ad Ule
    _ = A^(d+1+s) := (pow_add ..).symm
    _ < A^(d*s) := Nat.pow_lt_pow_right (by omega) lt
    _ = _ := pow_mul ..
  by_contra! rev
  have := Nat.mul_le_mul_left (A^d+1) rev; omega

private theorem dyadic {b s Y : ℕ} (hb : 0<b) (large : 2^b+1<s) (sp : s.Prime) (os : Odd s)
    (yp : Y.Prime) (eq : (2^b)^s+1=(2^b+1)*Y) : ∃u : ℕ,b=2^u := by
  obtain ⟨u,d,od,hd⟩:=Nat.exists_eq_two_pow_mul_odd hb.ne'
  by_cases one : d=1
  · exact ⟨u,by simpa [one] using hd⟩
  let A:=2^(2^u)
  have al : 2≤A := by dsimp [A];exact Nat.le_pow (by positivity)
  have base : 2^b=A^d := by rw [hd,pow_mul]
  have sl : 3≤ s := by
    have basepos : 0<2^b := by positivity
    omega
  have dl : 3≤d := by obtain ⟨j,hj⟩:=od;omega
  obtain ⟨U,uq,big⟩:=big_odd_quotient al sl os
  rw [base] at eq large
  have co : U.Coprime (A^d+1) := by
    by_contra no
    obtain ⟨t,tp,tU,tm⟩:=Nat.Prime.not_coprime_iff_dvd.mp no
    have ta : ¬t∣A := by
      intro dv
      exact tp.not_dvd_one ((Nat.dvd_add_right (dv.trans (dvd_pow_self A (by omega : d≠0)))).mp tm)
    exact (large.trans_le (quotient_dvd_large tp sp os ta uq tU)).not_ge (Nat.le_of_dvd (Nat.succ_pos _) tm)
  have lift : A^s+1∣(A^s)^d+1 := by simpa only [one_pow] using od.nat_add_dvd_pow_add_pow (A^s) 1
  have ud := (show U∣A^s+1 by rw [uq];exact dvd_mul_left _ _).trans lift
  rw [←pow_mul,Nat.mul_comm s d,pow_mul,eq] at ud
  have divides:=co.dvd_of_dvd_mul_left ud
  have less:=lower_quot al dl sl uq eq
  rcases (Nat.dvd_prime yp).mp divides with h|h <;> omega

private theorem quotient_residue {x s Q d : ℕ} (odd : Odd s) (eq : x^s+1=(x+1)*Q) (div : d∣x+1) :
    Q ≡ s [MOD d] := by
  have hx := (ZMod.natCast_eq_zero_iff (x+1) d).mpr div
  push_cast at hx
  have neg : (x:ZMod d) = -1 := eq_neg_of_add_eq_zero_left hx
  have h := congrArg (Int.cast : ℤ → ZMod d) (quotient_sum odd eq)
  push_cast at h
  apply (ZMod.natCast_eq_natCast_iff Q s d).mp
  simpa [neg] using h

private theorem both_shifts {x s Y Z : ℕ} (odd : Odd s) (one : x^s+1=(x+1)*Y)
    (two : (x^s)^s+1=(x^s+1)*Z) :
    Y ≡ s [MOD x+1] ∧ Z ≡ s [MOD (x+1)*Y] ∧
    ∀ d : ℕ, d∣x+1 → (d∣Y+1 ↔ d∣s+1) ∧ (d∣Z+1 ↔ d∣s+1) := by
  have y:=quotient_residue odd one (dvd_refl (x+1))
  have z:=quotient_residue odd two (show (x+1)*Y∣x^s+1 by rw [one])
  refine ⟨y,z,?_⟩
  intro d dv
  have dy:= (y.add_right 1).dvd_iff dv
  have dz:= (z.add_right 1).dvd_iff (dv.trans (dvd_mul_right _ Y))
  exact ⟨dy,dz⟩

private theorem nilpow {R : Type*} [CommRing R] {h : R} (sq : h^2=0) (i : ℕ) :
    (1-h)^i=1-(i:R)*h := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ,ih,Nat.cast_succ];linear_combination (i:R)*sq

private theorem nilsum {R : Type*} [CommRing R] {h : R} (sq : h^2=0) (s : ℕ) :
    ∑i∈range s,(1-h)^i=(s:R)-(s.choose 2:R)*h := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_range_succ,ih,nilpow sq,Nat.choose_succ_succ',Nat.choose_one_right]
    push_cast;ring

private theorem linear_quotient {d x s Q : ℕ} (odd : Odd s) (eq : x^s+1=(x+1)*Q)
    (sq : d∣(x+1)^2) :
    (Q:ZMod d)=(s:ZMod d)-(s.choose 2:ZMod d)*((x:ZMod d)+1) := by
  have vanish:=(ZMod.natCast_eq_zero_iff _ d).mpr sq
  push_cast at vanish
  have sum:=congrArg (Int.cast : ℤ → ZMod d) (quotient_sum odd eq)
  push_cast at sum
  rw [sum,←nilsum vanish];congr 1;ext i;ring_nf

private theorem opposite {d x s Y Z : ℕ} (odd : Odd s) (one : x^s+1=(x+1)*Y)
    (two : (x^s)^s+1=(x^s+1)*Z) (sq : d∣(x+1)^2) (yhigh : d∣Y+1) (zhigh : d∣Z+1) :
    d ∣ (2*s.choose 2)*(x+1) := by
  have sq2 : d∣(x^s+1)^2 := by rw [one,mul_pow];exact sq.trans (dvd_mul_right _ _)
  have f:=linear_quotient odd one sq
  have g:=linear_quotient odd two sq2
  have cast := congrArg (Nat.cast : ℕ → ZMod d) one
  push_cast at cast
  push_cast at g
  rw [cast] at g
  have y:=(ZMod.natCast_eq_zero_iff _ d).mpr yhigh
  have z:=(ZMod.natCast_eq_zero_iff _ d).mpr zhigh
  push_cast at y z
  apply (ZMod.natCast_eq_zero_iff _ d).mp
  push_cast
  linear_combination f - g - y + z + (s.choose 2:ZMod d)*((x:ZMod d)+1)*y

private theorem twice_choose (s : ℕ) : 2*s.choose 2=s*(s-1) := by
  cases s with
  | zero => decide
  | succ s => simpa [Nat.choose_one_right,Nat.mul_comm] using (Nat.add_one_mul_choose_eq s 1).symm

private theorem no_double_lift {t k x s Y Z : ℕ} (tp : t.Prime) (t2 : t≠2) (tx : t∣x+1)
    (level : t^k∣x+1) (ceiling : ¬t^(k+1)∣x+1) (odd : Odd s)
    (one : x^s+1=(x+1)*Y) (two : (x^s)^s+1=(x^s+1)*Z) :
    ¬(t^(k+1)∣Y+1 ∧ t^(k+1)∣Z+1) := by
  rintro ⟨hy,hz⟩
  have sq : t^(k+1)∣(x+1)^2 := by rw [pow_succ,pow_two];exact Nat.mul_dvd_mul level tx
  have hit := opposite odd one two sq hy hz
  have ts := ((both_shifts odd one two).2.2 t tx).1.mp ((dvd_pow_self t (Nat.succ_ne_zero k)).trans hy)
  have nd : ¬t∣s := fun d => tp.not_dvd_one ((Nat.dvd_add_right d).mp ts)
  have nd' : ¬t∣s-1 := by
    intro d
    have pos := odd.pos
    have eq : s+1=(s-1)+2 := by omega
    rw [eq] at ts
    exact t2 ((Nat.prime_dvd_prime_iff_eq tp Nat.prime_two).mp ((Nat.dvd_add_right d).mp ts))
  rw [twice_choose] at hit
  have co:= (tp.coprime_iff_not_dvd.mpr nd).mul_right (tp.coprime_iff_not_dvd.mpr nd')
  exact ceiling ((co.pow_left (k+1)).dvd_of_dvd_mul_left hit)

private theorem simultaneous {t k x s Y Z : ℕ} (tp : t.Prime) (t2 : t≠2) (tx : t∣x+1) (odd : Odd s)
    (one : x^s+1=(x+1)*Y) (two : (x^s)^s+1=(x^s+1)*Z) :
    (t^k∣Y+1 ∧ t^k∣Z+1) ↔ t^k∣x+1 ∧ t^k∣s+1 := by
  let v:=(x+1).factorization t
  have criterion : ∀ j : ℕ, t^j∣x+1 ↔ j≤v := fun _ => tp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero x)
  constructor
  · rintro ⟨hy,hz⟩
    have bound : t^k∣x+1 := by
      by_contra bad
      have hlt : v<k := lt_of_not_ge (bad ∘ (criterion k).mpr)
      have step : t^(v+1)∣t^k := pow_dvd_pow t hlt
      have stop : ¬t^(v+1)∣x+1 := fun d => (Nat.not_succ_le_self v) ((criterion _).mp d)
      exact no_double_lift tp t2 tx ((criterion v).mpr le_rfl) stop odd one two ⟨step.trans hy,step.trans hz⟩
    exact ⟨bound,((both_shifts odd one two).2.2 _ bound).1.mp hy⟩
  · rintro ⟨bound,ss⟩
    have tests := (both_shifts odd one two).2.2 _ bound
    exact ⟨tests.1.mpr ss,tests.2.mpr ss⟩

private theorem external_involution {t x s Y Z : ℕ} (tp : t.Prime) (odd : t≠2) (xt : ¬t∣x)
    (external : ¬t∣x+1) (sp : 0<s) (one : x^s+1=(x+1)*Y)
    (two : (x^s)^s+1=(x^s+1)*Z) (first : t∣Y+1) :
    let d:=orderOf (x:ZMod t)
    (t∣Z+1 ↔ d∣s*s-1) ∧ ¬d∣s-1 ∧ ¬d∣s+1 := by
  let : Fact t.Prime := ⟨tp⟩
  intro d
  let X:ZMod t:=x
  have nz : X≠0 := fun h => xt ((ZMod.natCast_eq_zero_iff x t).mp h)
  have away : X+1≠0 := by simpa [X,ZMod.natCast_eq_zero_iff] using (show ((x+1:ℕ):ZMod t)≠0 from fun h => external ((ZMod.natCast_eq_zero_iff ..).mp h))
  have YY:=congrArg (Nat.cast : ℕ → ZMod t) one
  have ZZ:=congrArg (Nat.cast : ℕ → ZMod t) two
  have f:=(ZMod.natCast_eq_zero_iff _ t).mpr first
  push_cast at YY ZZ f
  change X^s+1=(X+1)*(Y:ZMod t) at YY
  change (X^s)^s+1=(X^s+1)*(Z:ZMod t) at ZZ
  rw [eq_neg_of_add_eq_zero_left f] at YY
  have pair : X^s+X+2=0 := by linear_combination YY
  have yp : X^s+1≠0 := by rw [YY];exact mul_ne_zero away (neg_ne_zero.mpr one_ne_zero)
  have iff_pow : (d∣s*s-1) ↔ (X^s)^s=X := by
    have re : (X^s)^s=X^(s*s-1)*X := by
      rw [←pow_mul,←pow_succ,Nat.sub_add_cancel (Nat.mul_pos sp sp)]
    rw [re]
    change orderOf X∣s*s-1 ↔ X^(s*s-1)*X=X
    rw [orderOf_dvd_iff_pow_eq_one]
    exact ⟨fun h => by rw [h,one_mul], fun h => mul_right_cancel₀ nz (h.trans (one_mul X).symm)⟩
  have val : t∣Z+1 ↔ (X^s)^s=X := by
    constructor
    · intro div
      have h:=(ZMod.natCast_eq_zero_iff _ t).mpr div
      push_cast at h; rw [eq_neg_of_add_eq_zero_left h] at ZZ
      linear_combination ZZ-pair
    · intro eq
      apply (ZMod.natCast_eq_zero_iff _ t).mp
      push_cast
      apply (mul_eq_zero.mp (show (X^s+1)*((Z:ZMod t)+1)=0 by rw [mul_add,←ZZ,eq];linear_combination pair)).resolve_left yp
  refine ⟨val.trans iff_pow.symm,?_,?_⟩
  · intro h
    have pow : X^(s-1)=1 := (orderOf_dvd_iff_pow_eq_one).mp h
    have xs : X^s=X := calc
      _ = X^((s-1)+1) := by rw [Nat.sub_add_cancel sp]
      _ = _ := by rw [pow_succ,pow,one_mul]
    rw [xs] at pair
    have nn : (2:ZMod t)≠0 := by
      intro z; exact odd ((Nat.prime_dvd_prime_iff_eq tp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 t).mp z))
    exact away ((mul_eq_zero.mp (show (2:ZMod t)*(X+1)=0 by linear_combination pair)).resolve_left nn)
  · intro h
    have pow : X^(s+1)=1 := (orderOf_dvd_iff_pow_eq_one).mp h
    rw [pow_succ] at pow
    exact away (sq_eq_zero_iff.mp (show (X+1)^2=0 by linear_combination X*pair-pow))

private theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
      (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) := by
  have hb : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hc0 : c ≠ 0 := hc.pos.ne'
  have h2c : ¬ 2 ∣ c := by obtain ⟨i, hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2 ^ a * c).factorization p =
      (if 2 = p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0, Nat.prime_two.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2, hfac]
  simp only [if_true, h2val, add_zero, Nat.add_comm 1 (2 ^ a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]


private theorem cost_at_prime {a c K B p r k t : ℕ} (tp : t.Prime) (nt : t≠2) {S E : Finset ℕ}
    (positive : 0 < c) (Kpos : 0 < K) (tc : t ∣ c)
    (simple : ∀ q ∈ S, q.Prime ∧ ¬q ∣ c)
    (pm : p ∈ S) (rmem : r ∈ S) (ne : p ≠ r) (es : E ⊆ S) (pe : p ∉ E) (re : r ∉ E)
    (balance : (B*K)*(fun T : Finset ℕ => T.prod (fun q => 1+q)) S = 2^a*c*(fun T : Finset ℕ => T.prod id) S)
    (cost : (t^k) ∣ B*(1+p)*(1+r)) : (K*(fun T : Finset ℕ => T.prod (fun q => 1+q)) E).factorization t + k ≤ c.factorization t := by
  have es' : insert p (insert r E) ⊆ S := insert_subset pm (insert_subset rmem es)
  have sub := prod_dvd_prod_of_subset _ _ (fun q : ℕ => 1+q) es'
  have pne : p ∉ insert r E := by simp [ne,pe]
  rw [prod_insert pne,prod_insert re] at sub
  obtain ⟨h,hh⟩ := sub
  change (fun T : Finset ℕ => T.prod (fun q => 1+q)) S = _ at hh
  have dv : (K*(fun T : Finset ℕ => T.prod (fun q => 1+q)) E)*(t^k) ∣ 2^a*c*(fun T : Finset ℕ => T.prod id) S := by
    rw [←balance,hh]
    obtain ⟨j,hj⟩ := cost
    refine ⟨j*h,?_⟩
    change B*K*((1+p)*((1+r)*(fun T : Finset ℕ => T.prod (fun q => 1+q)) E)*h)=K*(fun T : Finset ℕ => T.prod (fun q => 1+q)) E*(t^k)*(j*h)
    calc
      _ = (K*(fun T : Finset ℕ => T.prod (fun q => 1+q)) E)*(B*(1+p)*(1+r))*h := by ring
      _ = _ := by rw [hj]; ring
  have mpos : 0 < (fun T : Finset ℕ => T.prod id) S := prod_pos (fun q m => (simple q m).1.pos)
  have spos : 0 < (fun T : Finset ℕ => T.prod (fun q => 1+q)) E := prod_pos (fun q (_ : q ∈ E) => by omega)
  have rhs : 2^a*c*(fun T : Finset ℕ => T.prod id) S ≠ 0 := (Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) positive) mpos).ne'
  have lhs : K*(fun T : Finset ℕ => T.prod (fun q => 1+q)) E*(t^k) ≠ 0 := (Nat.mul_pos (Nat.mul_pos Kpos spos) (pow_pos tp.pos k)).ne'
  have v := (Nat.factorization_le_iff_dvd lhs rhs).mpr dv t
  have val : ((fun T : Finset ℕ => T.prod id) S).factorization t=0 := by
    change (∏ q ∈ S,q).factorization t=0
    rw [Nat.factorization_prod_apply (fun q m => (simple q m).1.ne_zero)]
    apply sum_eq_zero
    intro q m
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    exact (simple q m).2 ((Nat.prime_dvd_prime_iff_eq tp (simple q m).1).mp h ▸ tc)
  have two : ((2:ℕ)^a).factorization t=0 := Nat.factorization_eq_zero_of_not_dvd (fun h => by
    exact nt ((Nat.prime_dvd_prime_iff_eq tp Nat.prime_two).mp (tp.dvd_of_dvd_pow h)))
  have vk : ((t^k):ℕ).factorization t=k := by
    change (t^k).factorization t=k
    rw [tp.factorization_pow, Finsupp.single_eq_same]
  rw [Nat.factorization_mul (Nat.mul_pos Kpos spos).ne' (pow_ne_zero _ tp.ne_zero),Finsupp.add_apply,vk,
    Nat.factorization_mul (Nat.mul_pos (Nat.two_pow_pos _) positive).ne' mpos.ne',Finsupp.add_apply,val,
    Nat.factorization_mul (Nat.two_pow_pos _).ne' positive.ne',Finsupp.add_apply,two] at v
  simpa using v

private theorem exp_res {t y s : ℕ} (tp : t.Prime) (non : ¬t∣y) : y^s%t=(y%t)^(s%(t-1))%t := by
  let : Fact t.Prime := ⟨tp⟩
  have nz : (y:ZMod t)≠0 := fun h => non ((ZMod.natCast_eq_zero_iff ..).mp h)
  have fer:=ZMod.pow_card_sub_one_eq_one nz
  have e : (y:ZMod t)^s=(y:ZMod t)^(s%(t-1)) := calc
    _ = (y:ZMod t)^(s%(t-1)+(t-1)*(s/(t-1))) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add,pow_mul,fer,one_pow,mul_one]
  have nat : y^s ≡ y^(s%(t-1)) [MOD t] := (ZMod.natCast_eq_natCast_iff ..).mp (by push_cast;exact e)
  calc y^s%t = y^(s%(t-1))%t := nat
       _ = _ := Nat.pow_mod ..

private theorem marks {t x s Y Z : ℕ} (tp : t.Prime) (tx : ¬t∣x)
    (one : x^s+1=(x+1)*Y) (two : (x^s)^s+1=(x^s+1)*Z) :
    (t∣Y+1 → (fun (t X j : ℕ) => (X+(X^j%t)+2)%t) t (x%t) (s%(t-1))=0) ∧ (t∣Z+1 → (fun (t X j : ℕ) => let V:=X^j%t; (V+(V^j%t)+2)%t) t (x%t) (s%(t-1))=0) := by
  have h:=exp_res (s:=s) tp tx
  have h' := exp_res (s:=s) (y:=x^s) tp (fun bad => tx (tp.dvd_of_dvd_pow bad))
  have base (a b c : ℕ) (eq : a+b+2=(a+1)*(c+1)) (div : t∣c+1) : (a%t+b%t+2)%t=0 := by
    have zero := Nat.mod_eq_zero_of_dvd (eq ▸ dvd_mul_of_dvd_right div (a+1) : t∣a+b+2)
    have cong:=((Nat.mod_modEq a t).add (Nat.mod_modEq b t)).add_right 2
    exact Eq.trans (show (a%t+b%t+2)%t=(a+b+2)%t from cong) zero
  constructor
  · intro div
    have eq : x+x^s+2=(x+1)*(Y+1) := by nlinarith only [one]
    dsimp only
    rw [←h]
    exact base _ _ _ eq div
  · intro div
    have eq : x^s+(x^s)^s+2=(x^s+1)*(Z+1) := by nlinarith only [two]
    have out:=base _ _ _ eq div
    rw [h',h] at out
    exact out

private theorem in_orbit {t : ℕ} (L : List ℕ) (h : 2%t∈L) (step : ∀r∈L,(r*r)%t∈L) (u : ℕ) : 2^(2^u)%t∈L := by
  induction u with
  | zero => simpa using h
  | succ u ih =>
    rw [pow_succ,pow_mul,pow_two,Nat.mul_mod]
    exact step _ ih

set_option maxRecDepth 8192 in
set_option maxHeartbeats 120000000 in
private theorem classify {t s : ℕ} (u : ℕ) (tp : t.Prime) (odd : t≠2) (small : t≤257) (sp : s.Prime) (high : t<s) :
    (fun (t X j : ℕ) => X+1≠t →
      (t∈([3,5,7,13,17,31,41,61,89,97,113,127,151,157,193,223,229,233,241,257] : List ℕ) → (fun (t X j : ℕ) => (X+(X^j%t)+2)%t) t X j≠0 ∧ (fun (t X j : ℕ) => let V:=X^j%t; (V+(V^j%t)+2)%t) t X j≠0) ∧
      ((fun (t X j : ℕ) => (X+(X^j%t)+2)%t) t X j=0 → (fun (t X j : ℕ) => let V:=X^j%t; (V+(V^j%t)+2)%t) t X j=0 → (t=79 ∧ (X=4 ∨ X=73) ∧ j%39=25) ∨ (t=131 ∧ X=91 ∧ j%65=14))) t (2^(2^u)%t) (s%(t-1)) := by
  let A := (fun (t X j : ℕ) => (X+(X^j%t)+2)%t)
  let B := (fun (t X j : ℕ) => let V:=X^j%t; (V+(V^j%t)+2)%t)
  let P (t X j : ℕ) : Prop := X+1≠t →
      (t∈([3,5,7,13,17,31,41,61,89,97,113,127,151,157,193,223,229,233,241,257] : List ℕ) → A t X j≠0 ∧ B t X j≠0) ∧
      (A t X j=0 → B t X j=0 → (t=79 ∧ (X=4 ∨ X=73) ∧ j%39=25) ∨ (t=131 ∧ X=91 ∧ j%65=14))
  change P t (2^(2^u)%t) (s%(t-1))
  have verify (q : ℕ) (states : List ℕ) (start : 2%q∈states) (step : ∀X∈states,X*X%q∈states)
      (ok : ∀X∈states,∀j : Fin (q-1), j.val.Coprime (q-1) → P q X j.val)
      (j : ℕ) (lt : j<q-1) (cop : j.Coprime (q-1)) : P q (2^(2^u)%q) j :=
    ok _ (in_orbit states start step u) ⟨j,lt⟩ cop
  have positive : 0<t-1 := by have := tp.two_le;omega
  have cop : (s%(t-1)).Coprime (t-1) := by
    change (s%(t-1)).gcd (t-1)=1
    rw [←Nat.gcd_rec (t-1) s,Nat.gcd_comm]
    exact sp.coprime_iff_not_dvd.mpr (fun hit => (Nat.le_of_dvd positive hit).not_gt (by omega))
  have lt:=Nat.mod_lt s positive
  have allprime : ∀q : Fin 258,q.val.Prime → q.val≠2 → q.val∈([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257] : List ℕ) := by decide +kernel
  have h:=allprime ⟨t,by omega⟩ tp odd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · change t=3 at h; subst t
    exact verify 3 [2,1] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=5 at h; subst t
    exact verify 5 [2,4,1] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=7 at h; subst t
    exact verify 7 [2,4] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=11 at h; subst t
    exact verify 11 [2,4,5,3,9] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=13 at h; subst t
    exact verify 13 [2,4,3,9] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=17 at h; subst t
    exact verify 17 [2,4,16,1] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=19 at h; subst t
    exact verify 19 [2,4,16,9,5,6,17] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=23 at h; subst t
    exact verify 23 [2,4,16,3,9,12,6,13,8,18] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=29 at h; subst t
    exact verify 29 [2,4,16,24,25] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=31 at h; subst t
    exact verify 31 [2,4,16,8] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=37 at h; subst t
    exact verify 37 [2,4,16,34,9,7,12,33] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=41 at h; subst t
    exact verify 41 [2,4,16,10,18,37] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=43 at h; subst t
    exact verify 43 [2,4,16,41] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=47 at h; subst t
    exact verify 47 [2,4,16,21,18,42,25,14,8,17,7] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=53 at h; subst t
    exact verify 53 [2,4,16,44,28,42,15,13,10,47,36,24,46,49] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=59 at h; subst t
    exact verify 59 [2,4,16,20,46,51,5,25,35,45,19,7,49,41,29,15,48,3,9,22,12,26,27,21,28,17,53,36,57] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=61 at h; subst t
    exact verify 61 [2,4,16,12,22,57] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=67 at h; subst t
    exact verify 67 [2,4,16,55,10,33,17,21,39,47,65] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=71 at h; subst t
    exact verify 71 [2,4,16,43,3,9,10,29,60,50,15,12] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=73 at h; subst t
    exact verify 73 [2,4,16,37,55,32] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=79 at h; subst t
    exact verify 79 [2,4,16,19,45,50,51,73,36,32,76,9] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=83 at h; subst t
    exact verify 83 [2,4,16,7,49,77,36,51,28,37,41,21,26,12,61,69,30,70,3,9,81] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=89 at h; subst t
    exact verify 89 [2,4,16,78,32,45,67,39,8,64] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=97 at h; subst t
    exact verify 97 [2,4,16,62,61,35] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=101 at h; subst t
    exact verify 101 [2,4,16,54,88,68,79,80,37,56,5,25,19,58,31,52,78,24,71,92,81,97] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=103 at h; subst t
    exact verify 103 [2,4,16,50,28,63,55,38] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=107 at h; subst t
    exact verify 107 [2,4,16,42,52,29,92,11,14,89,3,9,81,34,86,13,62,99,64,30,44,10,100,49,47,69,53,27,87,79,35,48,57,39,23,101,36,12,37,85,56,33,19,40,102,25,90,75,61,83,41,76,105] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=109 at h; subst t
    exact verify 109 [2,4,16,38,27,75,66,105] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=113 at h; subst t
    exact verify 113 [2,4,16,30,109] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=127 at h; subst t
    exact verify 127 [2,4,16] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=131 at h; subst t
    exact verify 131 [2,4,16,125,36,117,65,33,41,109,91,28,129] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=137 at h; subst t
    exact verify 137 [2,4,16,119,50,34,60,38,74,133] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=139 at h; subst t
    exact verify 139 [2,4,16,117,67,41,13,30,66,47,124,86,29,7,49,38,54,136,9,81,28,89,137] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=149 at h; subst t
    exact verify 149 [2,4,16,107,125,129,102,123,80,142,49,17,140,81,5,25,29,96,127,37,28,39,31,67,19,63,95,85,73,114,33,46,30,6,36,104,88,145] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=151 at h; subst t
    exact verify 151 [2,4,16,105] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=157 at h; subst t
    exact verify 157 [2,4,16,99,67,93,14,39,108,46,75,130,101,153] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=163 at h; subst t
    exact verify 163 [2,4,16,93,10,100,57,152,121,134,26,24,87,71,151,144,35,84,47,90,113,55,91,131,46,160,9,81,41,51,156,49,119,143,74,97,118,69,34,15,62,95,60,14,33,111,96,88,83,43,56,39,54,145,161] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=167 at h; subst t
    exact verify 167 [2,4,16,89,72,7,49,63,128,18,157,100,147,66,14,29,6,36,127,97,57,76,98,85,44,99,115,32,22,150,122,21,107,93,132,56,130,33,87,54,77,84,42,94,152,58,24,75,114,137,65,50,162,25,124,12,144,28,116,96,31,126,11,121,112,19,27,61,47,38,108,141,8,64,88,62,3,9,81,48,133,154] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=173 at h; subst t
    exact verify 173 [2,4,16,83,142,96,47,133,43,119,148,106,164,81,160,169] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=179 at h; subst t
    exact verify 179 [2,4,16,77,22,126,124,161,145,82,101,177] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=181 at h; subst t
    exact verify 181 [2,4,16,75,14,15,44,126,129,170,121,161,38,177] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=191 at h; subst t
    exact verify 191 [2,4,16,65,23,147,26,103,104,120,75,86,138,135,80,97,50,17,98,54,51,118,172,170,59,43,130,92,60,162,77,8,64,85,158,134] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=193 at h; subst t
    exact verify 193 [2,4,16,63,109,108,84] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=197 at h; subst t
    exact verify 197 [2,4,16,59,132,88,61,175,90,23,135,101,154,76,63,29,53,51,40,24,182,28,193] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=199 at h; subst t
    exact verify 199 [2,4,16,57,65,46,126,155,145,130,184,26,79,72,10,100,50,112,7,49,13,169,104,70,124,53,23,131,47,20] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=211 at h; subst t
    exact verify 211 [2,4,16,45,126,51,69,119,24,154,84,93,209] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=223 at h; subst t
    exact verify 223 [2,4,16,33,197,7,49,171,28,115,68,164,136,210,169,17,66,119,112,56,14,196,60,32,132,30,8,64,82,34,41,120,128,105,98,15] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=227 at h; subst t
    exact verify 227 [2,4,16,29,160,176,104,147,44,120,99,40,11,121,113,57,71,47,166,89,203,122,129,70,133,210,62,212,225] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=229 at h; subst t
    exact verify 229 [2,4,16,27,42,161,44,104,53,61,57,43,17,60,165,203,218,121,214,225] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=233 at h; subst t
    exact verify 233 [2,4,16,23,63,8,64,135,51,38,46,19,128,74,117,175,102,152,37,204,142,126,32,92,76,184,71,148] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=239 at h; subst t
    exact verify 239 [2,4,16,17,50,110,150,34,200,87,160,27,12,144,182,142,88,96,134,31,5,25,147,99] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=241 at h; subst t
    exact verify 241 [2,4,16,15,225] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=251 at h; subst t
    exact verify 251 [2,4,16,5,25,123,69,243,64,80,125,63,204,201,241,100,211,94,51,91,249] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop
  · change t=257 at h; subst t
    exact verify 257 [2,4,16,256,1] (by decide +kernel) (by decide +kernel) (by decide +kernel) _ lt cop

private theorem cycle79 (n : ℕ) :
    let table (j : ℕ) := [2, 4, 16, 19, 45, 50, 51, 73, 36, 32, 76, 9][j%12]?.getD 0
    2^(2^(n+0))%79 = table n := by
  intro table
  have step : ∀j : Fin 12,table (j.val+1)=table j.val*table j.val%79 := by decide +kernel
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have next := step ⟨n%12,Nat.mod_lt _ (by decide)⟩
    have periodic : table (n%12+1)=table (n+1) := by
      dsimp [table];rw [Nat.mod_add_mod]
    have red : table (n%12)=table n := by simp [table]
    rw [periodic,red] at next
    change 2^(2^n)%79=table n at ih
    rw [show n+1+0=(n+0)+1 by omega,pow_succ,pow_mul,pow_two,Nat.mul_mod,ih,←next]
private theorem cycle131 (n : ℕ) :
    let table (j : ℕ) := [4, 16, 125, 36, 117, 65, 33, 41, 109, 91, 28, 129][j%12]?.getD 0
    2^(2^(n+1))%131 = table n := by
  intro table
  have step : ∀j : Fin 12,table (j.val+1)=table j.val*table j.val%131 := by decide +kernel
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have next := step ⟨n%12,Nat.mod_lt _ (by decide)⟩
    have periodic : table (n%12+1)=table (n+1) := by
      dsimp [table];rw [Nat.mod_add_mod]
    have red : table (n%12)=table n := by simp [table]
    rw [periodic,red] at next
    rw [show n+1+1=(n+1)+1 by omega,pow_succ,pow_mul,pow_two,Nat.mul_mod,ih,←next]
private theorem base79 {u : ℕ} (h : 2^(2^u)%79=4 ∨ 2^(2^u)%79=73) : u%6=1 := by
  have eq:=cycle79 u
  dsimp only [Nat.add_zero] at eq
  rw [eq] at h
  have cut := Nat.mod_lt u (by decide : 0<12)
  have relation : u%6=(u%12)%6 := (Nat.mod_mod_of_dvd u (by decide : 6∣12)).symm
  rw [relation]
  generalize hq : u%12=k at *
  interval_cases k <;> first | decide | norm_num at h
private theorem base131 {u : ℕ} (h : 2^(2^u)%131=91) : u%12=10 := by
  cases u with
  | zero => norm_num at h
  | succ n =>
    rw [cycle131 n] at h
    dsimp only at h
    have cut := Nat.mod_lt n (by decide : 0<12)
    change (n+1)%12=10
    rw [←Nat.mod_add_mod n 12 1]
    generalize hq : n%12=k at *
    interval_cases k <;> first | decide | norm_num at h

set_option maxRecDepth 8192 in
private theorem fermat_of_internal {t u : ℕ} (mem : t∈([3,5,7,13,17,31,41,61,89,97,113,127,151,157,193,223,229,233,241,257] : List ℕ)) (tp : t.Prime) (div : t∣2^(2^u)+1) :
    t=2^(2^u)+1 ∧ t∈([3,5,17,257] : List ℕ) := by
  -- The residue of 2^(2^u) after u=4 runs in a finite forward-invariant set excluding -1.
  let states : ℕ → List ℕ
    | 3 => [1]
    | 5 => [1]
    | 7 => [2, 4]
    | 13 => [3, 9]
    | 17 => [1]
    | 31 => [2, 4, 16, 8]
    | 41 => [18, 37, 16, 10]
    | 61 => [22, 57, 16, 12]
    | 89 => [32, 45, 67, 39, 8, 64, 2, 4, 16, 78]
    | 97 => [61, 35]
    | 113 => [109, 16, 30]
    | 127 => [4, 16, 2]
    | 151 => [2, 4, 16, 105]
    | 157 => [67, 93, 14, 39, 108, 46, 75, 130, 101, 153, 16, 99]
    | 193 => [109, 108, 84]
    | 223 => [197, 7, 49, 171, 28, 115, 68, 164, 136, 210, 169, 17, 66, 119, 112, 56, 14, 196, 60, 32, 132, 30, 8, 64, 82, 34, 41, 120, 128, 105, 98, 15, 2, 4, 16, 33]
    | 229 => [42, 161, 44, 104, 53, 61, 57, 43, 17, 60, 165, 203, 218, 121, 214, 225, 16, 27]
    | 233 => [63, 8, 64, 135, 51, 38, 46, 19, 128, 74, 117, 175, 102, 152, 37, 204, 142, 126, 32, 92, 76, 184, 71, 148, 2, 4, 16, 23]
    | 241 => [225, 15]
    | 257 => [1]
    | _ => []
  have cert : ∀q∈([3,5,7,13,17,31,41,61,89,97,113,127,151,157,193,223,229,233,241,257] : List ℕ),65536%q∈states q ∧ (∀a∈states q,a*a%q∈states q) ∧ ∀a∈states q, a+1≠q := by decide +kernel
  have qpos:=tp.pos
  have remain : (2^(2^u))%t+1=t := by
    have dv:=(((Nat.mod_modEq (2^(2^u)) t).add_right 1).dvd_iff (dvd_refl t)).mpr div
    have lb:=Nat.le_of_dvd (Nat.succ_pos _) dv
    have ub:=Nat.mod_lt (2^(2^u)) qpos
    omega
  have low : u<4 := by
    by_contra! h
    obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le h
    have ind : ∀j : ℕ,2^(2^(4+j))%t ∈ states t := by
      intro j;induction j with
      | zero => exact (cert t mem).1
      | succ j ih =>
        rw [show 4+(j+1)=(4+j)+1 by omega,pow_succ,pow_mul,pow_two,Nat.mul_mod]
        exact (cert t mem).2.1 _ ih
    exact (cert t mem).2.2 _ (by simpa only [hk] using ind k) remain
  have cases : ∀i : Fin 4,(2^(2^i.val)+1).Prime ∧ 2^(2^i.val)+1∈([3,5,17,257] : List ℕ) := by decide +kernel
  have p := (cases ⟨u,low⟩).1
  have eq:=(Nat.prime_dvd_prime_iff_eq tp p).mp div
  refine ⟨eq,?_⟩
  rw [eq];exact (cases ⟨u,low⟩).2

private theorem index_growth {x : ℕ} {s Y : ℕ → ℕ}
    (one : ∀n,x^(s n)+1=(x+1)*Y n) (grow : Tendsto Y atTop atTop) :
    Tendsto s atTop atTop := by
  apply tendsto_atTop.mpr
  intro K
  filter_upwards [grow.eventually_ge_atTop ((max x 1)^K+2)] with n high
  by_contra! low
  have small := (Nat.pow_le_pow_left (le_max_left x 1) (s n)).trans
    (Nat.pow_le_pow_right (show 0 < max x 1 by omega) low.le)
  have upper : Y n≤x^(s n)+1 := by rw [one];exact Nat.le_mul_of_pos_left _ (Nat.succ_pos x)
  omega

private theorem limit_charge {c t k : ℕ} {a Y Z : ℕ → ℕ} {S : ℕ → Finset ℕ} {L : Set ℕ}
    (co : Odd c) (tp : t.Prime) (tc : t∣c) (nt : t≠2)
    (sample : ∀n,0<a n ∧ (∀q∈S n,q.Prime ∧ ¬q∣2^(a n)*c) ∧ Y n∈S n ∧ Z n∈S n ∧
      Y n≠Z n ∧ (fun v : ℕ => ∏q∈v.primeFactors,(1+q^v.factorization q)) (2^(a n)*c)*(fun T : Finset ℕ => T.prod (fun q => 1+q)) (S n)=2*(2^(a n)*c)*(fun T : Finset ℕ => T.prod id) (S n))
    (stable : ∀q,∀ᶠ n in atTop,q∈S n ↔ q∈L)
    (growY : Tendsto Y atTop atTop) (growZ : Tendsto Z atTop atTop)
    (freq : ∃ᶠ n in atTop,t^k∣(2^(a n)+1)*(1+Y n)*(1+Z n)) :
    ∀E : Finset ℕ,(E:Set ℕ)⊆L → ((fun v : ℕ => ∏q∈v.primeFactors,(1+q^v.factorization q)) c*(fun T : Finset ℕ => T.prod (fun q => 1+q)) E).factorization t+k≤c.factorization t := by
  intro E lim
  have es := (eventually_all_finset E).mpr (fun q hq => (stable q).mono (fun _ h => h.mpr (lim hq)))
  obtain ⟨n,hit,sub,hy,hz⟩ := (freq.and_eventually (es.and ((growY.eventually_ge_atTop (E.sup id+1)).and (growZ.eventually_ge_atTop (E.sup id+1))))).exists
  obtain ⟨apos,simple,ym,zm,ne,bal⟩ := sample n
  have bal' : ((2^(a n)+1)*(fun v : ℕ => ∏q∈v.primeFactors,(1+q^v.factorization q)) c)*(fun T : Finset ℕ => T.prod (fun q => 1+q)) (S n)=2^(a n+1)*c*(fun T : Finset ℕ => T.prod id) (S n) := by
    change (∏q∈(2^(a n)*c).primeFactors,(1+q^(2^(a n)*c).factorization q))*(fun T : Finset ℕ => T.prod (fun q => 1+q)) (S n)=_ at bal
    rw [sigma_power_two_times apos co] at bal
    rw [pow_succ];convert bal using 1; ring
  have pos : 0<(fun v : ℕ => ∏q∈v.primeFactors,(1+q^v.factorization q)) c := Finset.prod_pos (fun q (_ : q∈c.primeFactors) => by positivity)
  exact cost_at_prime tp nt co.pos pos tc
    (fun q hq => ⟨(simple q hq).1,fun div => (simple q hq).2 (div.trans (dvd_mul_left _ _))⟩) ym zm ne sub
    (fun h => (Nat.not_succ_le_self _) (hy.trans (Finset.le_sup (f:=id) h))) (fun h => (Nat.not_succ_le_self _) (hz.trans (Finset.le_sup (f:=id) h))) bal' hit

set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1.H4 := by
  intro inside single double c a S p r L co kernel sample stable gain _ rays square escape
  classical
  obtain ⟨m,b,record⟩:=square
  choose seed s sp os ms bp mb eq quot _ using record
  choose Y Z one two which using quot
  have pair (n : ℕ) : Y n∈S n ∧ Z n∈S n ∧ Y n≠Z n := by
    have z:=sample n
    rcases which n with ⟨h,k⟩|⟨h,k⟩ <;> rw [h,k]
    · exact ⟨z.2.2.2.2.2.1,z.2.2.2.2.2.2.1,z.2.2.2.2.2.2.2.1⟩
    · exact ⟨z.2.2.2.2.2.2.1,z.2.2.2.2.2.1,z.2.2.2.2.2.2.2.1.symm⟩
  have escape' : Tendsto (fun n => min (Y n) (Z n)) atTop atTop := by
    convert escape using 1
    funext n
    rcases which n with ⟨h,k⟩|⟨h,k⟩ <;> simp [h,k,min_comm]
  have gy : Tendsto Y atTop atTop := tendsto_atTop_mono (fun n => min_le_left _ _) escape'
  have gz : Tendsto Z atTop atTop := tendsto_atTop_mono (fun n => min_le_right _ _) escape'
  have gs := index_growth one gy
  have smallrow (n : ℕ) : 0<a n ∧ (∀q∈S n,q.Prime ∧ ¬q∣2^(a n)*c) ∧ Y n∈S n ∧ Z n∈S n ∧
      Y n≠Z n ∧ (fun v : ℕ => ∏q∈v.primeFactors,(1+q^v.factorization q)) (2^(a n)*c)*(fun T : Finset ℕ => T.prod (fun q => 1+q)) (S n)=2*(2^(a n)*c)*(fun T : Finset ℕ => T.prod id) (S n) := by
    have z:=sample n
    exact ⟨by have:=z.1;omega,z.2.2.2.1,(pair n).1,(pair n).2.1,(pair n).2.2,z.2.2.2.2.1⟩
  have coreHit (n : ℕ) : ∃t∈c.primeFactors,t∣Y n+1 ∨ t∣Z n+1 := by
    have hit := (sample n).2.2.2.2.2.2.2.2.2.2.2.2.2
    have hit' : ¬(1+Y n).Coprime c ∨ ¬(1+Z n).Coprime c := by
      rcases which n with ⟨h,k⟩|⟨h,k⟩ <;> rw [h,k]
      · exact hit
      · exact hit.symm
    rcases hit' with h|h
    · obtain ⟨t,tp,dv,tc⟩:=Nat.Prime.not_coprime_iff_dvd.mp h
      exact ⟨t,tp.mem_primeFactors tc co.pos.ne',Or.inl (add_comm 1 _ ▸ dv)⟩
    · obtain ⟨t,tp,dv,tc⟩:=Nat.Prime.not_coprime_iff_dvd.mp h
      exact ⟨t,tp.mem_primeFactors tc co.pos.ne',Or.inr (add_comm 1 _ ▸ dv)⟩
  obtain ⟨t,mem,freq⟩:=(frequently_exists_finset (l := (atTop : Filter ℕ)) c.primeFactors).mp (Eventually.of_forall coreHit).frequently
  have tp := Nat.prime_of_mem_primeFactors mem
  have tc := Nat.dvd_of_mem_primeFactors mem
  have nt : t≠2 := fun e => Nat.not_even_iff_odd.mpr co (even_iff_two_dvd.mpr (e ▸ tc))
  have pos : 0<t-1 := by have:=tp.two_le;omega
  obtain ⟨u,hu⟩:=dyadic (bp 0) (mb 0 ▸ ms 0) (sp 0) (os 0) ((sample 0).2.2.2.1 _ (pair 0).1).1 (one 0)
  subst b
  let x:=2^(2^u)
  have ch : ∃ᶠ n in atTop,∃j : Fin (t-1), (t∣Y n+1 ∨ t∣Z n+1) ∧ s n%(t-1)=j.val ∧ max t 257<s n := by
    apply (freq.and_eventually (gs.eventually_ge_atTop (max t 257+1))).mono
    rintro n ⟨h,g⟩;exact ⟨⟨_,Nat.mod_lt _ pos⟩,h,rfl,g⟩
  obtain ⟨j,hj⟩:=frequently_exists.mp ch
  have jc : j.val.Coprime (t-1) := by
    obtain ⟨n,_,res,high⟩:=hj.exists
    rw [←res];change (s n%(t-1)).gcd (t-1)=1
    rw [←Nat.gcd_rec (t-1) (s n),Nat.gcd_comm]
    exact (sp n).coprime_iff_not_dvd.mpr (fun d => (Nat.le_of_dvd pos d).not_gt (by omega))
  have row (n : ℕ) (res : s n%(t-1)=j.val) (high : max t 257<s n) :
      let v:=2^(2^u*s n*s n)*c
      (s n).Prime ∧ Odd (s n) ∧ max (x+1) t<s n ∧ s n%(t-1)=j.val ∧
      x^(s n)+1=(x+1)*Y n ∧ (x^(s n))^(s n)+1=(x^(s n)+1)*Z n ∧ Y n∈S n ∧ Z n∈S n ∧
      Y n≠Z n ∧ 4≤(S n).card ∧ S n⊆Icc 3 ((fun v : ℕ => ∏q∈v.primeFactors,(1+q^v.factorization q)) v) ∧ (∀q∈S n,q.Prime ∧ ¬q∣v) ∧
      (fun v : ℕ => ∏q∈v.primeFactors,(1+q^v.factorization q)) v*(fun T : Finset ℕ => T.prod (fun q => 1+q)) (S n)=2*v*(fun T : Finset ℕ => T.prod id) (S n) := by
    dsimp only
    rw [←eq n]
    have z:=sample n
    exact ⟨sp n,os n,max_lt (mb n ▸ ms n) (by omega),res,one n,two n,(pair n).1,(pair n).2.1,(pair n).2.2,
      z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1⟩
  have nd : ¬t∣x := fun d => nt ((Nat.prime_dvd_prime_iff_eq tp Nat.prime_two).mp (tp.dvd_of_dvd_pow d))
  by_cases internal : t∣x+1
  · have hits (n : ℕ) (h : t∣Y n+1 ∨ t∣Z n+1) : t∣s n+1 ∧ t∣Y n+1 ∧ t∣Z n+1 := by
      have test := (both_shifts (os n) (one n) (two n)).2.2 t internal
      have v:=h.elim test.1.mp test.2.mp
      exact ⟨v,test.1.mpr v,test.2.mpr v⟩
    have charge := hj.mono (fun n h => show t^((x+1).factorization t+2)∣(2^(a n)+1)*(1+Y n)*(1+Z n) from by
      have bin : t^((x+1).factorization t)∣2^(a n)+1 := by
        rw [seed n,mb n];exact dvd_mul_of_dvd_right (tp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _) |>.mpr le_rfl) _
      rw [show t^((x+1).factorization t+2)=t^((x+1).factorization t)*t*t by ring,add_comm 1 (Y n),add_comm 1 (Z n)]
      exact Nat.mul_dvd_mul (Nat.mul_dvd_mul bin (hits n h.1).2.1) (hits n h.1).2.2)
    obtain ⟨f,mono,ok⟩:=extraction_of_frequently_atTop hj
    apply inside c u t j.val (s ∘ f) (Y ∘ f) (Z ∘ f) (S ∘ f) L co kernel mem jc
      (fun n => row _ (ok n).2.1 (ok n).2.2) (fun q => mono.tendsto_atTop.eventually (stable q)) gain rays internal (fun ht => fermat_of_internal ht tp internal) _
      (limit_charge co tp tc nt smallrow stable gy gz charge) (gs.comp mono.tendsto_atTop)
    intro n;exact ⟨(hits _ (ok n).1).1,fun _ => simultaneous tp nt internal (os _) (one _) (two _)⟩
  have away : x%t+1≠t := by
    intro bad
    exact internal ((((Nat.mod_modEq x t).add_right 1).dvd_iff (dvd_refl t)).mp (by rw [bad]))
  have sieve (n : ℕ) (high : max t 257<s n) (st : t≤257) := classify u tp nt st (sp n) (by omega : t<s n) away
  have tests (n : ℕ) := marks tp nd (one n) (two n)
  have split : ∃ᶠ n in atTop, ((t∣Y n+1 ∧ t∣Z n+1) ∧ s n%(t-1)=j.val ∧ max t 257<s n) ∨
      (((t∣Y n+1 ∧ ¬t∣Z n+1) ∨ (t∣Z n+1 ∧ ¬t∣Y n+1)) ∧ s n%(t-1)=j.val ∧ max t 257<s n) := by
    apply hj.mono; rintro n ⟨h,res,high⟩
    by_cases y : t∣Y n+1 <;> by_cases z : t∣Z n+1 <;> first
      | exact Or.inl ⟨⟨y,z⟩,res,high⟩
      | exact Or.inr ⟨Or.inl ⟨y,z⟩,res,high⟩
      | exact Or.inr ⟨Or.inr ⟨z,y⟩,res,high⟩
      | exact (h.elim y z).elim
  rcases frequently_or_distrib.mp split with twice|once
  · have charge := twice.mono (fun n h => show t^2∣(2^(a n)+1)*(1+Y n)*(1+Z n) from by
      rw [pow_two,mul_assoc,add_comm 1 (Y n),add_comm 1 (Z n)]
      exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul h.1.1 h.1.2) _)
    obtain ⟨f,mono,ok⟩:=extraction_of_frequently_atTop twice
    apply double c u t j.val (s ∘ f) (Y ∘ f) (Z ∘ f) (S ∘ f) L co kernel mem jc
      (fun n => row _ (ok n).2.1 (ok n).2.2) (fun q => mono.tendsto_atTop.eventually (stable q)) gain rays internal _ _
      (limit_charge co tp tc nt smallrow stable gy gz charge) (gs.comp mono.tendsto_atTop)
    · intro st
      let n:=f 0
      have h:=(sieve n (ok 0).2.2 st).2 ((tests n).1 (ok 0).1.1) ((tests n).2 (ok 0).1.2)
      rw [(ok 0).2.1] at h
      rcases h with ⟨rfl,hx,hj'⟩|⟨rfl,hx,hj'⟩
      · exact Or.inl ⟨rfl,hx,hj',base79 hx⟩
      · exact Or.inr ⟨rfl,hx,hj',base131 hx⟩
    · intro n
      have h:=external_involution tp nt nd internal (sp (f n)).pos (one _) (two _) (ok n).1.1
      exact ⟨(ok n).1.1,(ok n).1.2,h.1.mp (ok n).1.2,h.2⟩
  · have charge := once.mono (fun n h => show t^1∣(2^(a n)+1)*(1+Y n)*(1+Z n) from by
      rw [pow_one,mul_assoc,add_comm 1 (Y n),add_comm 1 (Z n)]
      exact dvd_mul_of_dvd_right (h.1.elim (fun a => dvd_mul_of_dvd_left a.1 _) (fun a => dvd_mul_of_dvd_right a.1 _)) _)
    obtain ⟨f,mono,ok⟩:=extraction_of_frequently_atTop once
    apply single c u t j.val (s ∘ f) (Y ∘ f) (Z ∘ f) (S ∘ f) L co kernel mem jc
      (fun n => row _ (ok n).2.1 (ok n).2.2) (fun q => mono.tendsto_atTop.eventually (stable q)) gain rays internal _
      (fun n => (ok n).1) (limit_charge co tp tc nt smallrow stable gy gz charge) (gs.comp mono.tendsto_atTop)
    intro bad
    have bounds : ∀q∈([3,5,7,13,17,31,41,61,89,97,113,127,151,157,193,223,229,233,241,257] : List ℕ),q≤257 := by decide
    have h:=(sieve (f 0) (ok 0).2.2 (bounds _ bad)).1 bad
    exact (ok 0).1.elim (fun v => h.1 ((tests _).1 v.1)) (fun v => h.2 ((tests _).2 v.1))

end Proof
end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H4_R1
