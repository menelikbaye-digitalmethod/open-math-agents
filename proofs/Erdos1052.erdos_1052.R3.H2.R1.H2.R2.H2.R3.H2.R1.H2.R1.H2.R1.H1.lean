import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1
import Mathlib

/- Component-window certificates by @Denyven. Euler identity from @Salofe, dyadic valuation from Mikko Nyman. -/

/-
# Three necessary components in the ten-prime case of Erdős 1052

For a unitary-perfect natural number with ten distinct prime divisors, its
3-adic, 5-adic, and 7-adic valuations are all one. The final statement is
UnitaryComponentSearch.valuations_three_five_seven_of_ten.

The argument uses an Euler-product identity from @Salofe and a dyadic
valuation argument following Mikko Nyman. The residual transition, finite
window method, and executable certificates below establish the restriction.
-/


/- The odd prime support forced by a reduced unitary divisor ratio. -/

open Finset

namespace UnitaryComponentBounds

lemma forced_support {D N a : ℕ} {U : Finset ℕ} {e : ℕ → ℕ}
    (reduced : D.Coprime N) (primes : ∀ q ∈ U, q.Prime)
    (balance : D ∣ N * (2^a * ∏ q ∈ U, q^(e q))) :
    D.primeFactors.erase 2 ⊆ U := by
  intro p h
  have hD := Finset.mem_of_mem_erase h
  have hp := Nat.prime_of_mem_primeFactors hD
  have hn := Finset.ne_of_mem_erase h
  have hd := (Nat.dvd_of_mem_primeFactors hD).trans (reduced.dvd_of_dvd_mul_left balance)
  rcases hp.dvd_mul.mp hd with heven | hodd
  · exact (hn ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow heven))).elim
  · obtain ⟨q,hq,hpow⟩ := (hp.prime.dvd_finsetProd_iff (fun q => q^(e q))).mp hodd
    have heq := (Nat.prime_dvd_prime_iff_eq hp (primes q hq)).mp (hp.dvd_of_dvd_pow hpow)
    exact heq ▸ hq

lemma new_shift {x N a p k : ℕ} {U : Finset ℕ} {e : ℕ → ℕ}
    (hp : p.Prime) (odd : p ≠ 2) (missing : p ∉ U)
    (primes : ∀ q ∈ U, q.Prime) (power : p^k ∣ x+1)
    (balance : x+1 ∣ N * (x * (2^a * ∏ q ∈ U, q^(e q)))) : p^k ∣ N := by
  let remnant := 2^a * ∏ q ∈ U, q^(e q)
  have shift : (x+1).Coprime x := by simp
  have removeX : x+1 ∣ N * remnant := shift.dvd_of_dvd_mul_left
    (show x+1 ∣ x * (N * remnant) by simpa only [Nat.mul_left_comm] using balance)
  have cop : p.Coprime remnant := hp.coprime_iff_not_dvd.mpr (by
    intro divides
    rcases hp.dvd_mul.mp divides with heven | hodd
    · exact odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow heven))
    · obtain ⟨q,hq,hpow⟩ := (hp.prime.dvd_finsetProd_iff (fun q => q^(e q))).mp hodd
      have heq := (Nat.prime_dvd_prime_iff_eq hp (primes q hq)).mp (hp.dvd_of_dvd_pow hpow)
      exact missing (heq ▸ hq))
  exact (cop.pow_left k).dvd_of_dvd_mul_right (power.trans removeX)

end UnitaryComponentBounds

/- Bounded prime power and multiplicative shift enumeration. -/

open Finset
namespace UnitaryComponentBounds

def powersIn (bases : Finset ℕ) (lo hi : ℕ) : Finset ℕ :=
  bases.biUnion (fun p => ((Finset.Icc 1 (Nat.log p hi)).image (p^·)).filter (fun x => lo ≤ x))

lemma mem_powersIn {bases : Finset ℕ} {p e lo hi : ℕ} (base : p ∈ bases)
    (prime : p.Prime) (pos : 0 < e) (minVal : lo ≤ p^e) (maxVal : p^e ≤ hi) :
    p^e ∈ powersIn bases lo hi := by
  apply Finset.mem_biUnion.mpr
  refine ⟨p,base,Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e,?_,rfl⟩,minVal⟩⟩
  exact Finset.mem_Icc.mpr ⟨pos,Nat.le_log_of_pow_le prime.one_lt maxVal⟩

def admissible : List (ℕ × ℕ) → ℕ → Prop
  | [], w => w=1
  | (p,b)::rows,w => ∃ j ≤ b, ∃ t, 0<t ∧ admissible rows t ∧ w=p^j*t

def smooth : List (ℕ × ℕ) → ℕ → Finset ℕ
  | [], _ => {1}
  | (p,b)::rows, cap =>
    (Finset.range (min b (Nat.log p cap)+1)).biUnion (fun j =>
      (smooth rows (cap/p^j)).image (fun t => p^j*t))

lemma smooth_complete {rows : List (ℕ × ℕ)} {cap w : ℕ}
    (bases : ∀ z ∈ rows, 1 < z.1) (within : w ≤ cap) (fit : admissible rows w) :
    w ∈ smooth rows cap := by
  induction rows generalizing w cap with
  | nil => simpa only [admissible, smooth, Finset.mem_singleton] using fit
  | cons pair rows ih =>
    obtain ⟨p,b⟩ := pair
    obtain ⟨j,jle,t,tpos,tfit,rfl⟩ := fit
    have hp := bases (p,b) List.mem_cons_self
    have pp : 0 < p^j := pow_pos (by omega : 0<p) _
    have jlog : j ≤ Nat.log p cap := Nat.le_log_of_pow_le hp
      ((Nat.le_mul_of_pos_right (p^j) tpos).trans within)
    have rest : t ≤ cap/p^j := (Nat.le_div_iff_mul_le pp).mpr
      (by simpa only [Nat.mul_comm t] using within)
    have h := ih (fun z hz => bases z (List.mem_cons_of_mem _ hz)) rest tfit
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr (by omega),Finset.mem_image.mpr ⟨t,h,rfl⟩⟩


private lemma fits_product (bases : List ℕ) (limit exp : ℕ → ℕ)
    (positive : ∀ p ∈ bases, 0 < p) (bounded : ∀ p ∈ bases, exp p ≤ limit p) :
    admissible (bases.map (fun p => (p,limit p))) ((bases.map (fun p => p^(exp p))).prod) := by
  induction bases with
  | nil => rfl
  | cons p ps ih =>
    have pos := fun q hq => positive q (List.mem_cons_of_mem p hq)
    have hb := fun q hq => bounded q (List.mem_cons_of_mem p hq)
    refine ⟨exp p,bounded _ List.mem_cons_self,_,?_,ih pos hb,rfl⟩
    apply List.prod_pos
    intro x hx
    rcases List.mem_map.mp hx with ⟨q,hq,rfl⟩
    exact pow_pos (pos q hq) _

private lemma list_product (bases : List ℕ) (f : ℕ → ℕ) (unique : bases.Nodup) :
    (bases.map f).prod = ∏ p ∈ bases.toFinset, f p := by
  induction bases with
  | nil => simp
  | cons p ps ih =>
    have hn := List.nodup_cons.mp unique
    have missing : p ∉ ps.toFinset := by simpa only [List.mem_toFinset] using hn.1
    simp only [List.map_cons,List.prod_cons,List.toFinset_cons,Finset.prod_insert missing,ih hn.2]

/-- A prime-factor support and exponent bound certify coverage by the executable
bounded product enumeration. The list of bases is explicit and computable. -/
lemma member_of_factorization {s cap : ℕ} (nz : s ≠ 0) (small : s ≤ cap)
    (bases : List ℕ) (limit : ℕ → ℕ) (unique : bases.Nodup)
    (primes : ∀ p ∈ bases, p.Prime) (support : s.primeFactors ⊆ bases.toFinset)
    (bounded : ∀ p ∈ bases, s.factorization p ≤ limit p) :
    s ∈ smooth (bases.map fun p => (p,limit p)) cap := by
  have rebuild : (bases.map (fun p => p^(s.factorization p))).prod = s := by
    calc
      _ = ∏ p ∈ bases.toFinset, p^(s.factorization p) := list_product bases _ unique
      _ = ∏ p ∈ s.primeFactors, p^(s.factorization p) := by
        apply (Finset.prod_subset support ?_).symm
        intro p _ absent
        have ha : p ∉ s.factorization.support := by simpa only [Nat.support_factorization] using absent
        simp only [Finsupp.notMem_support_iff.mp ha,pow_zero]
      _ = s := (Nat.prod_primeFactors_pow_factorization nz).symm
  apply smooth_complete (fun z mem => ?_) small
  · rw [←rebuild]
    exact fits_product bases limit s.factorization (fun p hp => (primes p hp).pos) bounded
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
    exact (primes p hp).one_lt


def shiftLimit (N cap : ℕ) (forced : Finset ℕ) (p : ℕ) : ℕ :=
  if p=2 ∨ p ∈ forced then Nat.log p cap else N.factorization p

/-- If every odd base after x is forced, this list enumerates every possible
value of x+1 up to the supplied cap. It retains full prime multiplicities. -/
lemma actual_shift_member {x N cap a : ℕ} {forced : Finset ℕ} {e : ℕ → ℕ}
    (posN : N ≠ 0) (small : x+1 ≤ cap) (primes : ∀ q ∈ forced, q.Prime)
    (balance : x+1 ∣ N * (x * (2^a * ∏ q ∈ forced, q^(e q))))
    (bases : List ℕ) (unique : bases.Nodup)
    (values : bases.toFinset = insert 2 (forced ∪ N.primeFactors)) :
    x+1 ∈ smooth (bases.map fun p => (p,shiftLimit N cap forced p)) cap := by
  have hpall : ∀ p ∈ bases, p.Prime := by
    intro p mem
    have h : p ∈ bases.toFinset := List.mem_toFinset.mpr mem
    rw [values, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact Nat.prime_two
    · exact primes _ h
    · exact Nat.prime_of_mem_primeFactors h
  apply member_of_factorization (Nat.succ_ne_zero _) small bases _ unique hpall
  · intro p mem
    have hp := Nat.prime_of_mem_primeFactors mem
    rw [values,Finset.mem_insert,Finset.mem_union]
    by_cases two : p=2
    · exact Or.inl two
    by_cases inside : p ∈ forced
    · exact Or.inr (Or.inl inside)
    have pow : p^1 ∣ x+1 := by simpa only [pow_one] using Nat.dvd_of_mem_primeFactors mem
    have dv := new_shift hp two inside primes pow balance
    exact Or.inr (Or.inr (Nat.mem_primeFactors.mpr ⟨hp,by simpa only [pow_one] using dv,posN⟩))
  · intro p mem
    have hp := hpall p mem
    have power : p^((x+1).factorization p) ∣ x+1 := Nat.ordProj_dvd _ _
    by_cases inside : p=2 ∨ p ∈ forced
    · rw [shiftLimit,if_pos inside]
      exact Nat.le_log_of_pow_le hp.one_lt ((Nat.le_of_dvd (Nat.succ_pos _) power).trans small)
    · rw [shiftLimit,if_neg inside]
      rcases not_or.mp inside with ⟨odd,missing⟩
      exact (hp.pow_dvd_iff_le_factorization posN).mp (new_shift hp odd missing primes power balance)


lemma last_two_equation {N D x y : ℕ} (hD : 0 < D) (hND : D < N)
    (bal : D * (x+1) * (y+1) = N * x * y) :
    D < (N-D)*x ∧ ((N-D)*x - D)*y = D*(x+1) := by
  have expanded : (N-D)*x*y = D*(x+y+1) := by
    have h : D * (x+1) * (y+1) = ((N-D)+D)*x*y := by
      simpa only [Nat.sub_add_cancel hND.le] using bal
    nlinarith only [h]
  have strict : D < (N-D)*x := by
    by_contra! bad
    have small := Nat.mul_le_mul_right y bad
    have pos : 0 < D*(x+1) := Nat.mul_pos hD (Nat.succ_pos _)
    nlinarith only [expanded,small,pos]
  refine ⟨strict,?_⟩
  rw [Nat.sub_mul,expanded,show D*(x+y+1) = D*(x+1) + D*y by ring,Nat.add_sub_cancel]
  
private lemma sorted_last_two {N D x y : ℕ} (hD : 0 < D) (hND : D < N)
    (hy : 0 < y) (hxy : x ≤ y) (bal : D*(x+1)*(y+1)=N*x*y) :
    y ≤ D*(1+3*D/(N-D)) := by
  obtain ⟨pos, product⟩ := last_two_equation hD hND bal
  have hx : (N-D)*x*y = D*(x+y+1) := by
    have h : D * (x+1) * (y+1) = ((N-D)+D)*x*y := by
      simpa only [Nat.sub_add_cancel hND.le] using bal
    nlinarith only [h]
  have h3 : ((N-D)*x)*y ≤ (3*D)*y := calc
    _ = D*(x+y+1) := hx
    _ ≤ D*(3*y) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  have hd : x ≤ 3*D/(N-D) := (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hND)).mpr
    (by simpa only [Nat.mul_comm x] using Nat.le_of_mul_le_mul_right h3 hy)
  calc
    y ≤ ((N-D)*x-D)*y := Nat.le_mul_of_pos_left y (Nat.sub_pos_of_lt pos)
    _ = D*(x+1) := product
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

lemma last_two_bound {N D x y : ℕ} (hD : 0 < D) (hND : D < N)
    (hx : 0 < x) (hy : 0 < y) (bal : D*(x+1)*(y+1)=N*x*y) :
    max x y ≤ D*(1+3*D/(N-D)) := by
  rcases le_total x y with le | le
  · rw [max_eq_right le]
    exact sorted_last_two hD hND hy le bal
  · rw [max_eq_left le]
    exact sorted_last_two hD hND hx le (by simpa only [Nat.mul_right_comm] using bal)


open Finset

def terminalPairs (N D aMin : ℕ) : Finset (ℕ × ℕ) :=
  let limit := D*(1+3*D/(N-D))
  let denom := fun a : ℕ => (N-D)*2^a-D
  let num := fun a : ℕ => D*(2^a+1)
  ((Finset.Icc aMin (Nat.log 2 limit)).filter (fun a =>
     0 < denom a ∧ (num a) % (denom a)=0)).image (fun a => (a,num a/denom a))

/-- Any actual final odd component is present in this finite list alongside
the exponent of the even one. Divisibility, the denominator and the bound on
the exponent are all checked using natural numbers. -/
lemma terminal_complete {N D a aMin y : ℕ}
    (hD : 0<D) (hND : D<N) (hy : 0<y) (lo : aMin≤a)
    (balance : D*(2^a+1)*(y+1)=N*2^a*y) : (a,y) ∈ terminalPairs N D aMin := by
  have eqn := last_two_equation hD hND balance
  have limited := last_two_bound hD hND (pow_pos (by decide : 0<2) _) hy balance
  have hi := Nat.le_log_of_pow_le (by decide : 1 < 2) ((le_max_left (2^a) y).trans limited)
  have pos := Nat.sub_pos_of_lt eqn.1
  have divides : (N-D)*2^a-D ∣ D*(2^a+1) := ⟨y,eqn.2.symm⟩
  apply Finset.mem_image.mpr
  refine ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo,hi⟩,pos,Nat.mod_eq_zero_of_dvd divides⟩,?_⟩
  dsimp only
  rw [←eqn.2,Nat.mul_div_cancel_left _ pos]

end UnitaryComponentBounds

/- Product bounds for a finite family of unitary components. -/
open Finset
namespace UnitaryComponentBounds

lemma slope {x y : ℕ} (h : x ≤ y) : (y+1)*x ≤ (x+1)*y := by
  nlinarith only [h]

/-- Replacing individual denominators by lower bounds increases the product
of the abundancy factors (x+1)/x. Cross-multiplication also covers zero. -/
lemma family_ratio {ι : Type*} (U : Finset ι) (small big : ι → ℕ)
    (h : ∀ i ∈ U, small i ≤ big i) :
    (∏ i ∈ U, (big i+1)) * (∏ i ∈ U, small i) ≤
    (∏ i ∈ U, (small i+1)) * (∏ i ∈ U, big i) := by
  have both : (∏ i ∈ U, (big i+1)*small i) ≤ (∏ i ∈ U, (small i+1)*big i) :=
    Finset.prod_le_prod' (fun i hi => slope (h i hi))
  simpa only [Finset.prod_mul_distrib] using both

/-- In an exact reduced-ratio state, simultaneous lower bounds for all
remaining odd components and the dyadic component pass this integer test. -/
lemma necessary {ι : Type*} (U : Finset ι) (small big : ι → ℕ)
    {N D E L : ℕ} (hE : 0 < E) (positive : ∀ i ∈ U, 0 < big i)
    (lowerE : L ≤ E) (lower : ∀ i ∈ U, small i ≤ big i)
    (balance : D*((E+1)*(∏ i ∈ U, (big i+1))) = N*(E*(∏ i ∈ U, big i))) :
    N*(L*(∏ i ∈ U, small i)) ≤ D*((L+1)*(∏ i ∈ U, (small i+1))) := by
  have price := family_ratio U small big lower
  have joined := Nat.mul_le_mul (slope lowerE) price
  have scale : 0 < E*(∏ i ∈ U, big i) := Nat.mul_pos hE (Finset.prod_pos positive)
  apply Nat.le_of_mul_le_mul_right _ scale
  calc
    N*(L*(∏ i ∈ U,small i)) * (E*(∏ i ∈ U,big i)) =
      (N*(E*(∏ i ∈ U,big i))) * (L*(∏ i ∈ U,small i)) := by ring
    _ = D * (((E+1)*L) * ((∏ i ∈ U,(big i+1))*(∏ i ∈ U,small i))) := by
      rw [←balance]
      ring
    _ ≤ D * (((L+1)*E) * ((∏ i ∈ U,(small i+1))*(∏ i ∈ U,big i))) :=
      Nat.mul_le_mul_left D joined
    _ = D*((L+1)*(∏ i ∈ U,(small i+1))) * (E*(∏ i ∈ U,big i)) := by ring


lemma next_balance {N D x E P Q : ℕ} (pos : 0<D)
    (bal : D*((E+1)*((x+1)*P)) = N*(E*(x*Q))) :
    let g := (D*(x+1)).gcd (N*x)
    (D*(x+1)/g).Coprime (N*x/g) ∧
      (D*(x+1)/g)*((E+1)*P) = (N*x/g)*(E*Q) := by
  let u := D*(x+1)
  let v := N*x
  let g := u.gcd v
  have hu : 0<u := Nat.mul_pos pos (Nat.succ_pos _)
  have hg : 0<g := Nat.gcd_pos_of_pos_left v hu
  have old : u*((E+1)*P) = v*(E*Q) := calc
    _ = D*((E+1)*((x+1)*P)) := by dsimp [u]; ring
    _ = N*(E*(x*Q)) := bal
    _ = _ := by dsimp [v]; ring
  change (u/g).Coprime (v/g) ∧ (u/g)*((E+1)*P) = (v/g)*(E*Q)
  refine ⟨Nat.coprime_div_gcd_div_gcd hg,?_⟩
  apply Nat.eq_of_mul_eq_mul_right hg
  calc
    ((u/g)*((E+1)*P))*g = ((u/g)*g)*((E+1)*P) := by ring
    _ = u*((E+1)*P) := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left u v)]
    _ = v*(E*Q) := old
    _ = ((v/g)*g)*(E*Q) := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right u v)]
    _ = ((v/g)*(E*Q))*g := by ring

end UnitaryComponentBounds

/- A residual state always retains the exact prime bases and their exponents.
The executable search uses its rational numerator and denominator, lower
bound for the next odd component, product used so far, and two-adic weight. -/

open Finset
namespace UnitaryComponentSearch
open UnitaryComponentBounds

structure State where
  num : ℕ
  den : ℕ
  low : ℕ
  used : ℕ
  weight : ℕ
deriving DecidableEq, Repr

def State.next (s : State) (x : ℕ) : State :=
  let u := s.den*(x+1)
  let v := s.num*x
  let g := u.gcd v
  ⟨v/g,u/g,x+2,s.used*x,s.weight+(x+1).factorization 2⟩

structure Witness (s : State) (a : ℕ) (U : Finset ℕ) (e : ℕ → ℕ) : Prop where
  den_pos : 0 < s.den
  reduced : s.den.Coprime s.num
  even_exp : 0 < a
  used_odd : Odd s.used
  prime : ∀ p ∈ U, p.Prime
  odd : ∀ p ∈ U, p ≠ 2
  exponent : ∀ p ∈ U, 0 < e p
  lower : ∀ p ∈ U, s.low ≤ p^(e p)
  free : ∀ p ∈ U, p.Coprime s.used
  balance : s.den*((2^a+1)*(∏ p ∈ U, (p^(e p)+1))) = s.num*(2^a*(∏ p ∈ U, p^(e p)))
  weight : a+1 = s.weight + ∑ p ∈ U, (p^(e p)+1).factorization 2

def Feasible (k : ℕ) (s : State) : Prop :=
  ∃ a U e, U.card=k ∧ Witness s a U e

lemma Witness.dvd {s a U e} (w : Witness s a U e) :
    s.den ∣ s.num*(2^a*(∏ p ∈ U, p^(e p))) := ⟨_,w.balance.symm⟩

lemma Witness.used_coprime {s a U e} (w : Witness s a U e) : s.used.Coprime s.den := by
  have even : s.used.Coprime (2^a) := (Nat.coprime_two_right.mpr w.used_odd).pow_right a
  have odd : s.used.Coprime (∏ p ∈ U,p^(e p)) :=
    Nat.Coprime.prod_right (fun p hp => (w.free p hp).symm.pow_right _)
  exact Nat.Coprime.of_dvd_right (w.reduced.dvd_of_dvd_mul_left w.dvd) (even.mul_right odd)

lemma Witness.forced {s a U e} (w : Witness s a U e) : s.den.primeFactors.erase 2 ⊆ U :=
  forced_support w.reduced w.prime w.dvd

lemma Witness.positive {s a U e} (w : Witness s a U e) {p} (hp : p ∈ U) :
    0 < p^(e p) := pow_pos (w.prime p hp).pos _

lemma Witness.strict_ratio {s a U e} (w : Witness s a U e) : s.den < s.num := by
  have pos : 0 < ∏ p ∈ U,p^(e p) := Finset.prod_pos (fun _ hp => w.positive hp)
  have ratio : (∏ p ∈ U,p^(e p)) ≤ ∏ p ∈ U,(p^(e p)+1) :=
    Finset.prod_le_prod' (fun _ _ => Nat.le_succ _)
  have increased : 2^a*(∏ p ∈ U,p^(e p)) < (2^a+1)*(∏ p ∈ U,(p^(e p)+1)) := calc
    _ < (2^a+1)*(∏ p ∈ U,p^(e p)) := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) pos
    _ ≤ _ := Nat.mul_le_mul_left _ ratio
  have h := Nat.mul_lt_mul_of_pos_left increased w.den_pos
  rw [w.balance] at h
  exact Nat.lt_of_mul_lt_mul_right h

lemma Witness.even_strict {s a U e} (w : Witness s a U e) (some : U.Nonempty) :
    s.den*(2^a+1) < s.num*2^a := by
  have inc : (∏ p ∈ U,p^(e p)) < ∏ p ∈ U,(p^(e p)+1) :=
    Finset.prod_lt_prod_of_nonempty (fun _ hp => w.positive hp) (fun _ _ => Nat.lt_succ_self _) some
  have pos : 0<s.den*(2^a+1) := Nat.mul_pos w.den_pos (Nat.succ_pos _)
  have h := Nat.mul_lt_mul_of_pos_left inc pos
  rw [Nat.mul_assoc, Nat.mul_assoc, w.balance, ←Nat.mul_assoc] at h
  rw [← Nat.mul_assoc s.num] at h
  exact Nat.lt_of_mul_lt_mul_right h

lemma Witness.weight_floor {s a U e} (w : Witness s a U e) : s.weight+U.card-1 ≤ a := by
  have count : U.card ≤ ∑ p ∈ U,(p^(e p)+1).factorization 2 := by
    calc
      _ = ∑ _p ∈ U, (1:ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun p hp =>
        Nat.prime_two.factorization_pos_of_dvd (by omega)
          (even_iff_two_dvd.mp (((w.prime p hp).odd_of_ne_two (w.odd p hp)).pow.add_one))
  have := w.weight
  omega

lemma Witness.next_of_min {s a U e} (w : Witness s a U e) {p} (hp : p ∈ U)
    (least : ∀ q ∈ U, p^(e p) ≤ q^(e q)) : Witness (s.next (p^(e p))) a (U.erase p) e := by
  let x := p^(e p)
  have xo : Odd x := ((w.prime p hp).odd_of_ne_two (w.odd p hp)).pow
  have prod := Finset.mul_prod_erase U (fun q => q^(e q)) hp
  have shifted := Finset.mul_prod_erase U (fun q => q^(e q)+1) hp
  have summed := Finset.add_sum_erase U (fun q => (q^(e q)+1).factorization 2) hp
  let u := s.den*(x+1)
  let v := s.num*x
  let g := u.gcd v
  have hd : 0<u := Nat.mul_pos w.den_pos (Nat.succ_pos _)
  have hg : 0<g := Nat.gcd_pos_of_pos_left v hd
  have old : s.den*((2^a+1)*((x+1)*(∏ q ∈ U.erase p,(q^(e q)+1)))) =
      s.num*(2^a*(x*(∏ q ∈ U.erase p,q^(e q)))) := by
    dsimp only [x]
    rw [shifted,prod,w.balance]
  have transferred := next_balance w.den_pos old
  have ex : p ∣ x := dvd_pow_self p (w.exponent p hp).ne'
  refine ⟨Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left u v)) hg,transferred.1,w.even_exp,
    w.used_odd.mul xo,?_,?_,?_,?_,?_,transferred.2,?_⟩
  · exact fun q hq => w.prime q (Finset.mem_of_mem_erase hq)
  · exact fun q hq => w.odd q (Finset.mem_of_mem_erase hq)
  · exact fun q hq => w.exponent q (Finset.mem_of_mem_erase hq)
  · intro q hq
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
    have minq : x ≤ q^(e q) := least q mem
    have neq : x ≠ q^(e q) := by
      intro eq
      have dvd : p ∣ q^(e q) := eq ▸ ex
      exact ne ((Nat.prime_dvd_prime_iff_eq (w.prime p hp) (w.prime q mem)).mp
        ((w.prime p hp).dvd_of_dvd_pow dvd)).symm
    have qo : Odd (q^(e q)) := ((w.prime q mem).odd_of_ne_two (w.odd q mem)).pow
    obtain ⟨i,hi⟩ := xo
    obtain ⟨j,hj⟩ := qo
    change x+2 ≤ q^(e q)
    omega
  · intro q hq
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
    exact (w.free q mem).mul_right (((Nat.coprime_primes (w.prime q mem) (w.prime p hp)).mpr ne).pow_right _)
  · change a+1 = s.weight+(x+1).factorization 2 + _
    have wt := w.weight
    dsimp only [x] at *
    omega

end UnitaryComponentSearch

open Finset
namespace UnitaryComponentSearch
open UnitaryComponentBounds

def expFloor (s : State) (k : ℕ) : ℕ :=
  let q := s.den / (s.num - s.den)
  max 1 (max (s.weight+k-1) (if q=0 then 0 else Nat.log 2 q+1))

def enough (s : State) (k m : ℕ) : Prop :=
  let L := 2^(expFloor s k)
  s.num*(L*m^k) ≤ s.den*((L+1)*(m+1)^k)

instance (s : State) (k m : ℕ) : Decidable (enough s k m) := by
  unfold enough
  infer_instance

lemma Witness.expFloor_le {s a U e} (w : Witness s a U e) (h : U.Nonempty) :
    expFloor s U.card ≤ a := by
  have wlt := w.even_strict h
  have sub := Nat.sub_add_cancel w.strict_ratio.le
  have lt : s.den < (s.num - s.den)*2^a := by
    nlinarith only [wlt, congrArg (fun t : ℕ => t*2^a) sub]
  have div : s.den / (s.num-s.den) < 2^a :=
    (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt w.strict_ratio)).mpr (by simpa only [mul_comm] using lt)
  unfold expFloor
  dsimp only
  apply max_le w.even_exp
  apply max_le w.weight_floor
  split
  · exact Nat.zero_le _
  · rename_i nz
    exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow nz div)

lemma Witness.enough {s a U e m} (w : Witness s a U e) (h : U.Nonempty)
    (low : ∀ p ∈ U, m ≤ p^(e p)) : enough s U.card m := by
  have raised : 2^(expFloor s U.card) ≤ 2^a := Nat.pow_le_pow_right (by decide) (w.expFloor_le h)
  simpa only [UnitaryComponentSearch.enough,Finset.prod_const] using
    necessary U (fun _ => m) (fun p => p^(e p)) (pow_pos (by decide : 0<2) a)
      (fun _ hp => w.positive hp) raised low w.balance

def smallTest (ps : List ℕ) (x : ℕ) : Bool :=
  ps.all fun p => decide (x%p ≠ 0 ∨ p^(Nat.log p x)=x)

lemma smallTest_pow (ps : List ℕ) (primes : ∀ q ∈ ps, q.Prime) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    smallTest ps (p^j) = true := by
  apply List.all_eq_true.mpr
  intro q mem
  apply decide_eq_true
  by_cases dvd : q ∣ p^j
  · have eq := (Nat.prime_dvd_prime_iff_eq (primes q mem) hp).mp ((primes q mem).dvd_of_dvd_pow dvd)
    subst q
    exact Or.inr (by rw [Nat.log_pow hp.one_lt])
  · exact Or.inl (fun hz => dvd (Nat.dvd_of_mod_eq_zero hz))

/-- Every genuine next component survives the arithmetic tests, and its
successor satisfies the same witness equations with one fewer component. -/
lemma next_mem_interval {s k cut} (h : Feasible (k+1) s) (hi : ¬ enough s (k+1) (cut+1))
    (ps : List ℕ) (primes : ∀ q ∈ ps, q.Prime) :
    ∃ x ∈ Finset.Icc s.low cut, Odd x ∧ x.Coprime s.used ∧ smallTest ps x=true ∧
      (s.next x).used.Coprime (s.next x).den ∧ Feasible k (s.next x) := by
  obtain ⟨a,U,e,cu,w⟩ := h
  have nonempty : U.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p,hp,least⟩ := Finset.exists_min_image U (fun p => p^(e p)) nonempty
  have upper : p^(e p) ≤ cut := by
    by_contra! le
    exact hi (cu ▸ w.enough nonempty (fun q hq => (Nat.succ_le_of_lt le).trans (least q hq)))
  have next := w.next_of_min hp least
  refine ⟨p^(e p), Finset.mem_Icc.mpr ⟨w.lower p hp,upper⟩,
    ((w.prime p hp).odd_of_ne_two (w.odd p hp)).pow, (w.free p hp).pow_left _,
    smallTest_pow ps primes (w.prime p hp) _, next.used_coprime, a,U.erase p,e,?_,next⟩
  rw [Finset.card_erase_of_mem hp,cu]
  omega

lemma terminal_mem {s} (h : Feasible 1 s) :
    ∃ a x, (a,x) ∈ terminalPairs s.num s.den (max 1 s.weight) ∧
      s.low≤x ∧ Odd x ∧ x.Coprime s.used ∧ a+1=s.weight+(x+1).factorization 2 := by
  obtain ⟨a,U,e,hc,w⟩ := h
  obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp hc
  have hp : p ∈ ({p}:Finset ℕ) := by simp
  have hw := w.weight_floor
  simp only [Finset.card_singleton,Nat.add_sub_cancel] at hw
  have bal := w.balance
  simp only [Finset.prod_singleton] at bal
  have t := terminal_complete w.den_pos w.strict_ratio (w.positive hp)
    (max_le w.even_exp hw) (by simpa only [Nat.mul_assoc] using bal)
  exact ⟨a,p^(e p),t,w.lower p hp,((w.prime p hp).odd_of_ne_two (w.odd p hp)).pow,
    (w.free p hp).pow_left _, by simpa only [Finset.sum_singleton] using w.weight⟩

end UnitaryComponentSearch

open Finset
namespace UnitaryComponentSearch
open UnitaryComponentBounds

def admissibleNext (ps : List ℕ) (s : State) (x : ℕ) : Bool :=
  decide (x%2=1 ∧ x.Coprime s.used ∧ smallTest ps x=true ∧
    (s.next x).used.Coprime (s.next x).den)

def closedTerminal (s : State) : Bool :=
  decide (∀ z ∈ terminalPairs s.num s.den (max 1 s.weight),
    ¬ (s.low ≤ z.2 ∧ z.2%2=1 ∧ z.2.Coprime s.used ∧
       z.1+1=s.weight+(z.2+1).factorization 2))

lemma closedTerminal_sound {s} (closed : closedTerminal s=true) : ¬ Feasible 1 s := by
  intro possible
  obtain ⟨a,x,mem,lo,odd,free,weight⟩ := terminal_mem possible
  exact (of_decide_eq_true closed) (a,x) mem ⟨lo,Nat.odd_iff.mp odd,free,weight⟩

/-- The witness at the next state is impossible if every admissible member
of a sound upper window passes its declared child check. -/
def closedWindow (s : State) (k cut : ℕ) (ps : List ℕ) (child : ℕ → Bool) : Bool :=
  decide (¬ enough s (k+1) (cut+1) ∧
    ∀ x ∈ Finset.Icc s.low cut, admissibleNext ps s x = true → child x = true)

lemma closedWindow_sound {s k cut ps child}
    (primes : ∀ q ∈ ps, q.Prime) (closed : closedWindow s k cut ps child=true)
    (sound : ∀ x, child x=true → ¬ Feasible k (s.next x)) : ¬ Feasible (k+1) s := by
  intro h
  have checked := of_decide_eq_true closed
  obtain ⟨x,hx,odd,free,pass,den,next⟩ := next_mem_interval h checked.1 ps primes
  have gate : admissibleNext ps s x = true := decide_eq_true ⟨Nat.odd_iff.mp odd,free,pass,den⟩
  exact sound _ (checked.2 _ hx gate) next

def smallPrimes : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47]

lemma smallPrimes_prime : ∀ q ∈ smallPrimes, q.Prime := by decide

end UnitaryComponentSearch

/-
# The odd prime bases of a unitary-perfect Euler product

The factorization setup also appears in the component proofs by @Salofe.
The two-adic valuation calculation follows the
merged proof of Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H2 by Mikko Nyman.
-/

open Finset

namespace OddUnitaryComponents

private lemma two_mem {n : ℕ} (hn : n ≠ 0) (hcard : 2 ≤ n.primeFactors.card)
    (balance : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    2 ∈ n.primeFactors := by
  by_contra h
  have even : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have odd := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two
      (show p ≠ 2 by rintro rfl; exact h hp)
    simpa only [add_comm] using even_iff_two_dvd.mp (odd.pow (n := n.factorization p)).add_one
  have powDiv : 2 ^ n.primeFactors.card ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    simpa using Finset.prod_dvd_prod_of_dvd (fun _ : ℕ => 2)
      (fun p => 1 + p ^ n.factorization p) even
  have double : 2 * 2 ∣ 2 * n := (pow_dvd_pow 2 hcard).trans (balance ▸ powDiv)
  exact h (Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) double, hn⟩)

/-- All variables used by a search over unchosen odd prime bases. -/
structure BaseData (n k : ℕ) (U : Finset ℕ) (e : ℕ → ℕ) (a : ℕ) : Prop where
  card : U.card = k
  exp_pos : 0 < a
  prime_data : ∀ p ∈ U, p.Prime ∧ p ≠ 2 ∧ 0 < e p
  ordinary : n = 2 ^ a * ∏ p ∈ U, p ^ e p
  valuation : a + 1 = ∑ p ∈ U, (p ^ e p + 1).factorization 2
  balance : (2 ^ a + 1) * ∏ p ∈ U, (p ^ e p + 1) =
    2 * (2 ^ a * ∏ p ∈ U, p ^ e p)

lemma bases_of_balance {n k : ℕ} (hn : n ≠ 0) (hk : 0 < k)
    (hc : n.primeFactors.card = k + 1)
    (balance : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    BaseData n k (n.primeFactors.erase 2) n.factorization (n.factorization 2) := by
  classical
  let a := n.factorization 2
  let P := n.primeFactors.erase 2
  let part := fun p : ℕ => p ^ n.factorization p
  have hm : 2 ∈ n.primeFactors := two_mem hn (by omega) balance
  have h2 := Nat.mem_primeFactors.mp hm
  have ha : 0 < a := Nat.prime_two.factorization_pos_of_dvd hn h2.2.1
  have size : P.card = k := by rw [show P = n.primeFactors.erase 2 by rfl, card_erase_of_mem hm, hc]; omega
  have facts {p : ℕ} (hp : p ∈ P) :
      p.Prime ∧ p ≠ 2 ∧ 0 < n.factorization p := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hp
    obtain ⟨pr,dvd,_⟩ := Nat.mem_primeFactors.mp mem
    exact ⟨pr,ne,pr.factorization_pos_of_dvd hn dvd⟩
  have ordinary : 2 ^ a * ∏ p ∈ P, part p = n := by
    exact (mul_prod_erase n.primeFactors part hm).trans (Nat.prod_primeFactors_pow_factorization hn).symm
  have shifted : (2^a+1) * ∏ p ∈ P, (part p+1) = 2*n := by
    simpa only [P,part,a,Nat.add_comm] using
      (mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) hm).trans balance
  have nodvd : ¬ 2 ∣ 2^a+1 := by
    obtain ⟨b,hb⟩ : ∃ b, a = b+1 := ⟨a-1,by omega⟩
    rw [hb,pow_succ]
    omega
  have v := congrArg (fun t : ℕ => t.factorization 2) shifted
  change ((2^a+1) * ∏ p ∈ P, (part p+1)).factorization 2 = (2*n).factorization 2 at v
  rw [Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr (by intros; positivity)),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd nodvd,
    Nat.factorization_prod (by intros; positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide) hn,Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two,zero_add] at v
  refine ⟨size, ha, (fun _ hp => facts hp), ordinary.symm, ?_,
    shifted.trans (congrArg (2 * ·) ordinary.symm)⟩
  change a + 1 = ∑ p ∈ P, (part p + 1).factorization 2
  exact (Nat.add_comm a 1).trans v.symm

end OddUnitaryComponents


namespace UnitaryComponentSearch
open OddUnitaryComponents

def initial : State := ⟨2,1,3,1,0⟩

lemma witness_of_baseData {n k : ℕ}
    (b : BaseData n k (n.primeFactors.erase 2) n.factorization (n.factorization 2)) :
    Witness initial (n.factorization 2) (n.primeFactors.erase 2) n.factorization := by
  let U := n.primeFactors.erase 2
  let e := n.factorization
  have data (p) (hp : p ∈ U) := b.prime_data p hp
  refine ⟨by decide,by decide,b.exp_pos,by decide,
    (fun p hp => (data p hp).1),(fun p hp => (data p hp).2.1),
    (fun p hp => (data p hp).2.2),?_,(fun _ _ => Nat.coprime_one_right _),?_,?_⟩
  · intro p hp
    have pr := (data p hp).1
    have ne := (data p hp).2.1
    have h2 := pr.two_le
    calc
      initial.low ≤ p := by change 3 ≤ p; omega
      _ = p^1 := (pow_one _).symm
      _ ≤ p^(e p) := Nat.pow_le_pow_right pr.pos (data p hp).2.2
  · simpa only [initial,one_mul] using b.balance
  · simpa only [initial,zero_add] using b.valuation

def growCut (s : State) (k : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | fuel+1, r => if enough s k r then growCut s k fuel (2*r) else r

def bisectCut (s : State) (k : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, l, _ => l
  | fuel+1, l, r =>
    if r ≤ l+1 then l else
      let m := (l+r)/2
      if enough s k m then bisectCut s k fuel m r else bisectCut s k fuel l m

/-- This is a proposal only. The row verifier checks the proposed cutoff. -/
def guessCut (s : State) (k : ℕ) : ℕ :=
  let r := growCut s k 80 (s.low+1)
  bisectCut s k 88 s.low r

def closedAtEntry (s : State) (k : ℕ) : Bool :=
  decide (s.num ≤ s.den ∨ ¬ s.used.Coprime s.den ∨ ¬ enough s k s.low)

lemma closedAtEntry_sound {s k} (hk : 0<k) (closed : closedAtEntry s k=true) :
    ¬ Feasible k s := by
  rintro ⟨a,U,e,hc,w⟩
  have nonempty : U.Nonempty := Finset.card_pos.mp (hc ▸ hk)
  rcases of_decide_eq_true closed with impossible | used | floor
  · exact (Nat.not_le_of_lt w.strict_ratio) impossible
  · exact used w.used_coprime
  · exact floor (hc ▸ w.enough nonempty w.lower)


/-- Direct interval search for small subtrees. The width limit conservatively
leaves wider intervals open for the forced-prime verifier. -/
def closeSmall (width : ℕ) : ℕ → State → Bool
  | 0, _ => false
  | 1, s => closedAtEntry s 1 || closedTerminal s
  | k+2, s => closedAtEntry s (k+2) ||
      let cut := guessCut s (k+2)
      decide (cut ≤ s.low+width) && closedWindow s (k+1) cut smallPrimes
        (fun x => closeSmall width (k+1) (s.next x))

lemma closeSmall_sound (width : ℕ) : ∀ k s, closeSmall width k s=true → ¬ Feasible k s
  | 0, _, h => by contradiction
  | 1, s, h => by
      rcases Bool.or_eq_true_iff.mp h with early | terminal
      · exact closedAtEntry_sound (by decide) early
      · exact closedTerminal_sound terminal
  | k+2, s, h => by
      rcases Bool.or_eq_true_iff.mp h with early | recursive
      · exact closedAtEntry_sound (by omega) early
      · exact closedWindow_sound smallPrimes_prime (Bool.and_eq_true_iff.mp recursive).2
          (fun x => closeSmall_sound width (k+1) (s.next x))


def onlyNext (s : State) (k width t : ℕ) : Bool :=
  let cut := guessCut s (k+1)
  decide (¬ enough s (k+1) (cut+1) ∧
    ∀ x ∈ Finset.Icc s.low cut, admissibleNext smallPrimes s x=true → x≠t →
       closeSmall width k (s.next x)=true)

lemma Witness.onlyNext_eq {s a U e k width t} (w : Witness s a U e) (card : U.card=k+1)
    (checked : onlyNext s k width t=true) {p} (hp : p ∈ U)
    (least : ∀ q ∈ U, p^(e p) ≤ q^(e q)) : p^(e p)=t := by
  by_contra ne
  have window := of_decide_eq_true checked
  have upper : p^(e p) ≤ guessCut s (k+1) := by
    by_contra! big
    have excess := w.enough (m := guessCut s (k+1)+1) ⟨p,hp⟩
      (fun q hq => (Nat.succ_le_of_lt big).trans (least q hq))
    rw [card] at excess
    exact window.1 excess
  have next := w.next_of_min hp least
  have gate : admissibleNext smallPrimes s (p^(e p))=true :=
    decide_eq_true ⟨Nat.odd_iff.mp (((w.prime p hp).odd_of_ne_two (w.odd p hp)).pow),
      (w.free p hp).pow_left _,smallTest_pow smallPrimes smallPrimes_prime (w.prime p hp) _,next.used_coprime⟩
  apply closeSmall_sound width k _ (window.2 _ (Finset.mem_Icc.mpr ⟨w.lower p hp,upper⟩) gate ne)
  exact ⟨a,U.erase p,e,by rw [Finset.card_erase_of_mem hp,card]; omega,next⟩

lemma onlyThree : onlyNext initial 8 256 3=true := by decide +kernel

lemma Witness.peel_known {s a U e k width t} (w : Witness s a U e) (card : U.card=k+1)
    (checked : onlyNext s k width t=true) (tp : t.Prime) :
    t ∈ U ∧ e t=1 ∧ Witness (s.next t) a (U.erase t) e := by
  have pos : U.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p,hp,least⟩ := Finset.exists_min_image U (fun p => p^(e p)) pos
  have eq := w.onlyNext_eq card checked hp least
  have divisor : p ∣ t := eq ▸ dvd_pow_self p (w.exponent p hp).ne'
  have peq := (Nat.prime_dvd_prime_iff_eq (w.prime p hp) tp).mp divisor
  subst p
  have next := w.next_of_min hp least
  rw [eq] at next
  have L := congrArg (Nat.log t) (eq.trans (pow_one t).symm)
  exact ⟨hp,by simpa only [Nat.log_pow tp.one_lt] using L,next⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma onlyFive : onlyNext (initial.next 3) 7 4096 5=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma onlySeven : onlyNext ((initial.next 3).next 5) 6 4096 7=true := by decide +kernel

lemma valuations_three_five_seven_of_ten {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (card : n.primeFactors.card=10) :
    n.factorization 3=1 ∧ n.factorization 5=1 ∧ n.factorization 7=1 := by
  have b := OddUnitaryComponents.bases_of_balance (k:=9) hn.2.ne' (by decide) card
    (OddUnitaryComponents.upy_formula n hn)
  have w := witness_of_baseData b
  obtain ⟨m3,v3,w3⟩ := w.peel_known b.card onlyThree Nat.prime_three
  have c3 : ((n.primeFactors.erase 2).erase 3).card=8 := by rw [Finset.card_erase_of_mem m3,b.card]
  obtain ⟨m5,v5,w5⟩ := w3.peel_known c3 onlyFive (by decide)
  have c5 : (((n.primeFactors.erase 2).erase 3).erase 5).card=7 := by rw [Finset.card_erase_of_mem m5,c3]
  obtain ⟨_,v7,_⟩ := w5.peel_known c5 onlySeven (by decide)
  exact ⟨v3,v5,v7⟩

end UnitaryComponentSearch

open Finset
namespace UnitaryComponentSearch
open UnitaryComponentBounds

/-- The displayed odd primes are individually certified divisors of the reduced denominator. -/
def Certified (s : State) (F : Finset ℕ) : Prop :=
  ∀ r ∈ F, r.Prime ∧ r ≠ 2 ∧ r ∣ s.den

instance (s : State) (F : Finset ℕ) : Decidable (Certified s F) := by
  unfold Certified
  infer_instance

lemma Witness.certified_subset {s a U e} (w : Witness s a U e) {F}
    (cert : Certified s F) : F ⊆ U := by
  intro r hr
  obtain ⟨pr, odd, dv⟩ := cert r hr
  exact w.forced (Finset.mem_erase.mpr ⟨odd, Nat.mem_primeFactors.mpr ⟨pr, dv, w.den_pos.ne'⟩⟩)

/-- No other remaining component, including the dyadic component, supplies a factor of `r`. -/
lemma Witness.den_exponent_le {s a U e} (w : Witness s a U e) {r} (hr : r ∈ U) :
    s.den.factorization r ≤ e r := by
  have pr := w.prime r hr
  have dyad : r.Coprime (2^a) :=
    ((Nat.coprime_primes pr Nat.prime_two).mpr (w.odd r hr)).pow_right _
  have other : r.Coprime (∏ q ∈ U.erase r, q^(e q)) := by
    apply Nat.Coprime.prod_right
    intro q hq
    have h := Finset.mem_erase.mp hq
    exact ((Nat.coprime_primes pr (w.prime q h.2)).mpr h.1.symm).pow_right _
  have dvd : r^(s.den.factorization r) ∣ 2^a * ∏ q ∈ U, q^(e q) :=
    (Nat.ordProj_dvd s.den r).trans (w.reduced.dvd_of_dvd_mul_left w.dvd)
  rw [← Finset.mul_prod_erase U (fun q => q^(e q)) hr, Nat.mul_left_comm (2^a) (r^(e r))] at dvd
  exact (Nat.pow_dvd_pow_iff_le_right pr.one_lt).mp
    (((dyad.mul_right other).pow_left _).dvd_of_dvd_mul_right dvd)

lemma Witness.all_forced_candidate {s a U e} (w : Witness s a U e) {F p cut}
    (cert : Certified s F) (full : F.card = U.card) (hp : p ∈ U) (hi : p^(e p) ≤ cut) :
    p^(e p) ∈ powersIn F s.low cut := by
  have eq : F = U := Finset.eq_of_subset_of_card_le (w.certified_subset cert) full.ge
  exact mem_powersIn (eq ▸ hp) (w.prime p hp) (w.exponent p hp) (w.lower p hp) hi

lemma Witness.one_free_candidate {s a U e} (w : Witness s a U e) {F p cut}
    (cert : Certified s F) (one : F.card + 1 = U.card) (hp : p ∈ U) (hi : p^(e p) ≤ cut)
    (bases : List ℕ) (unique : bases.Nodup)
    (values : bases.toFinset = insert 2 (F ∪ s.num.primeFactors)) :
    p^(e p) ∈ powersIn F s.low cut ∨
      (U.erase p = F ∧ p^(e p)+1 ∈ smooth (bases.map fun q => (q, shiftLimit s.num (cut+1) F q)) (cut+1)) := by
  have sub := w.certified_subset cert
  by_cases inside : p ∈ F
  · exact Or.inl (mem_powersIn inside (w.prime p hp) (w.exponent p hp) (w.lower p hp) hi)
  have rest : U.erase p = F := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_erase.mpr ⟨sub, inside⟩)
    rw [Finset.card_erase_of_mem hp]
    omega
  refine Or.inr ⟨rest, ?_⟩
  have dv : p^(e p)+1 ∣ s.num * (2^a * ∏ q ∈ U, q^(e q)) := by
    rw [← w.balance]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem (fun q => q^(e q)+1) hp) _) _
  rw [← Finset.mul_prod_erase U (fun q => q^(e q)) hp, Nat.mul_left_comm (2^a) (p^(e p)), rest] at dv
  exact actual_shift_member (w.den_pos.trans w.strict_ratio).ne' (Nat.succ_le_succ hi)
    (fun q hq => w.prime q (sub hq)) dv bases unique values

/-- A search may certify a subset of the forced primes. The ordinary interval is the fallback
when two or more bases remain free. When one base remains free, enumerate its possible shift. -/
def pivotCandidates (s : State) (k cut : ℕ) (F : Finset ℕ) (bases : List ℕ) : Finset ℕ :=
  if k < F.card then ∅
  else if F.card = k then powersIn F s.low cut
  else if F.card+1 = k then powersIn F s.low cut ∪
    ((smooth (bases.map fun q => (q, shiftLimit s.num (cut+1) F q)) (cut+1)).image
      (fun y => y-1)).filter (fun x => s.low ≤ x)
  else Finset.Icc s.low cut

/-- Coverage holds for any genuine component below the cutoff, in particular for its least one. -/
lemma Witness.mem_pivotCandidates {s a U e} (w : Witness s a U e) {F p cut}
    (cert : Certified s F) (hp : p ∈ U) (hi : p^(e p) ≤ cut) (bases : List ℕ)
    (checked : F.card+1 = U.card → bases.Nodup ∧ bases.toFinset = insert 2 (F ∪ s.num.primeFactors)) :
    p^(e p) ∈ pivotCandidates s U.card cut F bases := by
  have card := Finset.card_le_card (w.certified_subset cert)
  rw [pivotCandidates, if_neg (Nat.not_lt_of_ge card)]
  split
  · rename_i full
    exact w.all_forced_candidate cert full hp hi
  split
  · rename_i one
    obtain ⟨unique, values⟩ := checked one
    rcases w.one_free_candidate cert one hp hi bases unique values with powers | ⟨_,shift⟩
    · exact Finset.mem_union_left _ powers
    · apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_, shift, Nat.add_sub_cancel _ _⟩, w.lower p hp⟩
  · exact Finset.mem_Icc.mpr ⟨w.lower p hp, hi⟩

end UnitaryComponentSearch

open Finset
namespace UnitaryComponentSearch

/-- Supplied exponents need only be certified lower bounds for the denominator valuations. -/
def multiplicityTest (F : Finset ℕ) (v : ℕ → ℕ) (x : ℕ) : Prop :=
  ∀ r ∈ F, r ∣ x → r^(v r) ∣ x

instance (F : Finset ℕ) (v : ℕ → ℕ) (x : ℕ) : Decidable (multiplicityTest F v x) := by
  unfold multiplicityTest
  infer_instance

lemma Witness.satisfiesMultiplicity {s a U e} (w : Witness s a U e) {F v p}
    (cert : Certified s F) (powers : ∀ r ∈ F, r^(v r) ∣ s.den) (hp : p ∈ U) :
    multiplicityTest F v (p^(e p)) := by
  intro r hr dvd
  have pr := (cert r hr).1
  have eq := (Nat.prime_dvd_prime_iff_eq pr (w.prime p hp)).mp (pr.dvd_of_dvd_pow dvd)
  subst r
  have lower := (pr.pow_dvd_iff_le_factorization w.den_pos.ne').mp (powers p hr)
  exact pow_dvd_pow _ (lower.trans (w.den_exponent_le hp))

lemma Witness.mem_pivotWithMultiplicity {s a U e} (w : Witness s a U e) {F v p cut}
    (cert : Certified s F) (powers : ∀ r ∈ F, r^(v r) ∣ s.den) (hp : p ∈ U)
    (hi : p^(e p) ≤ cut) (bases : List ℕ)
    (checked : F.card+1 = U.card → bases.Nodup ∧ bases.toFinset = insert 2 (F ∪ s.num.primeFactors)) :
    p^(e p) ∈ (pivotCandidates s U.card cut F bases).filter (multiplicityTest F v) :=
  Finset.mem_filter.mpr ⟨w.mem_pivotCandidates cert hp hi bases checked,
    w.satisfiesMultiplicity cert powers hp⟩

end UnitaryComponentSearch

open Finset
namespace UnitaryComponentSearch

/-- Check the supplied denominator factors and, when required, the shifted-product bases. -/
def pivotDataOK (s : State) (slots : ℕ) (F : Finset ℕ) (v : ℕ → ℕ) (bases : List ℕ) : Bool :=
  decide (Certified s F ∧ (∀ r ∈ F, r^(v r) ∣ s.den) ∧
    (F.card+1 = slots → bases.Nodup ∧ bases.toFinset = insert 2 (F ∪ s.num.primeFactors)))

/-- A row visits every arithmetically eligible candidate from the forced bases and shifted products. -/
def pivotVisits (C : Finset ℕ) (good child : ℕ → Bool) : Bool :=
  @decide (∀ x ∈ C, good x = true → child x = true)
    (Finset.decidableDforallFinset (s := C) (p := fun x _ => good x = true → child x = true))

lemma pivotVisits_true {C good child} (h : pivotVisits C good child = true) :
    ∀ x ∈ C, good x = true → child x = true :=
  @of_decide_eq_true _ (Finset.decidableDforallFinset (s := C)
    (p := fun x _ => good x = true → child x = true)) h

def closedPivot (s : State) (k cut : ℕ) (ps : List ℕ) (F : Finset ℕ) (v : ℕ → ℕ)
    (bases : List ℕ) (child : ℕ → Bool) : Bool :=
  decide (¬ enough s (k+1) (cut+1)) &&
    pivotVisits ((pivotCandidates s (k+1) cut F bases).filter (multiplicityTest F v))
      (admissibleNext ps s) child

lemma closedPivot_sound {s k cut ps F v bases child}
    (primes : ∀ q ∈ ps, q.Prime) (valid : pivotDataOK s (k+1) F v bases = true)
    (closed : closedPivot s k cut ps F v bases child = true)
    (sound : ∀ x, child x = true → ¬ Feasible k (s.next x)) : ¬ Feasible (k+1) s := by
  intro feasible
  obtain ⟨a,U,e,cu,w⟩ := feasible
  obtain ⟨cert, powers, listOK⟩ := of_decide_eq_true valid
  obtain ⟨windowB, visitB⟩ := Bool.and_eq_true_iff.mp closed
  have window := of_decide_eq_true windowB
  have visit := pivotVisits_true visitB
  have nonempty : U.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p,hp,least⟩ := Finset.exists_min_image U (fun p => p^(e p)) nonempty
  have upper : p^(e p) ≤ cut := by
    by_contra! larger
    exact window (cu ▸ w.enough nonempty (fun q hq => (Nat.succ_le_of_lt larger).trans (least q hq)))
  have listOK' : F.card+1 = U.card → bases.Nodup ∧ bases.toFinset = insert 2 (F ∪ s.num.primeFactors) :=
    fun one => listOK (one.trans cu)
  have candidate := w.mem_pivotWithMultiplicity cert powers hp upper bases listOK'
  rw [cu] at candidate
  have next := w.next_of_min hp least
  have gate : admissibleNext ps s (p^(e p)) = true := decide_eq_true
    ⟨Nat.odd_iff.mp (((w.prime p hp).odd_of_ne_two (w.odd p hp)).pow),
      (w.free p hp).pow_left _, smallTest_pow ps primes (w.prime p hp) _, next.used_coprime⟩
  apply sound _ (visit _ candidate gate)
  refine ⟨a, U.erase p, e, ?_, next⟩
  rw [Finset.card_erase_of_mem hp, cu]
  omega

end UnitaryComponentSearch

open Finset
namespace UnitaryComponentSearch

def denominatorBases (s : State) : Finset ℕ := s.den.primeFactors.erase 2

def shiftedBases (s : State) : List ℕ :=
  ((2 :: (s.den.primeFactorsList ++ s.num.primeFactorsList)).dedup).insertionSort (· ≤ ·)

lemma shiftedBases_data (s : State) : (shiftedBases s).Nodup ∧
    (shiftedBases s).toFinset = insert 2 (denominatorBases s ∪ s.num.primeFactors) := by
  refine ⟨(List.perm_insertionSort (· ≤ ·) _).nodup_iff.mpr (List.nodup_dedup _), ?_⟩
  ext r
  simp only [shiftedBases, List.mem_toFinset, List.mem_insertionSort, List.mem_dedup, List.mem_cons,
    List.mem_append, denominatorBases, Finset.mem_insert, Finset.mem_union, Finset.mem_erase,
    Nat.primeFactors]
  tauto

/-- The executable list is exactly the canonical sorted union from the support lemma. -/
lemma pivotData_auto (s : State) (slots : ℕ) :
    pivotDataOK s slots (denominatorBases s) s.den.factorization (shiftedBases s) = true := by
  apply decide_eq_true
  refine ⟨?_, fun r _ => Nat.ordProj_dvd s.den r, fun _ => shiftedBases_data s⟩
  intro r hr
  obtain ⟨odd, mem⟩ := Finset.mem_erase.mp hr
  exact ⟨Nat.prime_of_mem_primeFactors mem, odd, Nat.dvd_of_mem_primeFactors mem⟩

/-- The executable row uses the exact prime supports and their valuations. -/
def closedAutoPivot (s : State) (k cut : ℕ) (ps : List ℕ) (child : ℕ → Bool) : Bool :=
  closedPivot s k cut ps (denominatorBases s) s.den.factorization (shiftedBases s) child

lemma closedAutoPivot_sound {s k cut ps child}
    (primes : ∀ q ∈ ps, q.Prime) (closed : closedAutoPivot s k cut ps child = true)
    (sound : ∀ x, child x = true → ¬ Feasible k (s.next x)) : ¬ Feasible (k+1) s :=
  closedPivot_sound primes (pivotData_auto s (k+1)) closed sound



def forcedOverflow (s : State) (k : ℕ) : Bool := decide (k < (denominatorBases s).card)

lemma forcedOverflow_sound {s k} (gone : forcedOverflow s k = true) : ¬ Feasible k s := by
  rintro ⟨a,U,e,cu,w⟩
  have sub := Finset.card_le_card w.forced
  have excess : k < (s.den.primeFactors.erase 2).card := of_decide_eq_true gone
  omega

def closeTree : ℕ → State → Bool
  | 0, _ => false
  | 1, s => closedAtEntry s 1 || closedTerminal s
  | k+2, s => closedAtEntry s (k+2) || (forcedOverflow s (k+2) ||
      closedAutoPivot s (k+1) (guessCut s (k+2)) smallPrimes
        (fun x => closeTree (k+1) (s.next x)))

lemma closeTree_sound : ∀ k s, closeTree k s=true → ¬ Feasible k s
  | 0, _, h => by contradiction
  | 1, s, h => by
      rcases Bool.or_eq_true_iff.mp h with early | terminal
      · exact closedAtEntry_sound (by decide) early
      · exact closedTerminal_sound terminal
  | k+2, s, h => by
      rcases Bool.or_eq_true_iff.mp h with early | rest
      · exact closedAtEntry_sound (by omega) early
      rcases Bool.or_eq_true_iff.mp rest with overflow | checked
      · exact forcedOverflow_sound overflow
      · exact closedAutoPivot_sound smallPrimes_prime checked (fun x => closeTree_sound (k+1) (s.next x))


set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma no_fourth_31 : ¬ Feasible 5 ⟨1085,1024,33,3255,11⟩ :=
  closeTree_sound _ _ (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma no_fourth_37 : ¬ Feasible 5 ⟨1295,1216,39,3885,7⟩ :=
  closeTree_sound _ _ (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma no_fourth_43 : ¬ Feasible 5 ⟨1505,1408,45,4515,8⟩ :=
  closeTree_sound _ _ (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma no_fourth_61 : ¬ Feasible 5 ⟨2135,1984,63,6405,7⟩ :=
  closeTree_sound _ _ (by decide +kernel)

end UnitaryComponentSearch

/- The fourth least odd component of a ten-prime unitary-perfect number. -/

open Finset
namespace UnitaryComponentSearch

abbrev firstThreeState : State := ((initial.next 3).next 5).next 7

lemma fourthWindow : closedWindow firstThreeState 5 66 smallPrimes
    (fun x => decide (x ∈ ([13,19,31,37,43,61] : List ℕ)))=true := by decide +kernel

lemma simple_of_prime_component {p t : ℕ} {e : ℕ → ℕ}
    (pp : p.Prime) (tp : t.Prime) (ep : 0<e p) (eq : p^(e p)=t) : e t=1 := by
  have dv : p ∣ t := eq ▸ dvd_pow_self p ep.ne'
  have := (Nat.prime_dvd_prime_iff_eq pp tp).mp dv
  subst p
  have L := congrArg (Nat.log t) (eq.trans (pow_one t).symm)
  simpa only [Nat.log_pow tp.one_lt] using L

lemma fourth_simple {a U e} (w : Witness firstThreeState a U e) (card : U.card=6) :
    e 13=1 ∨ e 19=1 := by
  have pos : U.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p,hp,least⟩ := Finset.exists_min_image U (fun p => p^(e p)) pos
  have checked := of_decide_eq_true fourthWindow
  have top : p^(e p) ≤ 66 := by
    by_contra! big
    have too := w.enough (m:=67) pos (fun q hq => (Nat.succ_le_of_lt big).trans (least q hq))
    rw [card] at too
    exact checked.1 too
  have next := w.next_of_min hp least
  have gate : admissibleNext smallPrimes firstThreeState (p^(e p))=true := decide_eq_true
    ⟨Nat.odd_iff.mp (((w.prime p hp).odd_of_ne_two (w.odd p hp)).pow),(w.free p hp).pow_left _,
      smallTest_pow smallPrimes smallPrimes_prime (w.prime p hp) _,next.used_coprime⟩
  have choices := of_decide_eq_true (checked.2 _ (Finset.mem_Icc.mpr ⟨w.lower p hp,top⟩) gate)
  have child : Feasible 5 (firstThreeState.next (p^(e p))) :=
    ⟨a,U.erase p,e,by rw [Finset.card_erase_of_mem hp,card],next⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at choices
  rcases choices with v | v | v | v | v | v
  · exact Or.inl (simple_of_prime_component (w.prime p hp) (by decide) (w.exponent p hp) v)
  · exact Or.inr (simple_of_prime_component (w.prime p hp) (by decide) (w.exponent p hp) v)
  · rw [v,show firstThreeState.next 31 = ⟨1085,1024,33,3255,11⟩ from by decide +kernel] at child
    exact (no_fourth_31 child).elim
  · rw [v,show firstThreeState.next 37 = ⟨1295,1216,39,3885,7⟩ from by decide +kernel] at child
    exact (no_fourth_37 child).elim
  · rw [v,show firstThreeState.next 43 = ⟨1505,1408,45,4515,8⟩ from by decide +kernel] at child
    exact (no_fourth_43 child).elim
  · rw [v,show firstThreeState.next 61 = ⟨2135,1984,63,6405,7⟩ from by decide +kernel] at child
    exact (no_fourth_61 child).elim

lemma simple_thirteen_or_nineteen_of_ten {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (card : n.primeFactors.card=10) : n.factorization 13=1 ∨ n.factorization 19=1 := by
  have b := OddUnitaryComponents.bases_of_balance (k:=9) hn.2.ne' (by decide) card
    (OddUnitaryComponents.upy_formula n hn)
  have w := witness_of_baseData b
  obtain ⟨m3,_,w3⟩ := w.peel_known b.card onlyThree Nat.prime_three
  have c3 : ((n.primeFactors.erase 2).erase 3).card=8 := by rw [Finset.card_erase_of_mem m3,b.card]
  obtain ⟨m5,_,w5⟩ := w3.peel_known c3 onlyFive (by decide)
  have c5 : (((n.primeFactors.erase 2).erase 3).erase 5).card=7 := by rw [Finset.card_erase_of_mem m5,c3]
  obtain ⟨m7,_,w7⟩ := w5.peel_known c5 onlySeven (by decide)
  exact fourth_simple w7 (by rw [Finset.card_erase_of_mem m7,c5])

end UnitaryComponentSearch

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn ten
  obtain ⟨v3,v5,v7⟩ := UnitaryComponentSearch.valuations_three_five_seven_of_ten hn ten
  exact ⟨v3,v5,v7,UnitaryComponentSearch.simple_thirteen_or_nineteen_of_ten hn ten⟩
