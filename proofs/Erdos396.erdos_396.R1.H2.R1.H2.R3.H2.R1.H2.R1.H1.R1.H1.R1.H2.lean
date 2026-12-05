import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1_H1_R1

/-! The full second factorial moment in @CodeWhale44's reduction #87292.
The exact cofactor count and endpoint bound extend the argument in #113404.
Moving-window Mertens estimates and finite quadrature evaluate the prime-pair
weight. A reduced Dirichlet approximant controls both digit rotations on short
translated intervals. A dyadic count of all exceptional integers and narrow
prime-window estimates remove the resonant, diagonal, product-edge and
square-root bands. The argument gives the integral explicitly. -/

namespace PairMomentBase396
private def quotientEnd (p : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => m/p+1
private def momentPrimes (b : ℕ) : Finset ℕ :=
  (Finset.range b).filter (fun p => Nat.Prime p ∧ 34 < p)
private def momentFaults (m : ℕ) := m.primeFactors.filter
  (fun p => 34 < p ∧ 2*m < p^3 ∧ 2*((m/p)%p) < p)
end PairMomentBase396

namespace DyadicPairMoment396
open PairMomentBase396 Finset

def primePairs (b : ℕ) : Finset (ℕ × ℕ) :=
  ((momentPrimes b).product (momentPrimes b)).filter (fun x => x.1 < x.2)

def pairNumbers (a b p q : ℕ) : Finset ℕ :=
  (Ico a b).filter (fun m => p ∈ momentFaults m ∧ q ∈ momentFaults m)

private theorem prime_of_fault {m p b : ℕ} (hm : m<b) (found : p∈momentFaults m) :
    p∈momentPrimes b := by
  obtain ⟨fp,big,_,_⟩ := Finset.mem_filter.mp found
  obtain ⟨prime,divides,nonzero⟩ := Nat.mem_primeFactors.mp fp
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    ((Nat.le_of_dvd (Nat.pos_of_ne_zero nonzero) divides).trans_lt hm), prime, big⟩

private theorem pair_row {m b : ℕ} (hm : m<b) :
    ((momentFaults m).product (momentFaults m)).filter (fun x => x.1 < x.2) =
      (primePairs b).filter (fun x => x.1 ∈ momentFaults m ∧ x.2 ∈ momentFaults m) := by
  apply Finset.ext
  intro x
  constructor
  · intro found
    obtain ⟨both,order⟩ := Finset.mem_filter.mp found
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp both
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨prime_of_fault hm hp,prime_of_fault hm hq⟩,order⟩,hp,hq⟩
  · intro found
    obtain ⟨pair,hp,hq⟩ := Finset.mem_filter.mp found
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩,(Finset.mem_filter.mp pair).2⟩

theorem second_moment_by_pairs (a b : ℕ) :
    (∑ m ∈ Ico a b, (momentFaults m).card.choose 2) =
      ∑ x ∈ primePairs b, (pairNumbers a b x.1 x.2).card := by
  calc
    _ = ∑ m ∈ Ico a b, ∑ x ∈ primePairs b,
          if x.1 ∈ momentFaults m ∧ x.2 ∈ momentFaults m then 1 else 0 := by
      apply sum_congr rfl
      intro m hm
      calc
        _ = (((momentFaults m).product (momentFaults m)).filter (fun x => x.1 < x.2)).card :=
          (Finset.card_product_filter_lt (s:=momentFaults m)).symm
        _ = _ := by rw [pair_row (mem_Ico.mp hm).2,card_filter]
    _ = ∑ x ∈ primePairs b, ∑ m ∈ Ico a b,
          if x.1 ∈ momentFaults m ∧ x.2 ∈ momentFaults m then 1 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro x _
      rw [pairNumbers, card_filter]

theorem lt_quotientEnd_iff {d r x : ℕ} (hd : 0<d) :
    r<quotientEnd d x ↔ r*d<x := by
  cases x with
  | zero => simp [quotientEnd]
  | succ k =>
    simp only [quotientEnd, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hd]

/-- At fixed primes the interval endpoints and the smaller prime's cubic cutoff
leave a single interval of admissible common cofactors. -/
def cofactorRange (a b p q : ℕ) : Finset ℕ :=
  Ico (quotientEnd (p*q) a) (min (quotientEnd (p*q) b) (quotientEnd (2*q) (p^2)))

def pairCofactors (a b p q : ℕ) : Finset ℕ :=
  (cofactorRange a b p q).filter
    (fun r => 2*((r*q)%p)<p ∧ 2*((r*p)%q)<q)

private theorem mem_cofactorRange {a b p q r : ℕ} (hp : 0<p) (hq : 0<q) :
    r∈cofactorRange a b p q ↔ a≤r*p*q ∧ r*p*q<b ∧ 2*r*q<p^2 := by
  have hpq := Nat.mul_pos hp hq
  have hqq := Nat.mul_pos (show 0<2 by decide) hq
  have lower := not_congr (lt_quotientEnd_iff (r:=r) (x:=a) hpq)
  rw [not_lt,not_lt] at lower
  rw [cofactorRange,mem_Ico,lt_min_iff,lower,lt_quotientEnd_iff hpq,lt_quotientEnd_iff hqq]
  rw [Nat.mul_assoc r p q,show 2*r*q=r*(2*q) by ac_rfl]

private theorem pair_at_cofactor {a b p q r : ℕ} (ha : 0<a)
    (primeP : p.Prime) (primeQ : q.Prime) (big : 34<p) (pq : p<q)
    (found : r∈pairCofactors a b p q) : r*p*q∈pairNumbers a b p q := by
  obtain ⟨interval,digitP,digitQ⟩ := Finset.mem_filter.mp found
  obtain ⟨lo,hi,cube⟩ := (mem_cofactorRange primeP.pos primeQ.pos).mp interval
  have mpos := ha.trans_le lo
  have mP : r*p*q = p*(r*q) := by ac_rfl
  have mQ : r*p*q = q*(r*p) := by ac_rfl
  have twice : 2*(r*p*q) = p*(2*r*q) := by ac_rfl
  have cp : 2*(r*p*q)<p^3 := by
    rw [twice,Nat.pow_succ',Nat.mul_lt_mul_left primeP.pos]
    exact cube
  have cq : 2*(r*p*q)<q^3 := cp.trans (Nat.pow_lt_pow_left pq (by decide))
  apply Finset.mem_filter.mpr
  refine ⟨mem_Ico.mpr ⟨lo,hi⟩, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨primeP, ⟨r*q,mP⟩,Nat.ne_of_gt mpos⟩,big,cp,?_⟩,
    Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨primeQ,⟨r*p,mQ⟩,Nat.ne_of_gt mpos⟩,big.trans pq,cq,?_⟩⟩
  · rwa [mP,Nat.mul_div_cancel_left _ primeP.pos]
  · rwa [mQ,Nat.mul_div_cancel_left _ primeQ.pos]

theorem pair_column {a b p q : ℕ} (ha : 0<a) (primeP : p.Prime) (primeQ : q.Prime)
    (big : 34<p) (pq : p<q) :
    (pairNumbers a b p q).card = (pairCofactors a b p q).card := by
  symm
  apply Finset.card_bij (fun r _ => r*p*q)
  · exact fun _ found => pair_at_cofactor ha primeP primeQ big pq found
  · intro r _ s _ equal
    exact Nat.eq_of_mul_eq_mul_right primeP.pos (Nat.eq_of_mul_eq_mul_right primeQ.pos equal)
  · intro m found
    obtain ⟨interval,hp,hq⟩ := Finset.mem_filter.mp found
    obtain ⟨lo,hi⟩ := mem_Ico.mp interval
    have cop := (Nat.coprime_primes primeP primeQ).mpr (Nat.ne_of_lt pq)
    have divP := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).2.1
    have divQ := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).2.1
    obtain ⟨r,fac⟩ := cop.mul_dvd_of_dvd_of_dvd divP divQ
    have repr : m=r*p*q := by rw [fac]; ac_rfl
    have cube := (Finset.mem_filter.mp hp).2.2.1
    rw [show 2*m=p*(2*r*q) by rw [repr]; ac_rfl,
      Nat.pow_succ',Nat.mul_lt_mul_left primeP.pos] at cube
    refine ⟨r,Finset.mem_filter.mpr ⟨(mem_cofactorRange primeP.pos primeQ.pos).mpr
      ⟨repr ▸ lo,repr ▸ hi,cube⟩,?_,?_⟩,repr.symm⟩
    · have digit := (Finset.mem_filter.mp hp).2.2.2
      rwa [show m=p*(r*q) by rw [repr]; ac_rfl,Nat.mul_div_cancel_left _ primeP.pos] at digit
    · have digit := (Finset.mem_filter.mp hq).2.2.2
      rwa [show m=q*(r*p) by rw [repr]; ac_rfl,Nat.mul_div_cancel_left _ primeQ.pos] at digit

/-- Exact two-dimensional rotation formula for the full factorial moment. -/
theorem second_moment_by_cofactors (a b : ℕ) (ha : 0<a) :
    (∑ m ∈ Ico a b, (momentFaults m).card.choose 2) =
      ∑ x ∈ primePairs b, (pairCofactors a b x.1 x.2).card := by
  rw [second_moment_by_pairs]
  apply sum_congr rfl
  intro x found
  obtain ⟨both,order⟩ := Finset.mem_filter.mp found
  obtain ⟨hp,hq⟩ := Finset.mem_product.mp both
  obtain ⟨_,primeP,big⟩ := Finset.mem_filter.mp hp
  obtain ⟨_,primeQ,_⟩ := Finset.mem_filter.mp hq
  exact pair_column ha primeP primeQ big order

theorem large_prime_automatic {a b p q r : ℕ} (hp : 0<p) (hq : 0<q) (high : 2*b≤q^2)
    (hr : r∈cofactorRange a b p q) : 2*((r*p)%q)<q := by
  obtain ⟨_,bound,_⟩ := (mem_cofactorRange hp hq).mp hr
  have twice := (Nat.mul_lt_mul_left (show 0<2 by decide)).mpr bound
  have prod : (2*(r*p))*q < q*q := by
    rw [Nat.mul_assoc 2 (r*p) q,← Nat.pow_two]
    exact twice.trans_le high
  have small := (Nat.mul_lt_mul_right hq).mp prod
  rw [Nat.mod_eq_of_lt (show r*p<q by omega)]
  exact small

def singleCofactors (a b p q : ℕ) : Finset ℕ :=
  (cofactorRange a b p q).filter (fun r => 2*((r*q)%p)<p)

theorem high_column {a b p q : ℕ} (hp : 0<p) (hq : 0<q) (high : 2*b≤q^2) :
    pairCofactors a b p q = singleCofactors a b p q := by
  apply Finset.ext
  intro r
  constructor
  · intro hit
    obtain ⟨interval,digit,_⟩ := Finset.mem_filter.mp hit
    exact Finset.mem_filter.mpr ⟨interval,digit⟩
  · intro hit
    obtain ⟨interval,digit⟩ := Finset.mem_filter.mp hit
    exact Finset.mem_filter.mpr ⟨interval,digit,large_prime_automatic hp hq high interval⟩

private theorem cofactor_support {a b p q r : ℕ} (ha : 0<a) (hp : 0<p) (hq : 0<q)
    (hr : r ∈ cofactorRange a b p q) : 2*a<p^3 ∧ p*q<b := by
  obtain ⟨lo,hi,cube⟩ := (mem_cofactorRange hp hq).mp hr
  have rp : 0<r := by
    cases r with
    | zero => simp_all
    | succ r => omega
  constructor
  · apply (Nat.mul_le_mul_left 2 lo).trans_lt
    rw [show 2*(r*p*q)=p*(2*r*q) by ac_rfl,Nat.pow_succ',Nat.mul_lt_mul_left hp]
    exact cube
  · rw [Nat.mul_assoc] at hi
    exact (Nat.le_mul_of_pos_left (p*q) rp).trans_lt hi

def supportedPairs (a b : ℕ) : Finset (ℕ × ℕ) :=
  (primePairs b).filter (fun x => 2*a<x.1^3 ∧ x.1*x.2<b)

def lowerPairTotal (a b : ℕ) : ℕ :=
  ∑ x ∈ (supportedPairs a b).filter (fun x => x.2^2<2*b), (pairCofactors a b x.1 x.2).card

def upperPairTotal (a b : ℕ) : ℕ :=
  ∑ x ∈ (supportedPairs a b).filter (fun x => 2*b≤x.2^2), (singleCofactors a b x.1 x.2).card

/-- In the upper square-root band only one rotation survives. Both bands are
restricted to the finite prime-pair support forced by the product and cube. -/
theorem second_moment_bands (a b : ℕ) (ha : 0<a) :
    (∑ m ∈ Ico a b, (momentFaults m).card.choose 2) = lowerPairTotal a b + upperPairTotal a b := by
  rw [second_moment_by_cofactors a b ha]
  have trim : (∑ x ∈ primePairs b, (pairCofactors a b x.1 x.2).card) =
      ∑ x ∈ supportedPairs a b, (pairCofactors a b x.1 x.2).card := by
    rw [supportedPairs,sum_filter]
    apply sum_congr rfl
    intro x hx
    obtain ⟨both,_⟩ := Finset.mem_filter.mp hx
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp both
    split
    · rfl
    · rename_i outside
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hit
      exact outside (cofactor_support ha (mem_filter.mp hp).2.1.pos
        (mem_filter.mp hq).2.1.pos (mem_filter.mp hit).1)
  rw [trim,lowerPairTotal,upperPairTotal,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  obtain ⟨pair,_⟩ := Finset.mem_filter.mp hx
  obtain ⟨both,_⟩ := Finset.mem_filter.mp pair
  obtain ⟨hp,hq⟩ := Finset.mem_product.mp both
  by_cases high : 2*b≤x.2^2
  · simp [high,Nat.not_lt.mpr high,high_column (a:=a) (mem_filter.mp hp).2.1.pos
      (mem_filter.mp hq).2.1.pos high]
  · simp [high,Nat.lt_of_not_ge high]

end DyadicPairMoment396

namespace DyadicPairMoment396
open Finset PairMomentBase396 Filter Real
open scoped Topology

def possibleFirst (a b : ℕ) : Finset ℕ :=
  (momentPrimes b).filter (fun p => 2*a<p^3 ∧ p≤b/p)

private theorem first_of_supported {a b : ℕ} {x : ℕ × ℕ} (hx : x∈supportedPairs a b) :
    x.1∈possibleFirst a b ∧ x.2∈Nat.primesLE (b/x.1) := by
  obtain ⟨pair,cube,prod⟩ := mem_filter.mp hx
  obtain ⟨both,order⟩ := mem_filter.mp pair
  obtain ⟨hp,hq⟩ := mem_product.mp both
  have pp := (mem_filter.mp hp).2.1
  have qp := (mem_filter.mp hq).2.1
  have qsmall : x.2≤b/x.1 := (Nat.le_div_iff_mul_le pp.pos).mpr
    (by rw [Nat.mul_comm]; exact prod.le)
  exact ⟨mem_filter.mpr ⟨hp,cube,order.le.trans qsmall⟩,Nat.mem_primesLE.mpr ⟨qsmall,qp⟩⟩

theorem support_count_by_first (a b : ℕ) :
    (supportedPairs a b).card ≤ ∑ p ∈ possibleFirst a b, (b/p).primeCounting := by
  rw [Finset.card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=possibleFirst a b)
    (fun _ hx => (first_of_supported hx).1)]
  apply sum_le_sum
  intro p _
  rw [← Nat.primesLE_card_eq_primeCounting]
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro x hx
    obtain ⟨mem,eq⟩ := mem_filter.mp hx
    exact eq ▸ (first_of_supported mem).2
  · intro x hx y hy same
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) same

private theorem max_three {a b m : ℕ} (scale : b≤4*a) (hm : 0 < m) (hm' : m≤b) :
    ((possibleFirst a b).filter (fun p=> p∣m)).card ≤ 3 := by
  let F := (possibleFirst a b).filter (fun p=>p∣m)
  by_contra! fail
  have four : 4≤F.card := fail
  have ne : F.Nonempty := card_pos.mp (by omega)
  let q := F.min' ne
  have hq : q∈F := min'_mem F ne
  obtain ⟨first,_⟩ := mem_filter.mp hq
  obtain ⟨prime,cube,_⟩ := mem_filter.mp first
  obtain ⟨_,qp,big⟩ := mem_filter.mp prime
  have sub : F⊆m.primeFactors := by
    intro p hp
    obtain ⟨firstp,dvd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp (mem_filter.mp firstp).1).2.1,
      dvd,Nat.ne_of_gt hm⟩
  have div : (∏ p∈F,p)∣m := (prod_dvd_prod_of_subset F m.primeFactors id sub).trans m.prod_primeFactors_dvd
  have lower : q^F.card ≤ ∏ p∈F,p := by
    simpa using prod_le_prod (f:=fun _ : ℕ => q) (s:=F) (fun _ _=> Nat.zero_le _)
      (fun p hp => min'_le F p hp)
  have fourth := ((Nat.pow_le_pow_right qp.pos four).trans lower).trans (Nat.le_of_dvd hm div)
  have cmp : 2*q^3 ≤ q^4 := by
    calc
      2*q^3 ≤ q*q^3 := Nat.mul_le_mul_right _ (show 2≤q by omega)
      _ = q^4 := Nat.pow_succ'.symm
  omega

/-- Counting multiples by integer instead of by prime bounds the total of the
individual cofactor populations, without a prime reciprocal asymptotic. -/
theorem sum_populations_le {a b : ℕ} (scale : b≤4*a) :
    (∑ p ∈ possibleFirst a b, b/p) ≤ 3*b := by
  calc
    _ = ∑ p ∈ possibleFirst a b, ∑ i ∈ range b, if p∣i+1 then 1 else 0 := by
      apply sum_congr rfl
      intro p _
      rw [← Nat.card_multiples b p,card_filter]
    _ = ∑ i ∈ range b, ∑ p ∈ possibleFirst a b, if p∣i+1 then 1 else 0 := sum_comm
    _ ≤ ∑ _i ∈ range b, 3 := by
      apply sum_le_sum
      intro i hi
      rw [← card_filter]
      exact max_three scale (Nat.zero_lt_succ i) (mem_range.mp hi)
    _ = 3*b := by simp [Nat.mul_comm]

private theorem eventually_small_primeCounting (e : ℝ) (he : 0<e) :
    ∀ᶠ t : ℕ in atTop, ((t.primeCounting : ℕ) : ℝ) ≤ e*t := by
  let C : ℝ := log 4 + 1
  have hnat : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have size := hnat.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1))
  have logsize := (tendsto_log_atTop.comp hnat).eventually (eventually_ge_atTop (C/e))
  filter_upwards [size,logsize,eventually_ge_atTop 2] with t bound far large
  change C/e ≤ log (t:ℝ) at far
  have hlog : 0<log (t:ℝ) := log_pos (by exact_mod_cast (show 1<t by omega))
  have far' : C ≤ e*log (t:ℝ) := by
    simpa [mul_comm] using (div_le_iff₀ he).mp far
  change (⌊(t:ℝ)⌋₊.primeCounting:ℝ) ≤ C*t/log t at bound
  rw [Nat.floor_natCast] at bound
  apply bound.trans
  apply (div_le_iff₀ hlog).mpr
  calc
    C*(t:ℝ) ≤ (e*log t)*t := mul_le_mul_of_nonneg_right far' (by positivity)
    _ = (e*t)*log t := by ring

/-- Endpoint rounding costs at most one unit per supported prime pair. The
number of all such pairs, divided by the dyadic length, tends to zero. -/
theorem support_density_zero :
    Tendsto (fun k : ℕ => ((supportedPairs (2^k-17) (2*2^k)).card:ℝ)/(2:ℝ)^k)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  let d := e/7
  have hd : 0<d := by dsimp [d]; positivity
  obtain ⟨T,hT⟩ := eventually_atTop.mp (eventually_small_primeCounting d hd)
  have hn : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [hn.eventually (eventually_ge_atTop (T^3+34))] with k hk
  change T^3+34≤2^k at hk
  let a := 2^k-17
  let b := 2*2^k
  have scale : b≤4*a := by dsimp [a,b]; omega
  have enough : T^3≤2*a := by dsimp [a]; omega
  have term (p : ℕ) (hp : p∈possibleFirst a b) : ((b/p).primeCounting:ℝ) ≤ d*(b/p:ℕ) := by
    obtain ⟨_,cube,lim⟩ := mem_filter.mp hp
    have large : T≤p := by
      by_contra! small
      have := Nat.pow_le_pow_left small.le 3
      omega
    exact hT _ (large.trans lim)
  have sumBound : ((supportedPairs a b).card:ℝ) ≤ d*(3*b) := by
    calc
      _ ≤ ((∑ p ∈ possibleFirst a b, (b/p).primeCounting : ℕ):ℝ) := by
        exact_mod_cast support_count_by_first a b
      _ = ∑ p ∈ possibleFirst a b, ((b/p).primeCounting : ℝ) := by push_cast; rfl
      _ ≤ ∑ p ∈ possibleFirst a b, d*(b/p:ℕ) := sum_le_sum term
      _ = d*↑(∑ p ∈ possibleFirst a b,b/p : ℕ) := by push_cast; exact (mul_sum ..).symm
      _ ≤ d*(3*b) := mul_le_mul_of_nonneg_left (by exact_mod_cast sum_populations_le scale) hd.le
  have hnpos : 0<(2:ℝ)^k := by positivity
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ hnpos).mpr
  change ((supportedPairs a b).card:ℝ) < e*2^k
  apply sumBound.trans_lt
  dsimp [d,b]
  push_cast
  nlinarith

end DyadicPairMoment396

namespace DyadicPairMoment396
open Finset PairMomentBase396 Filter
open scoped Topology

private theorem quotient_error {d : ℕ} (hd : 0<d) (x : ℕ) :
    (x:ℝ)/d ≤ quotientEnd d x ∧ (quotientEnd d x:ℝ) ≤ x/d+1 := by
  have rates : x≤quotientEnd d x*d ∧ quotientEnd d x*d≤x+d := by
    cases x with
    | zero => simp [quotientEnd]
    | succ x =>
      change x+1≤(x/d+1)*d ∧ (x/d+1)*d≤x+1+d
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (x/d) d]
      have := Nat.div_add_mod x d
      have := Nat.mod_lt x hd
      omega
  have pos : (0:ℝ)<d := by exact_mod_cast hd
  constructor
  · exact (div_le_iff₀ pos).mpr (by exact_mod_cast rates.1)
  · apply (mul_le_mul_iff_of_pos_right pos).mp
    rw [add_mul,one_mul,div_mul_cancel₀ _ pos.ne']
    exact_mod_cast rates.2

/-- Real interval length before rounding the two endpoints to integers. -/
noncomputable def continuousLength (a b p q : ℕ) : ℝ :=
  max 0 (min ((b:ℝ)/(p*q:ℕ)) ((p^2:ℕ)/(2*q:ℕ)) - (a:ℝ)/(p*q:ℕ))

theorem length_error {a b p q : ℕ} (hp : 0<p) (hq : 0<q) :
    |((cofactorRange a b p q).card:ℝ)-continuousLength a b p q|≤1 := by
  let d := p*q
  let e := 2*q
  let L := quotientEnd d a
  let U := min (quotientEnd d b) (quotientEnd e (p^2))
  let l : ℝ := (a:ℝ)/d
  let u : ℝ := min ((b:ℝ)/d) ((p^2:ℕ)/e)
  have hd := Nat.mul_pos hp hq
  have he := Nat.mul_pos (show 0<2 by decide) hq
  obtain ⟨ll,lu⟩ := quotient_error hd a
  obtain ⟨ba,bb⟩ := quotient_error hd b
  obtain ⟨pa,pb⟩ := quotient_error he (p^2)
  change l≤(L:ℝ) at ll
  change (L:ℝ)≤l+1 at lu
  have ul : u≤(U:ℝ) := by
    dsimp [U,u]
    exact_mod_cast min_le_min ba pa
  have uu : (U:ℝ)≤u+1 := by
    dsimp [U,u]
    rw [Nat.cast_min,←min_add_add_right]
    exact min_le_min bb pb
  rw [cofactorRange,Nat.card_Ico]
  change |((U-L:ℕ):ℝ)-max 0 (u-l)|≤1
  rw [abs_le]
  by_cases valid : L≤U
  · rw [Nat.cast_sub valid]
    have vle : (L:ℝ)≤U := by exact_mod_cast valid
    by_cases order : 0≤u-l
    · rw [max_eq_right order]
      constructor <;> linarith
    · rw [max_eq_left (by linarith : u-l≤0)]
      constructor <;> linarith
  · rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]
    have vle : (U:ℝ)≤L := by exact_mod_cast (show U≤L by omega)
    by_cases order : 0≤u-l
    · rw [max_eq_right order]
      constructor <;> linarith
    · rw [max_eq_left (by linarith : u-l≤0)]
      norm_num

noncomputable def localWeight (b q : ℕ) : ℝ := if q^2<2*b then 1/4 else 1/2

noncomputable def latticeWeight (a b : ℕ) : ℝ :=
  ∑ x ∈ supportedPairs a b, localWeight b x.2 * (cofactorRange a b x.1 x.2).card

noncomputable def primeWeight (a b : ℕ) : ℝ :=
  ∑ x ∈ supportedPairs a b, localWeight b x.2 * continuousLength a b x.1 x.2

theorem total_length_error (a b : ℕ) :
    |latticeWeight a b - primeWeight a b| ≤ (supportedPairs a b).card := by
  rw [latticeWeight,primeWeight,←sum_sub_distrib]
  calc
    _ ≤ ∑ x ∈ supportedPairs a b, |localWeight b x.2*(cofactorRange a b x.1 x.2).card -
          localWeight b x.2*continuousLength a b x.1 x.2| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _x ∈ supportedPairs a b, (1:ℝ) := by
      apply sum_le_sum
      intro x hx
      obtain ⟨pair,_⟩ := mem_filter.mp hx
      obtain ⟨both,_⟩ := mem_filter.mp pair
      obtain ⟨hp,hq⟩ := mem_product.mp both
      have err := length_error (a:=a) (b:=b) (mem_filter.mp hp).2.1.pos (mem_filter.mp hq).2.1.pos
      rw [←mul_sub,abs_mul]
      have bounds : 0≤localWeight b x.2 ∧ localWeight b x.2≤1 := by
        unfold localWeight
        split <;> norm_num
      rw [abs_of_nonneg bounds.1]
      exact (mul_le_mul_of_nonneg_left err bounds.1).trans (by simpa using bounds.2)
    _ = _ := by simp

theorem weight_error_density_zero :
    Tendsto (fun k : ℕ => (latticeWeight (2^k-17) (2*2^k) -
      primeWeight (2^k-17) (2*2^k))/(2:ℝ)^k) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  filter_upwards [(Metric.tendsto_nhds.mp support_density_zero) e he] with k bound
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (by positivity : 0<(2:ℝ)^k)]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at bound
  exact ((div_le_div_iff_of_pos_right (by positivity : 0<(2:ℝ)^k)).mpr
    (total_length_error _ _)).trans_lt bound

end DyadicPairMoment396

namespace DyadicPairMertens396
open Finset Real ArithmeticFunction

noncomputable def mangoldtHarmonic (n : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 n, vonMangoldt d/(d:ℝ)

private theorem log_sum (n : ℕ) :
    (∑ i ∈ range n, Real.log (i+1:ℕ))= Real.log n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.factorial_succ,Nat.cast_mul,Real.log_mul]
    · exact add_comm ..
    · positivity
    · positivity

theorem sum_floor_mangoldt (n : ℕ) :
    (∑ d ∈ Ioc 0 n, vonMangoldt d * (n/d:ℕ))=Real.log n.factorial := by
  calc
    _ = ∑ d ∈ Ioc 0 n, ∑ i ∈ range n, if d∣i+1 then vonMangoldt d else 0 := by
      apply sum_congr rfl
      intro d _
      rw [←sum_filter]
      simp [Nat.card_multiples,nsmul_eq_mul,mul_comm]
    _ = ∑ i ∈ range n, ∑ d ∈ Ioc 0 n, if d∣i+1 then vonMangoldt d else 0 := sum_comm
    _ = ∑ i ∈ range n, Real.log (i+1:ℕ) := by
      apply sum_congr rfl
      intro i hi
      rw [←sum_filter,←vonMangoldt_sum]
      congr 1
      apply Finset.ext
      intro d
      constructor
      · intro hit
        exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hit).2,by omega⟩
      · intro hit
        have div := (Nat.mem_divisors.mp hit).1
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos div (by omega),
          (Nat.le_of_dvd (by omega) div).trans (mem_range.mp hi)⟩,div⟩
    _ = _ := log_sum n

private theorem floor_bounds (n d : ℕ) (hd : 0<d) :
    ((n/d:ℕ):ℝ) ≤ (n:ℝ)/d ∧ (n:ℝ)/d ≤ ((n/d:ℕ):ℝ)+1 := by
  have pos : (0:ℝ)<d := by exact_mod_cast hd
  constructor
  · apply (le_div_iff₀ pos).mpr
    exact_mod_cast Nat.div_mul_le_self n d
  · apply (div_le_iff₀ pos).mpr
    have bound : n≤(n/d+1)*d := by
      have := Nat.div_add_mod n d
      have := Nat.mod_lt n hd
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (n/d) d]
      omega
    exact_mod_cast bound

private theorem scaled_between (n : ℕ) :
    Real.log n.factorial ≤ n*mangoldtHarmonic n ∧
      n*mangoldtHarmonic n ≤ Real.log n.factorial + Chebyshev.psi n := by
  have rewrite_sum : (n:ℝ)*mangoldtHarmonic n =
      ∑ d ∈ Ioc 0 n, vonMangoldt d*((n:ℝ)/d) := by
    rw [mangoldtHarmonic,mul_sum]
    apply sum_congr rfl
    intro d _
    ring
  rw [rewrite_sum,←sum_floor_mangoldt,Chebyshev.psi,Nat.floor_natCast,←sum_add_distrib]
  constructor
  · apply sum_le_sum
    intro d hd
    exact mul_le_mul_of_nonneg_left (floor_bounds n d (mem_Ioc.mp hd).1).1 vonMangoldt_nonneg
  · apply sum_le_sum
    intro d hd
    have b := mul_le_mul_of_nonneg_left (floor_bounds n d (mem_Ioc.mp hd).1).2
      (vonMangoldt_nonneg (n:=d))
    simpa [mul_add] using b

/-- The harmonic von Mangoldt sum differs from log n by an absolute constant.
This is the weighted form needed for moving-window Mertens estimates. -/
theorem harmonic_log_bounds (n : ℕ) (hn : 0<n) :
    Real.log n-1 ≤ mangoldtHarmonic n ∧
      mangoldtHarmonic n ≤ Real.log n+(Real.log 4+4) := by
  have pos : (0:ℝ)<n := by exact_mod_cast hn
  have ln : 0≤Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have lp : 0≤Real.log (2*Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
  have stir := Stirling.le_log_factorial_stirling (Nat.ne_of_gt hn)
  have lower : (n:ℝ)*Real.log n-n≤Real.log n.factorial := by linarith
  have upper : Real.log n.factorial ≤ (n:ℝ)*Real.log n := by
    rw [←log_sum]
    calc
      _ ≤ ∑ _i ∈ range n, Real.log n := by
        apply sum_le_sum
        intro i hi
        exact Real.log_le_log (by positivity) (by exact_mod_cast (mem_range.mp hi))
      _ = _ := by simp
  obtain ⟨lo,hi⟩ := scaled_between n
  have psi := Chebyshev.psi_le_const_mul_self (show (0:ℝ)≤n by positivity)
  constructor
  · apply (mul_le_mul_iff_of_pos_left pos).mp
    calc
      (n:ℝ)*(Real.log n-1) = n*Real.log n-n := by ring
      _ ≤ _ := lower.trans lo
  · apply (mul_le_mul_iff_of_pos_left pos).mp
    calc
      _ ≤ _ := hi
      _ ≤ (n:ℝ)*Real.log n + (Real.log 4+4)*n := add_le_add upper psi
      _ = (n:ℝ)*(Real.log n+(Real.log 4+4)) := by ring

noncomputable def primeLogWindow (a b : ℕ) : ℝ :=
  ∑ p ∈ (Ioc a b).filter Nat.Prime, Real.log p/(p:ℝ)

private theorem weighted_split (a b : ℕ) (hab : a≤b) :
    mangoldtHarmonic b - mangoldtHarmonic a =
      primeLogWindow a b + ∑ n ∈ (Ioc a b).filter (fun n => ¬n.Prime), vonMangoldt n/(n:ℝ) := by
  have split : mangoldtHarmonic a + (∑ d ∈ Ioc a b, vonMangoldt d/(d:ℝ)) =
      mangoldtHarmonic b := by
    rw [mangoldtHarmonic,mangoldtHarmonic,←sum_union (Ioc_disjoint_Ioc_of_le (le_refl a)),
      Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) hab]
  rw [←split,add_sub_cancel_left]
  unfold primeLogWindow
  have prime : (∑ p ∈ (Ioc a b).filter Nat.Prime, Real.log p/(p:ℝ)) =
      ∑ p ∈ (Ioc a b).filter Nat.Prime, vonMangoldt p/(p:ℝ) := by
    apply sum_congr rfl
    intro p hp
    rw [vonMangoldt_apply_prime (mem_filter.mp hp).2]
  rw [prime,sum_filter_add_sum_filter_not]

/-- Weighted Mertens interval estimate using only Chebyshev's elementary
square-root bound for the prime-power remainder. The constant is uniform in
both endpoints while the upper endpoint stays below the square of the lower. -/
theorem prime_log_window_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ a b : ℕ, 0<a → a≤b → b≤a^2 →
      |primeLogWindow a b-(Real.log b-Real.log a)|≤C := by
  obtain ⟨c,hc⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let K := max 0 c
  have Kpos : 0≤K := le_max_left _ _
  have logpos : 0≤Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨K+Real.log 4+5,by linarith,?_⟩
  intro a b ha hab hsq
  let F := (Ioc a b).filter (fun n => ¬n.Prime)
  let G := (Ioc 0 b).filter (fun n => ¬n.Prime)
  have pos : 0<(a:ℝ) := by exact_mod_cast ha
  have sub : F⊆G := by
    intro n hn
    have h := mem_filter.mp hn
    exact mem_filter.mpr ⟨Ioc_subset_Ioc_left (Nat.zero_le _) h.1,h.2⟩
  have hb : Real.sqrt (b:ℝ) ≤ a := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨pos.le,by exact_mod_cast hsq⟩
  have bound : ∑ n ∈ F, vonMangoldt n/(n:ℝ) ≤ K := by
    calc
      _ ≤ ∑ n ∈ F, vonMangoldt n/(a:ℝ) := by
        apply sum_le_sum
        intro n hn
        have more := (mem_Ioc.mp (mem_filter.mp hn).1).1
        exact div_le_div_of_nonneg_left vonMangoldt_nonneg pos (by exact_mod_cast more.le)
      _ ≤ ∑ n ∈ G, vonMangoldt n/(a:ℝ) :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => div_nonneg vonMangoldt_nonneg pos.le)
      _ = (Chebyshev.psi b-Chebyshev.theta b)/(a:ℝ) := by
        rw [←Finset.sum_div,Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast]
      _ ≤ (K*a)/(a:ℝ) := by
        apply (div_le_div_iff_of_pos_right pos).mpr
        calc
          _ ≤ c*Real.sqrt b := hc b
          _ ≤ K*Real.sqrt b := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_left hb Kpos
      _ = _ := mul_div_cancel_right₀ _ pos.ne'
  have nonneg : 0≤∑ n ∈ F, vonMangoldt n/(n:ℝ) :=
    sum_nonneg (fun _ _ => div_nonneg vonMangoldt_nonneg (by positivity))
  have eq := weighted_split a b hab
  change mangoldtHarmonic b - mangoldtHarmonic a =
    primeLogWindow a b + ∑ n ∈ F, vonMangoldt n/(n:ℝ) at eq
  obtain ⟨loa,hia⟩ := harmonic_log_bounds a ha
  obtain ⟨lob,hib⟩ := harmonic_log_bounds b (ha.trans_le hab)
  rw [abs_le]
  constructor <;> linarith

end DyadicPairMertens396

namespace DyadicPairMertens396
open Finset Real

private theorem telescope (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (f (i+1)-f i)) = f n-f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; ring

private theorem abel_identity (E w : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (E (i+1)-E i)*w (i+1)) =
      E n*w n-E 0*w 0+∑ i ∈ range n, E i*(w i-w (i+1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,sum_range_succ]; ring

private theorem abel_bound (E w : ℕ → ℝ) (n : ℕ) (C : ℝ) (e0 : E 0=0)
    (bounded : ∀ i≤n, |E i|≤C) (positive : ∀ i, 0≤w i)
    (decreases : ∀ i, w (i+1)≤w i) :
    |∑ i ∈ range n, (E (i+1)-E i)*w (i+1)| ≤ C*w 0 := by
  rw [abel_identity,e0,zero_mul,sub_zero]
  have second : |∑ i ∈ range n, E i*(w i-w (i+1))|≤C*(w 0-w n) := by
    calc
      _ ≤ ∑ i ∈ range n, |E i*(w i-w (i+1))| := abs_sum_le_sum_abs ..
      _ ≤ ∑ i ∈ range n, C*(w i-w (i+1)) := by
        apply sum_le_sum
        intro i hi
        rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (decreases i))]
        exact mul_le_mul_of_nonneg_right (bounded i (mem_range.mp hi).le) (sub_nonneg.mpr (decreases i))
      _ = _ := by
        have tel := telescope (fun i => -w i) n
        simp only [neg_sub_neg] at tel
        rw [←mul_sum,tel]
  calc
    _ ≤ |E n*w n| + |∑ i ∈ range n,E i*(w i-w (i+1))| := abs_add_le ..
    _ ≤ C*w n + C*(w 0-w n) := by
      rw [abs_mul,abs_of_nonneg (positive n)]
      exact add_le_add (mul_le_mul_of_nonneg_right (bounded n le_rfl) (positive n)) second
    _ = _ := by ring

noncomputable def primeRecipWindow (a b : ℕ) : ℝ :=
  ∑ p ∈ (Ioc a b).filter Nat.Prime, (p:ℝ)⁻¹

private theorem window_step {a x : ℕ} (h : a≤x) (f : ℕ → ℝ) :
    (∑ p ∈ (Ioc a (x+1)).filter Nat.Prime, f p) =
      (∑ p ∈ (Ioc a x).filter Nat.Prime, f p) + if (x+1).Prime then f (x+1) else 0 := by
  have split := Ioc_union_Ioc_eq_Ioc h (Nat.le_succ x)
  rw [←split,filter_union,sum_union, Nat.Ioc_succ_singleton]
  · by_cases prime : (x+1).Prime <;> simp [sum_filter,prime]
  · apply Disjoint.mono (filter_subset ..) (filter_subset ..)
    exact Ioc_disjoint_Ioc_of_le le_rfl

private theorem log_step {y z : ℝ} (hy : 0<y) (hz : 0<z) :
    (z-y)*z⁻¹ ≤ Real.log z-Real.log y ∧
      Real.log z-Real.log y ≤ (z-y)*y⁻¹ := by
  have h := Real.log_le_sub_one_of_pos (div_pos hz hy)
  have l := Real.one_sub_inv_le_log_of_pos (div_pos hz hy)
  rw [Real.log_div hz.ne' hy.ne'] at h l
  constructor
  · calc
      _ = 1-(z/y)⁻¹ := by field_simp
      _ ≤ _ := l
  · calc
      _ ≤ _ := h
      _ = _ := by field_simp

/-- A discrete Abel estimate on the integer log grid. It converts the
uniformly bounded weighted Mertens error into a reciprocal-prime estimate
with an explicit vanishing factor 1/log a. -/
theorem reciprocal_window_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ a b : ℕ, 1<a → a≤b → b≤a^2 →
      |primeRecipWindow a b-(Real.log (Real.log b)-Real.log (Real.log a))|≤C/Real.log a := by
  obtain ⟨C,hC,uniform⟩ := prime_log_window_bound
  refine ⟨C+Real.log 2,by linarith [Real.log_nonneg (by norm_num : (1:ℝ)≤2)],?_⟩
  intro a b ha hab hsq
  let n := b-a
  let y (i : ℕ) := Real.log (a+i:ℕ)
  let w (i : ℕ) := (y i)⁻¹
  let E (i : ℕ) := primeLogWindow a (a+i)-(y i-y 0)
  let A (i : ℕ) := primeRecipWindow a (a+i)
  let L (i : ℕ) := Real.log (y i)
  have endpt : a+n=b := by dsimp [n]; omega
  have ypos (i : ℕ) : 0<y i := Real.log_pos (by exact_mod_cast (show 1<a+i by omega))
  have increasing (i : ℕ) : y i≤y (i+1) :=
    Real.log_le_log (by exact_mod_cast (show 0<a+i by omega)) (by exact_mod_cast (show a+i≤a+(i+1) by omega))
  have decreasing (i : ℕ) : w (i+1)≤w i := inv_anti₀ (ypos i) (increasing i)
  have ydiff (i : ℕ) : y (i+1)-y i≤Real.log 2 := by
    have lower : (0:ℝ)<(a+i:ℕ) := by exact_mod_cast (show 0<a+i by omega)
    have cmp : (a+(i+1):ℕ)≤2*(a+i) := by omega
    have bound : ((a+(i+1):ℕ):ℝ)≤2*(a+i:ℕ) := by exact_mod_cast cmp
    have logbound := Real.log_le_log (by positivity) bound
    rw [Real.log_mul (by norm_num) lower.ne'] at logbound
    change Real.log (a+(i+1):ℕ)-Real.log (a+i:ℕ)≤Real.log 2
    linarith
  have Ezero : E 0 = 0 := by simp [E,primeLogWindow]
  have Ebound (i : ℕ) (hi : i≤n) : |E i|≤C := by
    simpa [E,y] using uniform a (a+i) (by omega) (by omega) (by omega)
  have abel := abel_bound E w n C Ezero Ebound (fun i => (inv_pos.mpr (ypos i)).le) decreasing
  have relation (i : ℕ) : A (i+1)-A i =
      (E (i+1)-E i)*w (i+1)+(y (i+1)-y i)*w (i+1) := by
    have w1 := window_step (a:=a) (x:=a+i) (by omega) (fun d => Real.log d/(d:ℝ))
    have w2 := window_step (a:=a) (x:=a+i) (by omega) (fun d => (d:ℝ)⁻¹)
    change primeLogWindow a (a+i+1) = primeLogWindow a (a+i) + _ at w1
    change primeRecipWindow a (a+i+1) = primeRecipWindow a (a+i) + _ at w2
    change primeRecipWindow a (a+i+1)-primeRecipWindow a (a+i) = _
    rw [w2]
    dsimp only [E]
    rw [show a+(i+1)=a+i+1 by omega,w1]
    by_cases prime : (a+i+1).Prime
    · rw [if_pos prime,if_pos prime]
      have nz := (ypos (i+1)).ne'
      change _ = (_+y (i+1)/(_ : ℝ)-_-_)* (y (i+1))⁻¹+_* (y (i+1))⁻¹
      field_simp
      ring
    · rw [if_neg prime,if_neg prime]
      ring
  let W := ∑ i ∈ range n, (y (i+1)-y i)*w (i+1)
  have actual : A n-A 0 = (∑ i ∈ range n, (E (i+1)-E i)*w (i+1))+W := by
    rw [←telescope A n,←sum_add_distrib]
    exact sum_congr rfl (fun i _ => relation i)
  have gap (i : ℕ) : 0≤L (i+1)-L i-(y (i+1)-y i)*w (i+1) ∧
      L (i+1)-L i-(y (i+1)-y i)*w (i+1) ≤ Real.log 2*(w i-w (i+1)) := by
    obtain ⟨lo,hi⟩ := log_step (ypos i) (ypos (i+1))
    change (y (i+1)-y i)*w (i+1) ≤ L (i+1)-L i at lo
    change L (i+1)-L i≤(y (i+1)-y i)*w i at hi
    refine ⟨sub_nonneg.mpr lo,?_⟩
    calc
      _ ≤ (y (i+1)-y i)*(w i-w (i+1)) := by linarith only [hi]
      _ ≤ _ := mul_le_mul_of_nonneg_right (ydiff i) (sub_nonneg.mpr (decreasing i))
  have err0 : 0≤L n-L 0-W := by
    dsimp only [W]
    rw [←telescope L n,←sum_sub_distrib]
    exact sum_nonneg (fun i _ => (gap i).1)
  have err1 : L n-L 0-W≤Real.log 2*w 0 := by
    dsimp only [W]
    rw [←telescope L n,←sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ range n, Real.log 2*(w i-w (i+1)) :=
        sum_le_sum (fun i _ => (gap i).2)
      _ = Real.log 2*(w 0-w n) := by
        have tel := telescope (fun i => -w i) n
        simp only [neg_sub_neg] at tel
        rw [←mul_sum,tel]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [(inv_pos.mpr (ypos n)).le] :
        w 0-w n≤w 0) (Real.log_nonneg (by norm_num))
  have A0 : A 0=0 := by simp [A,primeRecipWindow]
  have wanted : |A n-(L n-L 0)| ≤ (C+Real.log 2)*w 0 := by
    rw [abs_le] at abel ⊢
    rw [A0,sub_zero] at actual
    constructor <;> linarith [mul_nonneg (Real.log_nonneg (by norm_num : (1:ℝ)≤2)) (inv_pos.mpr (ypos 0)).le]
  simpa only [A,L,w,y,endpt,Nat.add_zero,div_eq_mul_inv] using wanted

end DyadicPairMertens396

namespace DyadicPairWindows396
open Filter Real DyadicPairMertens396
open scoped Topology

private theorem log_poly_ratio (c j : ℕ) (hc : 0<c) :
    Tendsto (fun r : ℕ => Real.log (c*r^j:ℕ)/Real.log r) atTop (𝓝 (j:ℝ)) := by
  have loggrow := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have small : Tendsto (fun r : ℕ => Real.log c/Real.log r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop loggrow
  apply (show Tendsto (fun r : ℕ => Real.log c/Real.log r+j) atTop (𝓝 (j:ℝ))
    by simpa using small.add (tendsto_const_nhds (x:=(j:ℝ)))).congr'
  filter_upwards [eventually_ge_atTop 2] with r hr
  have rpos : 0<(r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have cpos : 0<(c:ℝ) := by exact_mod_cast hc
  have lr : Real.log r≠0 := (Real.log_pos (by exact_mod_cast (show 1<r by omega))).ne'
  rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul cpos.ne' (pow_pos rpos _).ne',Real.log_pow,add_div]
  field_simp

theorem poly_window (c d u v : ℕ) (hc : 0<c) (hd : 0<d) (hu : 0<u) (hv : 0<v)
    (bounds : ∀ᶠ r : ℕ in atTop, c*r^u≤d*r^v ∧ d*r^v≤(c*r^u)^2) :
    Tendsto (fun r : ℕ => primeRecipWindow (c*r^u) (d*r^v)) atTop
      (𝓝 (Real.log ((v:ℝ)/u))) := by
  let A (r : ℕ) := c*r^u
  let B (r : ℕ) := d*r^v
  have a_grow : Tendsto A atTop atTop := by
    apply tendsto_atTop.mpr
    intro t
    filter_upwards [eventually_ge_atTop (max t 1)] with r hr
    have rr : 0<r := by omega
    calc
      _ ≤ r := by omega
      _ ≤ r^u := by simpa using Nat.pow_le_pow_right rr (show 1≤u by omega)
      _ ≤ A r := Nat.le_mul_of_pos_left _ hc
  have lga := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp a_grow)
  have ratio0 := (log_poly_ratio d v hd).div (log_poly_ratio c u hc)
    (show (u:ℝ)≠0 by exact_mod_cast hu.ne')
  have ratio : Tendsto (fun r : ℕ => Real.log (B r)/Real.log (A r)) atTop (𝓝 ((v:ℝ)/u)) := by
    apply ratio0.congr'
    filter_upwards [eventually_ge_atTop 2] with r hr
    have nz : Real.log r≠0 := (Real.log_pos (by exact_mod_cast (show 1<r by omega))).ne'
    change (_ / Real.log r)/(_/Real.log r)=_
    field_simp
    rfl
  have val : (v:ℝ)/u≠0 := div_ne_zero (by exact_mod_cast hv.ne') (by exact_mod_cast hu.ne')
  have main : Tendsto (fun r : ℕ => Real.log (Real.log (B r))-Real.log (Real.log (A r))) atTop
      (𝓝 (Real.log ((v:ℝ)/u))) := by
    apply (ratio.log val).congr'
    filter_upwards [a_grow.eventually (eventually_ge_atTop 2),bounds] with r ha h
    change A r≤B r ∧ _ at h
    exact Real.log_div (Real.log_pos (by exact_mod_cast (show 1<B r by omega))).ne'
      (Real.log_pos (by exact_mod_cast (show 1<A r by omega))).ne'
  obtain ⟨C,_,hC⟩ := reciprocal_window_bound
  have small : Tendsto (fun r : ℕ => C/Real.log (A r)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop lga
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using main.sub small) (by simpa only [add_zero] using main.add small)
  all_goals
    filter_upwards [a_grow.eventually (eventually_ge_atTop 2),bounds] with r ha h
    obtain ⟨lo,hi⟩ := abs_le.mp (hC (A r) (B r) (by omega) h.1 h.2)
    linarith

theorem medium_windows :
    Tendsto (fun r : ℕ => primeRecipWindow (8*r^2) (r^3)) atTop (𝓝 (Real.log (3/2))) ∧
    Tendsto (fun r : ℕ => primeRecipWindow (r^2) (8*r^2)) atTop (𝓝 0) ∧
    Tendsto (fun r : ℕ => primeRecipWindow (r^3) (16*r^3)) atTop (𝓝 0) := by
  constructor
  · have h := poly_window 8 1 2 3 (by decide) (by decide) (by decide) (by decide) (by
      filter_upwards [eventually_ge_atTop 16] with r hr
      constructor
      · calc
          8*r^2 ≤ r*r^2 := Nat.mul_le_mul_right _ (show 8≤r by omega)
          _ = 1*r^3 := by ring
      · simp only [one_mul]
        calc
          r^3 ≤ r^4 := Nat.pow_le_pow_right (by omega) (by decide)
          _ ≤ _ := by nlinarith [Nat.zero_le (r^4)])
    simpa using h
  constructor
  · have h := poly_window 1 8 2 2 (by decide) (by decide) (by decide) (by decide) (by
      filter_upwards [eventually_ge_atTop 16] with r hr
      simp only [one_mul]
      constructor
      · omega
      · have big : 8≤r^2 := by nlinarith
        calc
          8*r^2 ≤ r^2*r^2 := Nat.mul_le_mul_right _ big
          _ = (r^2)^2 := by ring)
    simpa using h
  · have h := poly_window 1 16 3 3 (by decide) (by decide) (by decide) (by decide) (by
      filter_upwards [eventually_ge_atTop 16] with r hr
      simp only [one_mul]
      constructor
      · omega
      · have big : 16≤r^3 := hr.trans (by simpa using Nat.pow_le_pow_right (show 0<r by omega) (show 1≤3 by decide))
        simpa [pow_two] using Nat.mul_le_mul_right (r^3) big)
    simpa using h

end DyadicPairWindows396

namespace PairPrimeMeasure396
open Finset Real Filter DyadicPairMertens396
open scoped Topology

/-- Mertens' interval estimate with a real upper endpoint. The constant is
uniform when the upper endpoint varies continuously. -/
theorem reciprocal_real_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ a : ℕ, ∀ z : ℝ, 1<a → (a:ℝ)≤z → z≤(a:ℝ)^2 →
    |primeRecipWindow a ⌊z⌋₊-(Real.log (Real.log z)-Real.log (Real.log a))|≤C/Real.log a := by
  obtain ⟨K,hK,uniform⟩ := reciprocal_window_bound
  refine ⟨K+Real.log 2,add_nonneg hK (Real.log_nonneg (by norm_num)),?_⟩
  intro a z ha haz hsq
  let m := ⌊z⌋₊
  have pos : 0<(a:ℝ) := by exact_mod_cast (show 0<a by omega)
  have zm : (m:ℝ)≤z := Nat.floor_le (pos.le.trans haz)
  have am : a ≤ m := Nat.le_floor haz
  have mp : 0<(m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have m1 : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have a1 : (1:ℝ)<a := by exact_mod_cast ha
  have msq : m≤a^2 := by exact_mod_cast zm.trans hsq
  have diff := uniform a m ha am msq
  have ly := Real.log_pos a1
  have lm := Real.log_pos m1
  have lz := Real.log_pos (m1.trans_le zm)
  have la : Real.log a≤Real.log m := Real.log_le_log pos (by exact_mod_cast am)
  have l1 : Real.log m≤Real.log z := Real.log_le_log mp zm
  have l2 : Real.log z≤Real.log m+Real.log 2 := by
    have bound := Nat.lt_floor_add_one z
    have two : z≤(m:ℝ)*2 := by change z<(m:ℝ)+1 at bound; linarith
    simpa [Real.log_mul mp.ne' (by norm_num : (2:ℝ)≠0)] using Real.log_le_log (mp.trans_le zm) two
  have ll1 := Real.log_le_log lm l1
  have ll2 : Real.log (Real.log z)-Real.log (Real.log m) ≤ Real.log 2/Real.log a := by
    have u := Real.log_le_sub_one_of_pos (div_pos lz lm)
    rw [Real.log_div lz.ne' lm.ne'] at u
    calc
      _ ≤ _ := u
      _ = (Real.log z-Real.log m)/Real.log m := by field_simp
      _ ≤ Real.log 2/Real.log m := (div_le_div_iff_of_pos_right lm).mpr (by linarith)
      _ ≤ Real.log 2/Real.log a := div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) ly la
  rw [abs_le] at diff ⊢
  rw [add_div]
  change -_≤primeRecipWindow a m-_ ∧ primeRecipWindow a m-_≤_
  have non := div_nonneg (Real.log_nonneg (by norm_num : (1:ℝ)≤2)) ly.le
  constructor <;> linarith


end PairPrimeMeasure396

namespace PairPrimeMeasure396
open Finset Real MeasureTheory

private theorem telescope (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (f (i+1)-f i))=f n-f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; ring

private theorem signed_weight (E w : ℕ → ℝ) (n : ℕ) (C : ℝ) (zero : E 0=0)
    (bounded : ∀ i≤n, |E i|≤C) (last : 0≤w n) (fall : ∀ i<n,w (i+1)≤w i) :
    |∑ i ∈ range n,(E (i+1)-E i)*w (i+1)| ≤ C*w 0 := by
  have abel (m : ℕ) : (∑ i ∈ range m,(E (i+1)-E i)*w (i+1)) =
      E m*w m-E 0*w 0+∑ i ∈ range m,E i*(w i-w (i+1)) := by
    induction m with
    | zero => simp
    | succ k ih => rw [sum_range_succ,ih,sum_range_succ]; ring
  rw [abel,zero,zero_mul,sub_zero]
  have second : |∑ i ∈ range n,E i*(w i-w (i+1))| ≤ C*(w 0-w n) := by
    calc
      _ ≤ ∑ i ∈ range n, |E i*(w i-w (i+1))| := abs_sum_le_sum_abs ..
      _ ≤ ∑ i ∈ range n, C*(w i-w (i+1)) := by
        apply sum_le_sum
        intro i hi
        have ge := sub_nonneg.mpr (fall _ (mem_range.mp hi))
        rw [abs_mul,abs_of_nonneg ge]
        exact mul_le_mul_of_nonneg_right (bounded _ (mem_range.mp hi).le) ge
      _ = _ := by
        have tel := telescope (fun i => -w i) n
        simp only [neg_sub_neg] at tel
        rw [←mul_sum,tel]
  calc
    _ ≤ |E n*w n|+|∑ i∈range n,E i*(w i-w (i+1))| := abs_add_le ..
    _ ≤ C*w n+C*(w 0-w n) := by
      rw [abs_mul,abs_of_nonneg last]
      exact add_le_add (mul_le_mul_of_nonneg_right (bounded _ le_rfl) last) second
    _ = _ := by ring

/-- A weighted discrete CDF approximating log on a positive interval can be
integrated against a decreasing continuous test function. The error is uniform
in the number of intervals and depends only on the maximum log-mesh and the
uniform CDF discrepancy. -/
theorem cdf_quadrature (F z : ℕ → ℝ) (g : ℝ → ℝ) (n : ℕ) (δ η : ℝ)
    (zpos : 0<z 0) (zmono : Monotone z) (initial : F 0=0)
    (density : ∀ i≤n, |F i-(Real.log (z i)-Real.log (z 0))|≤δ)
    (mesh : ∀ i<n, Real.log (z (i+1))-Real.log (z i)≤η)
    (cont : ContinuousOn g (Set.Icc (z 0) (z n)))
    (anti : AntitoneOn g (Set.Icc (z 0) (z n))) (positive : 0≤g (z n)) :
    |(∑ i ∈ range n,(F (i+1)-F i)*g (z (i+1)))-(∫ t in z 0..z n,g t/t)| ≤
      δ*g (z 0)+η*(g (z 0)-g (z n)) := by
  let L i := Real.log (z i)
  let G i := g (z i)
  let E i := F i-(L i-L 0)
  let area i := ∫ t in z i..z (i+1),g t/t
  have sz (i : ℕ) (hi : i≤n) : z i∈Set.Icc (z 0) (z n) := ⟨zmono (Nat.zero_le i),zmono hi⟩
  have zp (i : ℕ) : 0<z i := zpos.trans_le (zmono (Nat.zero_le i))
  have fall (i : ℕ) (hi : i<n) : G (i+1)≤G i :=
    anti (sz i hi.le) (sz (i+1) hi) (zmono (Nat.le_succ i))
  have ab := signed_weight E G n δ (by simp [E,initial]) density positive fall
  have splits (i : ℕ) : (F (i+1)-F i)*G (i+1) =
      (E (i+1)-E i)*G (i+1)+(L (i+1)-L i)*G (i+1) := by dsimp [E]; ring
  have interval (i : ℕ) (hi : i<n) :
      IntervalIntegrable (fun t => g t/t) volume (z i) (z (i+1)) := by
    have order := zmono (Nat.le_succ i)
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le order]
    have sub : Set.Icc (z i) (z (i+1))⊆Set.Icc (z 0) (z n) :=
      Set.Icc_subset_Icc (zmono (Nat.zero_le i)) (zmono hi)
    exact (cont.mono sub).div continuousOn_id (fun t ht => (lt_of_lt_of_le (zp i) ht.1).ne')
  have gap (i : ℕ) (hi : i<n) :
      0≤area i-(L (i+1)-L i)*G (i+1) ∧
        area i-(L (i+1)-L i)*G (i+1) ≤ η*(G i-G (i+1)) := by
    have order := zmono (Nat.le_succ i)
    have const_int (c : ℝ) : (∫ t in z i..z (i+1), c*t⁻¹)=(L (i+1)-L i)*c := by
      rw [intervalIntegral.integral_const_mul,integral_inv_of_pos (zp i) (zp _),
        Real.log_div (zp _).ne' (zp _).ne']
      exact mul_comm ..
    have cint (c : ℝ) : IntervalIntegrable (fun t : ℝ => c*t⁻¹) volume (z i) (z (i+1)) := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le order]
      exact continuousOn_const.mul (continuousOn_id.inv₀ (fun t ht => (lt_of_lt_of_le (zp i) ht.1).ne'))
    have low : (L (i+1)-L i)*G (i+1) ≤ area i := by
      rw [←const_int]
      apply intervalIntegral.integral_mono_on order (cint _) (interval i hi)
      intro t ht
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (anti ⟨(sz i hi.le).1.trans ht.1,ht.2.trans (sz _ hi).2⟩
        (sz _ hi) ht.2) (inv_nonneg.mpr ((zp i).le.trans ht.1))
    have up : area i≤(L (i+1)-L i)*G i := by
      rw [←const_int]
      apply intervalIntegral.integral_mono_on order (interval i hi) (cint _)
      intro t ht
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (anti (sz i hi.le)
        ⟨(sz i hi.le).1.trans ht.1,ht.2.trans (sz _ hi).2⟩ ht.1)
        (inv_nonneg.mpr ((zp i).le.trans ht.1))
    refine ⟨sub_nonneg.mpr low,?_⟩
    calc
      _ ≤ (L (i+1)-L i)*(G i-G (i+1)) := by linarith only [up]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mesh i hi) (sub_nonneg.mpr (fall i hi))
  let W := ∑ i∈range n,(L (i+1)-L i)*G (i+1)
  have integralSum : (∑ i∈range n,area i)=(∫ t in z 0..z n,g t/t) :=
    intervalIntegral.sum_integral_adjacent_intervals interval
  have lerr : 0≤(∑ i∈range n,area i)-W := by
    dsimp only [W]
    rw [←sum_sub_distrib]
    exact sum_nonneg (fun i hi => (gap i (mem_range.mp hi)).1)
  have uerr : (∑ i∈range n,area i)-W ≤ η*(G 0-G n) := by
    dsimp only [W]
    rw [←sum_sub_distrib]
    calc
      _ ≤ ∑ i∈range n,η*(G i-G (i+1)) := sum_le_sum (fun i hi => (gap i (mem_range.mp hi)).2)
      _ = _ := by
        have tel := telescope (fun i => -G i) n
        simp only [neg_sub_neg] at tel
        rw [←mul_sum,tel]
  have decomp : (∑ i∈range n,(F (i+1)-F i)*G (i+1))=
      (∑ i∈range n,(E (i+1)-E i)*G (i+1))+W := by
    dsimp only [W]
    rw [←sum_add_distrib]
    exact sum_congr rfl (fun i _ => splits i)
  change |(∑ i∈range n,(F (i+1)-F i)*G (i+1))-(∫ t in z 0..z n,g t/t)| ≤ δ*G 0+η*(G 0-G n)
  rw [decomp,←integralSum,abs_le]
  rw [abs_le] at ab
  constructor <;> linarith

end PairPrimeMeasure396

namespace PairPrimeMeasure396
open Finset Real Filter DyadicPairMertens396
open scoped Topology

def band (a b : ℕ) := (Ioc a b).filter Nat.Prime
noncomputable def exponent (r q : ℕ) : ℝ := Real.log q/(6*Real.log r)
noncomputable def profile (x : ℝ) := Real.log (3*(1-x))
noncomputable def outerModel (r : ℕ) :=
  ∑ q∈band (r^3) (r^4), (q:ℝ)⁻¹*profile (exponent r q)
noncomputable def upperPairs (r : ℕ) :=
  ∑ q∈band (r^3) (r^4), (q:ℝ)⁻¹*primeRecipWindow (r^2) (r^6/q)
noncomputable def targetIntegral := ∫ t in (1/2:ℝ)..(2/3:ℝ), profile t/t

private theorem band_step (f : ℕ → ℝ) {a b : ℕ} (hab : a≤b) :
    (∑ q∈band a (b+1), f q) = (∑ q∈band a b,f q) + if (b+1).Prime then f (b+1) else 0 := by
  unfold band
  rw [←Ioc_union_Ioc_eq_Ioc hab (Nat.le_succ b),filter_union,sum_union,Nat.Ioc_succ_singleton]
  · simp [sum_filter]
  · apply Disjoint.mono (filter_subset ..) (filter_subset ..)
    exact Ioc_disjoint_Ioc_of_le le_rfl

private theorem exp_pow {r : ℕ} (hr : 1<r) (j : ℕ) :
    exponent r (r^j) = (j:ℝ)/6 := by
  have pos := Real.log_pos (by exact_mod_cast hr : (1:ℝ)<r)
  rw [exponent,Nat.cast_pow,Real.log_pow]
  field_simp

private theorem outer_est (C : ℝ) (hC : ∀ a b : ℕ, 1<a → a≤b → b≤a^2 →
    |primeRecipWindow a b-(Real.log (Real.log b)-Real.log (Real.log a))|≤C/Real.log a)
    (r : ℕ) (hr : 1<r) :
    |outerModel r-targetIntegral| ≤ (C/3+Real.log 2/3)*profile (1/2)/Real.log r := by
  let A := r^3
  let B := r^4
  let n := B-A
  let z i := exponent r (A+i)
  let F i := primeRecipWindow A (A+i)
  have rp : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
  have rpN : 0<r := by omega
  have lr := Real.log_pos (by exact_mod_cast hr : (1:ℝ)<r)
  have Ap : 0<A := pow_pos rpN _
  have Abig : 1<A := Nat.one_lt_pow (by decide) hr
  have AB : A≤B := Nat.pow_le_pow_right rpN (by decide)
  have An : A+n=B := by dsimp [n]; omega
  have Az : z 0=1/2 := by
    dsimp [z,A]
    rw [exp_pow hr 3]
    norm_num
  have Bz : z n=2/3 := by
    dsimp only [z]
    rw [An,show B=r^4 by rfl,exp_pow hr 4]
    norm_num
  have mono : Monotone z := by
    intro i j ij
    apply (div_le_div_iff_of_pos_right (by positivity : (0:ℝ)<6*Real.log r)).mpr
    exact Real.log_le_log (by exact_mod_cast (show 0<A+i by omega))
      (by exact_mod_cast (show A+i≤A+j by omega))
  have f0 : F 0=0 := by simp [F,primeRecipWindow]
  have density (i : ℕ) (hi : i≤n) :
      |F i-(Real.log (z i)-Real.log (z 0))|≤ C/(3*Real.log r) := by
    have size : A+i≤A^2 := by
      calc
        _ ≤ B := by omega
        _ ≤ r^6 := Nat.pow_le_pow_right rpN (by decide)
        _ = A^2 := by dsimp [A]; ring
    have bound := hC A (A+i) Abig (by omega) size
    have L : Real.log (A:ℝ)=3*Real.log r := by simp [A,Real.log_pow]
    have qlog := Real.log_pos (by exact_mod_cast (show 1<A+i by omega) : (1:ℝ)<(A+i:ℕ))
    have plog := Real.log_pos (by exact_mod_cast Abig : (1:ℝ)<A)
    dsimp only [z,exponent]
    rw [Nat.add_zero,Real.log_div qlog.ne' (by positivity),Real.log_div plog.ne' (by positivity)]
    rw [L] at bound
    convert bound using 2
    dsimp [F]
    rw [L]
    ring
  have mesh (i : ℕ) (_ : i<n) :
      Real.log (z (i+1))-Real.log (z i)≤Real.log 2/(3*Real.log r) := by
    let x := A+i
    have xp : (0:ℝ)<x := by exact_mod_cast (show 0<x by dsimp [x]; omega)
    have x1 : (1:ℝ)<x := by exact_mod_cast (show 1<x by dsimp [x]; omega)
    have xplus : (0:ℝ)<(x+1:ℕ) := by positivity
    have lx := Real.log_pos x1
    have lx' := Real.log_pos (by exact_mod_cast (show 1<x+1 by dsimp [x]; omega) : (1:ℝ)<(x+1:ℕ))
    have lA : 3*Real.log r ≤ Real.log (x:ℝ) := by
      simpa [A,Real.log_pow] using Real.log_le_log (show (0:ℝ)<A by exact_mod_cast Ap)
        (show (A:ℝ)≤x by exact_mod_cast (show A≤x by dsimp [x]; omega))
    have inc : Real.log (x+1:ℕ)≤Real.log x+Real.log 2 := by
      have le : ((x+1:ℕ):ℝ)≤(x:ℝ)*2 := by push_cast; linarith
      simpa [Real.log_mul xp.ne' (by norm_num : (2:ℝ)≠0)] using Real.log_le_log xplus le
    have u := Real.log_le_sub_one_of_pos (div_pos lx' lx)
    rw [Real.log_div lx'.ne' lx.ne'] at u
    change Real.log (Real.log (x+1:ℕ)/(6*Real.log r))-Real.log (Real.log x/(6*Real.log r))≤_
    rw [Real.log_div lx'.ne' (by positivity),Real.log_div lx.ne' (by positivity)]
    calc
      _ ≤ Real.log (x+1:ℕ)/Real.log x-1 := by linarith only [u]
      _ = (Real.log (x+1:ℕ)-Real.log x)/Real.log x := by field_simp
      _ ≤ Real.log 2/Real.log x := (div_le_div_iff_of_pos_right lx).mpr (by linarith)
      _ ≤ _ := div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) (by positivity) lA
  have continuous : ContinuousOn profile (Set.Icc (z 0) (z n)) := by
    rw [Az,Bz]
    intro x hx
    have nz : 3*(1-x)≠0 := by obtain ⟨_,h⟩ := hx; linarith
    apply ContinuousAt.continuousWithinAt
    change ContinuousAt (fun t : ℝ => Real.log (3*(1-t))) x
    fun_prop
  have anti : AntitoneOn profile (Set.Icc (z 0) (z n)) := by
    rw [Az,Bz]
    intro x hx y hy xy
    exact Real.log_le_log (by obtain ⟨_,h⟩ := hy; linarith) (by linarith)
  have last : profile (z n)=0 := by rw [Bz]; norm_num [profile]
  have q := cdf_quadrature F z profile n (C/(3*Real.log r)) (Real.log 2/(3*Real.log r))
    (by rw [Az]; norm_num) mono f0 density mesh continuous anti (by rw [last])
  have sum_ident (m : ℕ) : (∑ i∈range m,(F (i+1)-F i)*profile (z (i+1))) =
      ∑ q∈band A (A+m),(q:ℝ)⁻¹*profile (exponent r q) := by
    induction m with
    | zero => simp [band]
    | succ m ih =>
      rw [sum_range_succ,ih,show A+(m+1)=A+m+1 by omega,band_step _ (by omega)]
      have step := band_step (fun q : ℕ => (q:ℝ)⁻¹) (show A≤A+m by omega)
      change F (m+1)=F m+_ at step
      rw [step]
      split <;> simp_all only [add_sub_cancel_left,sub_self,zero_mul,add_zero,z,Nat.add_assoc]
  rw [sum_ident n,An,last,Az,Bz,sub_zero] at q
  change |outerModel r-targetIntegral|≤_ at q
  calc
    _ ≤ _ := q
    _ = _ := by ring

theorem outer_model_limit :
    Tendsto outerModel atTop (𝓝 targetIntegral) := by
  obtain ⟨C,_,hC⟩ := reciprocal_window_bound
  have small : Tendsto (fun r : ℕ => ((C/3+Real.log 2/3)*profile (1/2))/Real.log r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  apply Metric.tendsto_nhds.mpr
  intro e he
  filter_upwards [(Metric.tendsto_nhds.mp small) e he,eventually_ge_atTop 2] with r close hr
  rw [Real.dist_eq]
  rw [Real.dist_eq,sub_zero] at close
  exact ((outer_est C hC r (by omega)).trans (le_abs_self _)).trans_lt close

end PairPrimeMeasure396

namespace PairPrimeMeasure396
open Finset Real Filter DyadicPairMertens396 DyadicPairWindows396
open scoped Topology

private theorem reciprocal_34 :
    Tendsto (fun r : ℕ => primeRecipWindow (r^3) (r^4)) atTop (𝓝 (Real.log (4/3))) := by
  have h := poly_window 1 1 3 4 (by decide) (by decide) (by decide) (by decide) (by
    filter_upwards [eventually_ge_atTop 1] with r hr
    simp only [one_mul]
    constructor
    · exact Nat.pow_le_pow_right hr (by decide)
    · rw [←pow_mul]
      exact Nat.pow_le_pow_right hr (by decide))
  simpa using h

private theorem inner_est {r q : ℕ} (hr : 1<r) (hq : q∈band (r^3) (r^4))
    (C : ℝ) (hC : ∀ a : ℕ, ∀ z : ℝ, 1<a → (a:ℝ)≤z → z≤(a:ℝ)^2 →
    |primeRecipWindow a ⌊z⌋₊-(Real.log (Real.log z)-Real.log (Real.log a))|≤C/Real.log a) :
    |primeRecipWindow (r^2) (r^6/q)-profile (exponent r q)|≤C/(2*Real.log r) := by
  obtain ⟨lo,hi⟩ := mem_Ioc.mp (mem_filter.mp hq).1
  have qp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have rp : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
  have r1 : 1≤(r:ℝ) := by exact_mod_cast (show 1≤r by omega)
  have lr := Real.log_pos (by exact_mod_cast hr : (1:ℝ)<r)
  let a := r^2
  let z : ℝ := (r^6:ℕ)/(q:ℝ)
  have apos : 1<a := Nat.one_lt_pow (by decide) hr
  have low : (a:ℝ)≤z := by
    apply (le_div_iff₀ qp).mpr
    dsimp [a]
    push_cast
    calc
      _ ≤ (r:ℝ)^2*r^4 := mul_le_mul_of_nonneg_left (by exact_mod_cast hi) (by positivity)
      _ = _ := by ring
  have high : z≤(a:ℝ)^2 := by
    apply (div_le_iff₀ qp).mpr
    dsimp [a]
    push_cast
    have rq : (r:ℝ)^2≤q := by
      exact_mod_cast (Nat.pow_le_pow_right (show 0<r by omega) (show 2≤3 by decide)).trans lo.le
    calc
      _ = ((r:ℝ)^2)^2*r^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left rq (by positivity)
  have est := hC a z apos low high
  have floor : ⌊z⌋₊=r^6/q := by rw [show z=((r^6:ℕ):ℝ)/q by rfl,Nat.floor_div_natCast,Nat.floor_natCast]
  have loga : Real.log (a:ℝ)=2*Real.log r := by simp [a,Real.log_pow]
  have lz := Real.log_pos (lt_of_lt_of_le (show (1:ℝ)<a by exact_mod_cast apos) low)
  have lzval : Real.log z=6*Real.log r-Real.log q := by
    change Real.log (((r^6:ℕ):ℝ)/q)=_
    rw [Real.log_div (by positivity) qp.ne',Nat.cast_pow,Real.log_pow]
    norm_num
  have eq : Real.log (Real.log z)-Real.log (Real.log a)=profile (exponent r q) := by
    rw [←Real.log_div lz.ne' (Real.log_pos (by exact_mod_cast apos)).ne',loga,lzval,
      profile,exponent]
    congr 1
    field_simp
    ring
  rwa [floor,eq,loga] at est

theorem upper_pairs_limit : Tendsto upperPairs atTop (𝓝 targetIntegral) := by
  obtain ⟨C,hC,uniform⟩ := reciprocal_real_bound
  have lr := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have tiny : Tendsto (fun r : ℕ => C/(2*Real.log r)) atTop (𝓝 0) := by
    have t : Tendsto (fun r : ℕ => (C/2)/Real.log r) atTop (𝓝 0) := tendsto_const_nhds.div_atTop lr
    exact t.congr (fun r => by ring)
  have error : Tendsto (fun r : ℕ => upperPairs r-outerModel r) atTop (𝓝 0) := by
    have small := reciprocal_34.mul tiny
    rw [mul_zero] at small
    apply Metric.tendsto_nhds.mpr
    intro e he
    filter_upwards [(Metric.tendsto_nhds.mp small) e he,eventually_ge_atTop 2] with r near hr
    rw [Real.dist_eq,sub_zero] at near ⊢
    apply lt_of_le_of_lt _ near
    apply le_trans _ (le_abs_self _)
    rw [upperPairs,outerModel,←sum_sub_distrib]
    calc
      _ ≤ ∑ q∈band (r^3) (r^4), |(q:ℝ)⁻¹*primeRecipWindow (r^2) (r^6/q)-
        (q:ℝ)⁻¹*profile (exponent r q)| := abs_sum_le_sum_abs ..
      _ ≤ ∑ q∈band (r^3) (r^4),(q:ℝ)⁻¹*(C/(2*Real.log r)) := by
        apply sum_le_sum
        intro q hq
        rw [←mul_sub,abs_mul,abs_of_nonneg (show 0≤(q:ℝ)⁻¹ by positivity)]
        exact mul_le_mul_of_nonneg_left (inner_est (by omega) hq C uniform) (by positivity)
      _ = _ := (sum_mul ..).symm
  have h := error.add outer_model_limit
  rw [zero_add] at h
  exact h.congr (fun r => sub_add_cancel ..)

noncomputable def lowerPairs (r : ℕ) : ℝ :=
  let P := band (r^2) (r^3)
  ∑ p∈P, ∑ q∈P, if p<q then (p:ℝ)⁻¹*(q:ℝ)⁻¹ else 0

private theorem lower_square (r : ℕ) :
    (primeRecipWindow (r^2) (r^3))^2=2*lowerPairs r+
      ∑ p∈band (r^2) (r^3),((p:ℝ)⁻¹)^2 := by
  let P := band (r^2) (r^3)
  have mirror : (∑ p∈P, ∑ q∈P, if q<p then (p:ℝ)⁻¹*(q:ℝ)⁻¹ else 0)=lowerPairs r := by
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro q _
    split <;> simp [mul_comm]
  have diag : (∑ p∈P, ∑ q∈P, if q=p then (p:ℝ)⁻¹*(q:ℝ)⁻¹ else 0)=
      ∑ p∈P,((p:ℝ)⁻¹)^2 := by
    apply sum_congr rfl
    intro p hp
    simp [hp,pow_two]
  calc
    _ = ∑ p∈P, ∑ q∈P,(p:ℝ)⁻¹*(q:ℝ)⁻¹ := by
      rw [pow_two]
      change (∑ p∈P,(p:ℝ)⁻¹)*(∑ q∈P,(q:ℝ)⁻¹)=_
      rw [sum_mul]
      apply sum_congr rfl
      intro p _
      rw [mul_sum]
    _ = (lowerPairs r + (∑ p∈P, ∑ q∈P, if q<p then (p:ℝ)⁻¹*(q:ℝ)⁻¹ else 0)) +
        (∑ p∈P, ∑ q∈P, if q=p then (p:ℝ)⁻¹*(q:ℝ)⁻¹ else 0) := by
      unfold lowerPairs
      change _=(∑ p∈P, ∑ q∈P, if p<q then (p:ℝ)⁻¹*(q:ℝ)⁻¹ else 0)+_+_
      rw [←sum_add_distrib,←sum_add_distrib]
      apply sum_congr rfl
      intro p _
      rw [←sum_add_distrib,←sum_add_distrib]
      apply sum_congr rfl
      intro q _
      rcases lt_trichotomy p q with h | h | h
      · simp [h,show ¬q<p by omega,show ¬q=p by omega]
      · simp [h]
      · simp [h,show ¬p<q by omega,show ¬q=p by omega]
    _ = _ := by rw [mirror,diag]; ring

theorem lower_pairs_limit :
    Tendsto lowerPairs atTop (𝓝 (Real.log (3/2)^2/2)) := by
  have recip : Tendsto (fun r : ℕ => primeRecipWindow (r^2) (r^3)) atTop (𝓝 (Real.log (3/2))) := by
    have h := poly_window 1 1 2 3 (by decide) (by decide) (by decide) (by decide) (by
      filter_upwards [eventually_ge_atTop 1] with r hr
      simp only [one_mul]
      constructor
      · exact Nat.pow_le_pow_right hr (by decide)
      · rw [←pow_mul]; exact Nat.pow_le_pow_right hr (by decide))
    simpa using h
  have sq_grow : Tendsto (fun r : ℕ => (r:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide)).comp tendsto_natCast_atTop_atTop
  have invlim : Tendsto (fun r : ℕ => ((r:ℝ)^2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp sq_grow
  have small := invlim.mul recip
  rw [zero_mul] at small
  have diag : Tendsto (fun r : ℕ => ∑ p∈band (r^2) (r^3),((p:ℝ)⁻¹)^2) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun r => sum_nonneg (fun _ _ => sq_nonneg _))) _ small
    filter_upwards [eventually_ge_atTop 1] with r hr
    change _≤((r:ℝ)^2)⁻¹*(∑ p∈band (r^2) (r^3),(p:ℝ)⁻¹)
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have order := (mem_Ioc.mp (mem_filter.mp hp).1).1
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity : (0:ℝ)<r^2) (by exact_mod_cast order.le))
      (by positivity)
  have h := ((recip.pow 2).sub diag).div_const 2
  rw [sub_zero] at h
  apply h.congr
  intro r
  have eq := lower_square r
  linarith

end PairPrimeMeasure396

namespace PairPrimeMeasure396
open Finset Real Filter DyadicPairMertens396
open scoped Topology

def referenceSet (r : ℕ) : Finset (ℕ × ℕ) :=
  let P := band (r^2) (r^4)
  (P.product P).filter (fun x => x.1<x.2 ∧ x.1*x.2≤r^6)

noncomputable def refCoeff (r q : ℕ) : ℝ := if q≤r^3 then 1/4 else 1/2
noncomputable def twoInv (p q : ℕ) : ℝ := (p:ℝ)⁻¹*(q:ℝ)⁻¹
noncomputable def reference (r : ℕ) : ℝ :=
  ∑ x∈referenceSet r, refCoeff r x.2*twoInv x.1 x.2

private theorem by_rows (P Q : Finset ℕ) (test : ℕ→ℕ→Prop) [DecidableRel test]
    (f : ℕ→ℕ→ℝ) :
    (∑ x∈(P.product Q).filter (fun x => test x.1 x.2),f x.1 x.2) =
      ∑ q∈Q, ∑ p∈P.filter (fun p => test p q), f p q := by
  rw [sum_filter]
  calc
    _ = ∑ q∈Q, ∑ p∈P, if test p q then f p q else 0 :=
      Finset.sum_product_right' P Q (fun p q => if test p q then f p q else 0)
    _ = _ := by
      apply sum_congr rfl
      intro q _
      rw [sum_filter]

theorem reference_split {r : ℕ} (hr : 0<r) :
    reference r=lowerPairs r/4+upperPairs r/2 := by
  let L := band (r^2) (r^3)
  let H := band (r^3) (r^4)
  let P := band (r^2) (r^4)
  let row (q : ℕ) := P.filter (fun p =>p<q ∧ p*q≤r^6)
  have r23 : r^2≤r^3 := Nat.pow_le_pow_right hr (by decide)
  have r34 : r^3≤r^4 := Nat.pow_le_pow_right hr (by decide)
  have total : P=L∪H := by dsimp [P,L,H,band]; rw [←filter_union,Ioc_union_Ioc_eq_Ioc r23 r34]
  have disj : Disjoint L H := Disjoint.mono (filter_subset ..) (filter_subset ..) (Ioc_disjoint_Ioc_of_le le_rfl)
  have lo {q : ℕ} (hq : q∈L) : row q=L.filter (fun p => p<q) := by
    obtain ⟨_,bound⟩ := mem_Ioc.mp (mem_filter.mp hq).1
    apply Finset.ext
    intro p
    constructor
    · intro hp
      obtain ⟨inP,lt,_⟩ := mem_filter.mp hp
      obtain ⟨interval,prime⟩ := mem_filter.mp inP
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp interval).1,
        lt.le.trans bound⟩,prime⟩,lt⟩
    · intro hp
      obtain ⟨inL,lt⟩ := mem_filter.mp hp
      obtain ⟨iv,prime⟩ := mem_filter.mp inL
      obtain ⟨left,right⟩ := mem_Ioc.mp iv
      have prod : p*q≤r^6 := by
        calc _ ≤ r^3*r^3 := Nat.mul_le_mul right bound
             _ = _ := by ring
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨left,right.trans r34⟩,prime⟩,lt,prod⟩
  have hi {q : ℕ} (hq : q∈H) : row q=band (r^2) (r^6/q) := by
    obtain ⟨edge,_⟩ := mem_Ioc.mp (mem_filter.mp hq).1
    have qp : 0<q := by omega
    have ceiling : r^6/q≤r^3 := by
      apply Nat.div_le_of_le_mul
      calc r^6 = q*0+r^3*r^3 := by ring
           _ ≤ q*r^3 := by simpa using Nat.mul_le_mul_right (r^3) edge.le
    apply Finset.ext
    intro p
    constructor
    · intro hp
      obtain ⟨inP,_,prod⟩ := mem_filter.mp hp
      obtain ⟨iv,prime⟩ := mem_filter.mp inP
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp iv).1,(Nat.le_div_iff_mul_le qp).mpr prod⟩,prime⟩
    · intro hp
      obtain ⟨iv,prime⟩ := mem_filter.mp hp
      obtain ⟨left,right⟩ := mem_Ioc.mp iv
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨left,(right.trans ceiling).trans r34⟩,prime⟩,
        (right.trans ceiling).trans_lt edge,(Nat.le_div_iff_mul_le qp).mp right⟩
  have rows : reference r = ∑ q∈P,∑ p∈row q,refCoeff r q*twoInv p q :=
    by_rows P P (fun p q => p<q ∧ p*q≤r^6) (fun p q => refCoeff r q*twoInv p q)
  rw [rows,total,sum_union disj]
  congr 1
  · change _=(∑ p∈L,∑ q∈L,if p<q then (p:ℝ)⁻¹*(q:ℝ)⁻¹ else 0)/4
    rw [sum_comm,Finset.sum_div]
    apply sum_congr rfl
    intro q hq
    rw [lo hq,sum_filter,Finset.sum_div]
    apply sum_congr rfl
    intro p _
    have edge := (mem_Ioc.mp (mem_filter.mp hq).1).2
    by_cases lt : p<q
    · simp [lt,refCoeff,edge,twoInv]
      ring
    · simp [lt]
  · change _=(∑ q∈H,(q:ℝ)⁻¹*primeRecipWindow (r^2) (r^6/q))/2
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro q hq
    have edge := (mem_Ioc.mp (mem_filter.mp hq).1).1
    rw [hi hq]
    change _= ((q:ℝ)⁻¹*∑ p∈band (r^2) (r^6/q),(p:ℝ)⁻¹)/2
    rw [mul_sum,Finset.sum_div]
    apply sum_congr rfl
    intro p _
    simp [refCoeff,Nat.not_le.mpr edge,twoInv]
    ring

theorem reference_limit :
    Tendsto reference atTop (𝓝 (Real.log (3/2)^2/8+targetIntegral/2)) := by
  have h := (lower_pairs_limit.div_const 4).add (upper_pairs_limit.div_const 2)
  rw [show Real.log (3/2)^2/2/4=Real.log (3/2)^2/8 by ring] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with r hr
  exact (reference_split hr).symm

end PairPrimeMeasure396

namespace PairPrimeMeasure396
open Finset Real Filter DyadicPairMoment396 PairMomentBase396 DyadicPairMertens396
open scoped Topology

noncomputable def endpointSpan (a b : ℕ) : ℝ := (b:ℝ)-a
private noncomputable def actual (a b : ℕ) (x : ℕ×ℕ) : ℝ :=
  if x∈supportedPairs a b then localWeight b x.2*continuousLength a b x.1 x.2 else 0
private noncomputable def model (r : ℕ) (x : ℕ×ℕ) : ℝ :=
  if x∈referenceSet r then refCoeff r x.2*twoInv x.1 x.2 else 0
def outerBand (r : ℕ) := band (r^2) (64*r^4)
def box (r : ℕ) := (outerBand r).product (outerBand r)
private noncomputable def boundary (r : ℕ) (x : ℕ×ℕ) : ℝ :=
  (if x.1≤8*r^2 then twoInv x.1 x.2 else 0) +
  (if r^3<x.2 ∧ x.2≤16*r^3 then twoInv x.1 x.2 else 0)

private theorem coeff_bounds (r q : ℕ) : 0≤refCoeff r q ∧ refCoeff r q≤1 := by
  unfold refCoeff
  split <;> norm_num

private theorem length_le {a b p q : ℕ} (ha : a≤b) (hp : 0<p) (hq : 0<q) :
    0≤continuousLength a b p q ∧ continuousLength a b p q≤endpointSpan a b*twoInv p q := by
  refine ⟨le_max_left _ _,?_⟩
  have span : 0≤endpointSpan a b := sub_nonneg.mpr (by exact_mod_cast ha)
  have d : ((b:ℝ)/(p*q:ℕ)-(a:ℝ)/(p*q:ℕ))=endpointSpan a b*twoInv p q := by
    dsimp [twoInv,endpointSpan]
    push_cast
    ring
  apply max_le (mul_nonneg span (by dsimp [twoInv]; positivity))
  exact (sub_le_sub_right (min_le_left _ _) _).trans d.le

private theorem length_full {a b p q : ℕ} (ha : a≤b) (hp : 0<p) (hq : 0<q)
    (cube : 2*b≤p^3) : continuousLength a b p q=endpointSpan a b*twoInv p q := by
  have pp : (0:ℝ)<p := by exact_mod_cast hp
  have qq : (0:ℝ)<q := by exact_mod_cast hq
  have minbound : (b:ℝ)/(p*q:ℕ)≤((p^2:ℕ):ℝ)/(2*q:ℕ) := by
    push_cast
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have cast : 2*(b:ℝ)≤(p:ℝ)^3 := by exact_mod_cast cube
    nlinarith only [mul_le_mul_of_nonneg_right cast qq.le]
  unfold continuousLength
  rw [min_eq_left minbound,max_eq_right]
  · dsimp [endpointSpan,twoInv]; push_cast; ring
  · exact sub_nonneg.mpr ((div_le_div_iff_of_pos_right (by positivity)).mpr (by exact_mod_cast ha))

private theorem rproperties {r : ℕ} {x : ℕ×ℕ} (h : x∈referenceSet r) :
    r^2<x.1 ∧ x.1<x.2 ∧ x.1*x.2≤r^6 ∧ x.1.Prime ∧ x.2.Prime ∧ x.2≤r^4 := by
  obtain ⟨both,order,prod⟩ := mem_filter.mp h
  obtain ⟨p,q⟩ := mem_product.mp both
  obtain ⟨pi,prime⟩ := mem_filter.mp p
  obtain ⟨qi,qprime⟩ := mem_filter.mp q
  exact ⟨(mem_Ioc.mp pi).1,order,prod,prime,qprime,(mem_Ioc.mp qi).2⟩

private theorem make_ref {r : ℕ} {x : ℕ×ℕ} (hr : 0<r) (hp : r^2<x.1)
    (pq : x.1<x.2) (prod : x.1*x.2≤r^6) (pprime : x.1.Prime) (qprime : x.2.Prime) :
    x∈referenceSet r := by
  have bound : x.2≤r^4 := by
    apply (Nat.mul_le_mul_left_iff (pow_pos hr 2)).mp
    calc
      _ ≤ x.1*x.2 := Nat.mul_le_mul_right _ hp.le
      _ ≤ r^6 := prod
      _ = r^2*r^4 := by ring
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp,pq.le.trans bound⟩,pprime⟩,
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.trans pq,bound⟩,qprime⟩⟩,pq,prod⟩

private theorem actual_specs {a b : ℕ} {x : ℕ×ℕ} (h : x∈supportedPairs a b) :
    2*a<x.1^3 ∧ x.1*x.2<b ∧ x.1<x.2 ∧ x.1.Prime ∧ x.2.Prime := by
  obtain ⟨pair,cube,prod⟩ := mem_filter.mp h
  obtain ⟨both,order⟩ := mem_filter.mp pair
  obtain ⟨hp,hq⟩ := mem_product.mp both
  exact ⟨cube,prod,order,(mem_filter.mp hp).2.1,(mem_filter.mp hq).2.1⟩

private theorem make_actual {a b : ℕ} {x : ℕ×ℕ} (pbig : 34<x.1) (cube : 2*a<x.1^3)
    (pq : x.1<x.2) (prod : x.1*x.2<b) (pprime : x.1.Prime) (qprime : x.2.Prime) :
    x∈supportedPairs a b := by
  have qlt : x.2<b := (Nat.le_mul_of_pos_left x.2 pprime.pos).trans_lt prod
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
    (pq.trans qlt),pprime,pbig⟩,mem_filter.mpr ⟨mem_range.mpr qlt,qprime,pbig.trans pq⟩⟩,pq⟩,cube,prod⟩

private theorem in_box {r : ℕ} {x : ℕ×ℕ} (bottom : r^2<x.1) (order : x.1<x.2)
    (top : x.2≤64*r^4) (pprime : x.1.Prime) (qprime : x.2.Prime) :
    x∈box r :=
  mem_product.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨bottom,order.le.trans top⟩,pprime⟩,
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨bottom.trans order,top⟩,qprime⟩⟩

private theorem box_covers {r a b : ℕ} (hr : 0<r) (bot : r^6≤2*a) (top : b≤64*r^6) :
    supportedPairs a b⊆box r ∧ referenceSet r⊆box r ∧ referenceSet (2*r)⊆box r := by
  constructor
  · intro x hx
    obtain ⟨cube,prod,order,pprime,qprime⟩ := actual_specs hx
    have big : r^2<x.1 := by
      by_contra! h
      have small := Nat.pow_le_pow_left h 3
      rw [←pow_mul] at small
      change x.1^3≤r^6 at small
      omega
    apply in_box big order _ pprime qprime
    apply (Nat.mul_le_mul_left_iff (pow_pos hr 2)).mp
    calc
      _ ≤ x.1*x.2 := Nat.mul_le_mul_right _ big.le
      _ ≤ 64*r^6 := prod.le.trans top
      _ = _ := by ring
  constructor
  · intro x hx
    obtain ⟨lo,order,_,pp,qp,hi⟩ := rproperties hx
    exact in_box lo order (by omega) pp qp
  · intro x hx
    obtain ⟨lo,order,_,pp,qp,hi⟩ := rproperties hx
    apply in_box _ order _ pp qp <;> nlinarith only [lo,hi,Nat.zero_le (r^2),Nat.zero_le (r^4)]

private theorem padded_actual {a b r : ℕ} (sub : supportedPairs a b⊆box r) :
    (∑ x∈box r, actual a b x)=primeWeight a b := by
  dsimp [actual]
  rw [←sum_filter]
  change _=∑ x∈supportedPairs a b, _
  congr 1
  exact filter_mem_eq_inter .. |>.trans (inter_eq_right.mpr sub)

private theorem padded_model {s r : ℕ} (sub : referenceSet s⊆box r) :
    (∑ x∈box r,model s x)=reference s := by
  dsimp [model]
  rw [←sum_filter]
  change _=∑ x∈referenceSet s, _
  congr 1
  exact filter_mem_eq_inter .. |>.trans (inter_eq_right.mpr sub)

private theorem pointwise {a b r : ℕ} (hr : 16≤r) (hab : a<b) (lower : r^6<b)
    (top : b≤64*r^6) (square : r^6<2*b) {x : ℕ×ℕ} (hx : x∈box r) :
    endpointSpan a b*model r x ≤ actual a b x+endpointSpan a b*boundary r x ∧
    actual a b x ≤ endpointSpan a b*model (2*r) x+endpointSpan a b*boundary r x := by
  obtain ⟨xp,xq⟩ := mem_product.mp hx
  have pp := (mem_filter.mp xp).2
  have qp := (mem_filter.mp xq).2
  have span : 0≤endpointSpan a b := sub_nonneg.mpr (by exact_mod_cast hab.le)
  have two : 0≤twoInv x.1 x.2 := by dsimp [twoInv]; positivity
  have actual_bounds : 0≤actual a b x ∧ actual a b x≤endpointSpan a b*twoInv x.1 x.2 := by
    obtain ⟨ln,le⟩ := length_le hab.le pp.pos qp.pos
    have w : 0≤localWeight b x.2 ∧ localWeight b x.2≤1 := by unfold localWeight; split <;> norm_num
    unfold actual
    split
    · exact ⟨mul_nonneg w.1 ln,(mul_le_of_le_one_left ln w.2).trans le⟩
    · exact ⟨le_rfl,mul_nonneg span two⟩
  have model_bounds (s : ℕ) : 0 ≤ model s x ∧ model s x ≤ twoInv x.1 x.2 := by
    unfold model
    split
    · exact ⟨mul_nonneg (coeff_bounds ..).1 two,mul_le_of_le_one_left two (coeff_bounds ..).2⟩
    · exact ⟨le_rfl,two⟩
  have edgecase (h : twoInv x.1 x.2≤boundary r x) :
      endpointSpan a b*model r x ≤ actual a b x+endpointSpan a b*boundary r x ∧
      actual a b x ≤ endpointSpan a b*model (2*r) x+endpointSpan a b*boundary r x := by
    have m := mul_le_mul_of_nonneg_left ((model_bounds r).2.trans h) span
    have a := actual_bounds.2.trans (mul_le_mul_of_nonneg_left h span)
    exact And.intro (m.trans (le_add_of_nonneg_left actual_bounds.1))
      (a.trans (le_add_of_nonneg_left (mul_nonneg span (model_bounds (2*r)).1)))
  by_cases tiny : x.1≤8*r^2
  · apply edgecase
    unfold boundary
    rw [if_pos tiny]
    split <;> linarith
  by_cases mid : r^3<x.2 ∧ x.2≤16*r^3
  · apply edgecase
    simp [boundary,tiny,mid]
  have zero : boundary r x=0 := by simp [boundary,tiny,mid]
  rw [zero,mul_zero,add_zero,add_zero]
  have cube : 2*b≤x.1^3 := by
    apply le_trans _ (Nat.pow_le_pow_left (Nat.le_of_not_ge tiny) 3)
    nlinarith only [top,Nat.zero_le (r^6)]
  have weights : localWeight b x.2=refCoeff r x.2 ∧ localWeight b x.2=refCoeff (2*r) x.2 := by
    by_cases low : x.2≤r^3
    · have qq : x.2^2<2*b := by
        apply lt_of_le_of_lt (Nat.pow_le_pow_left low 2)
        simpa [←pow_mul] using square
      have other : x.2≤(2*r)^3 := by nlinarith only [low,Nat.zero_le (r^3)]
      simp [refCoeff,localWeight,low,other,qq]
    · have high : 16*r^3<x.2 := by omega
      have qq : 2*b≤x.2^2 := by
        apply le_trans _ (Nat.pow_le_pow_left high.le 2)
        nlinarith only [top,Nat.zero_le (r^6)]
      have other : ¬x.2≤(2*r)^3 := by nlinarith only [high,Nat.zero_le (r^3)]
      simp [refCoeff,localWeight,low,other,Nat.not_lt.mpr qq]
  have length := length_full hab.le pp.pos qp.pos cube
  constructor
  · by_cases h : x∈referenceSet r
    · obtain ⟨_,order,prod,pr,qr,_⟩ := rproperties h
      have big : 34<x.1 := by nlinarith only [hr,tiny]
      have yes := make_actual big (lt_of_lt_of_le (by omega : 2*a<2*b) cube) order (prod.trans_lt lower) pr qr
      rw [actual,if_pos yes,model,if_pos h,weights.1,length]
      exact le_of_eq (by ring)
    · simpa [model,h] using actual_bounds.1
  · by_cases yes : x∈supportedPairs a b
    · obtain ⟨_,prod,order,pr,qr⟩ := actual_specs yes
      have big : (2*r)^2<x.1 := by nlinarith only [tiny,Nat.zero_le (r^2)]
      have prod' : x.1*x.2≤(2*r)^6 := by nlinarith only [prod,top]
      have h := make_ref (r:=2*r) (by omega) big order prod' pr qr
      rw [actual,if_pos yes,model,if_pos h,weights.2,length]
      exact le_of_eq (by ring)
    · simpa [actual,yes] using mul_nonneg span (model_bounds (2*r)).1

noncomputable def edgeMass (r : ℕ) := ∑ x∈box r,boundary r x

private theorem rectangle_mass (P Q : Finset ℕ) :
    (∑ x∈P.product Q,twoInv x.1 x.2)=(∑ p∈P,(p:ℝ)⁻¹)*(∑ q∈Q,(q:ℝ)⁻¹) := by
  calc
    _ = ∑ p∈P, ∑ q∈Q,(p:ℝ)⁻¹*(q:ℝ)⁻¹ := Finset.sum_product' P Q _
    _ = _ := by simp_rw [←mul_sum]; rw [←sum_mul]

theorem edge_formula {r : ℕ} (hr : 0<r) :
    edgeMass r = (primeRecipWindow (r^2) (8*r^2)+primeRecipWindow (r^3) (16*r^3))*
      primeRecipWindow (r^2) (64*r^4) := by
  have cmp := Nat.pow_le_pow_right hr (show 2≤3 by decide)
  have cmp' := Nat.pow_le_pow_right hr (show 3≤4 by decide)
  let P := outerBand r
  let L := band (r^2) (8*r^2)
  let H := band (r^3) (16*r^3)
  have small {p : ℕ} : p∈P ∧ p≤8*r^2 ↔ p∈L := by
    constructor
    · rintro ⟨h,upper⟩
      obtain ⟨iv,prime⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp iv).1,upper⟩,prime⟩
    · intro h
      obtain ⟨iv,prime⟩ := mem_filter.mp h
      obtain ⟨lo,hi⟩ := mem_Ioc.mp iv
      exact ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,by omega⟩,prime⟩,hi⟩
  have middle {q : ℕ} : q∈P ∧ (r^3<q ∧ q≤16*r^3) ↔ q∈H := by
    constructor
    · rintro ⟨h,lo,hi⟩
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,hi⟩,(mem_filter.mp h).2⟩
    · intro h
      obtain ⟨iv,prime⟩ := mem_filter.mp h
      obtain ⟨lo,hi⟩ := mem_Ioc.mp iv
      exact ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨cmp.trans_lt lo,by omega⟩,prime⟩,lo,hi⟩
  have left : (box r).filter (fun x => x.1≤8*r^2)=L.product P := by
    apply Finset.ext
    intro x
    change ((x∈(P.product P).filter _) ↔ _)
    constructor
    · intro hit
      obtain ⟨both,lo⟩ := mem_filter.mp hit
      obtain ⟨p,q⟩ := mem_product.mp both
      exact mem_product.mpr ⟨small.mp ⟨p,lo⟩,q⟩
    · intro hit
      obtain ⟨l,q⟩ := mem_product.mp hit
      obtain ⟨p,lo⟩ := small.mpr l
      exact mem_filter.mpr ⟨mem_product.mpr ⟨p,q⟩,lo⟩
  have right : (box r).filter (fun x => r^3<x.2 ∧ x.2≤16*r^3)=P.product H := by
    apply Finset.ext
    intro x
    change ((x∈(P.product P).filter _) ↔ _)
    constructor
    · intro hit
      obtain ⟨both,lo⟩ := mem_filter.mp hit
      obtain ⟨p,q⟩ := mem_product.mp both
      exact mem_product.mpr ⟨p,middle.mp ⟨q,lo⟩⟩
    · intro hit
      obtain ⟨p,h⟩ := mem_product.mp hit
      obtain ⟨q,lo⟩ := middle.mpr h
      exact mem_filter.mpr ⟨mem_product.mpr ⟨p,q⟩,lo⟩
  rw [edgeMass]
  unfold boundary
  rw [sum_add_distrib,←sum_filter,←sum_filter,left,right,rectangle_mass,rectangle_mass]
  change (primeRecipWindow (r^2) (8*r^2))*primeRecipWindow (r^2) (64*r^4)+
    primeRecipWindow (r^2) (64*r^4)*primeRecipWindow (r^3) (16*r^3)=_
  ring

theorem edge_limit : Tendsto edgeMass atTop (𝓝 0) := by
  have one := DyadicPairWindows396.medium_windows.2.1
  have two := DyadicPairWindows396.medium_windows.2.2
  have wideA : Tendsto (fun r : ℕ => primeRecipWindow (r^2) (r^3)) atTop (𝓝 (Real.log (3/2))) := by
    have h := DyadicPairWindows396.poly_window 1 1 2 3 (by decide) (by decide) (by decide) (by decide) (by
      filter_upwards [eventually_ge_atTop 1] with r hr
      simp only [one_mul]
      exact ⟨Nat.pow_le_pow_right hr (by decide),by rw [←pow_mul]; exact Nat.pow_le_pow_right hr (by decide)⟩)
    simpa using h
  have wideB : Tendsto (fun r : ℕ => primeRecipWindow (r^3) (64*r^4)) atTop (𝓝 (Real.log (4/3))) := by
    have h := DyadicPairWindows396.poly_window 1 64 3 4 (by decide) (by decide) (by decide) (by decide) (by
      filter_upwards [eventually_ge_atTop 16] with r hr
      simp only [one_mul]
      constructor
      · have cmp := Nat.pow_le_pow_right (show 0<r by omega) (show 3≤4 by decide)
        omega
      · have b : 64≤r^2 := by nlinarith
        calc
          64*r^4 ≤ r^2*r^4 := Nat.mul_le_mul_right _ b
          _ = _ := by ring)
    simpa using h
  have result := (one.add two).mul (wideA.add wideB)
  rw [zero_add,zero_mul] at result
  apply result.congr'
  filter_upwards [eventually_ge_atTop 1] with r hr
  rw [edge_formula hr]
  congr 1
  change _ = ∑ p∈band (r^2) (64*r^4),(p:ℝ)⁻¹
  have cmp := Nat.pow_le_pow_right hr (show 2≤3 by decide)
  have cmp' := Nat.pow_le_pow_right hr (show 3≤4 by decide)
  have split := Ioc_union_Ioc_eq_Ioc cmp (show r^3≤64*r^4 by omega)
  simp only [band,primeRecipWindow]
  rw [←split,filter_union,sum_union]
  exact Disjoint.mono (filter_subset ..) (filter_subset ..) (Ioc_disjoint_Ioc_of_le le_rfl)

theorem weight_sandwich {a b r : ℕ} (hr : 16≤r) (hab : a<b) (lower : r^6<b)
    (bot : r^6≤2*a) (top : b≤64*r^6) :
    endpointSpan a b*(reference r-edgeMass r) ≤ primeWeight a b ∧
    primeWeight a b ≤ endpointSpan a b*(reference (2*r)+edgeMass r) := by
  have sq : r^6<2*b := by omega
  obtain ⟨S,R,T⟩ := box_covers (by omega : 0<r) bot top
  have lo := sum_le_sum (s:=box r)
    (fun x hx => (pointwise hr hab lower top sq hx).1)
  have hi := sum_le_sum (s:=box r)
    (fun x hx => (pointwise hr hab lower top sq hx).2)
  rw [←mul_sum,sum_add_distrib,←mul_sum,padded_model R,padded_actual S] at lo
  rw [sum_add_distrib,←mul_sum,←mul_sum,padded_model T,padded_actual S] at hi
  change _ ≤ _+endpointSpan a b*edgeMass r at lo hi
  constructor <;> linarith

end PairPrimeMeasure396

namespace PairPrimeMeasure396
open Filter DyadicPairMoment396
open scoped Topology

/-- The complete geometric prime-pair limit, including the clipped cube
threshold, the dyadic shift, and the change of weight across the square root. -/
theorem prime_weight_limit :
    Tendsto (fun k : ℕ => primeWeight (2^k-17) (2*2^k)/(2:ℝ)^k) atTop
      (𝓝 (Real.log (3/2)^2/8 + (∫ v in (1/2:ℝ)..(2/3:ℝ),Real.log (3*(1-v))/v)/2)) := by
  let n (k : ℕ) := (2:ℕ)^k
  let a (k : ℕ) := n k-17
  let b (k : ℕ) := 2*n k
  let r (k : ℕ) := (2:ℕ)^(k/6)
  let v := Real.log (3/2)^2/8 + targetIntegral/2
  have growN : Tendsto n atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have div_grows : Tendsto (fun k : ℕ => k/6) atTop atTop := by
    apply tendsto_atTop.mpr
    intro t
    filter_upwards [eventually_ge_atTop (t*6)] with k hk
    exact (Nat.le_div_iff_mul_le (by decide)).mpr hk
  have growR : Tendsto r atTop atTop := growN.comp div_grows
  have growS : Tendsto (fun k => 2*r k) atTop atTop :=
    tendsto_atTop_mono (fun k => by omega) growR
  have denom : Tendsto (fun k : ℕ => (2:ℝ)^k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have ratio : Tendsto (fun k : ℕ => endpointSpan (a k) (b k)/(2:ℝ)^k) atTop (𝓝 1) := by
    have tiny : Tendsto (fun k : ℕ => 17/(2:ℝ)^k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop denom
    apply (show Tendsto (fun k : ℕ => 1+17/(2:ℝ)^k) atTop (𝓝 1)
      by simpa using (tendsto_const_nhds (x:=(1:ℝ))).add tiny).congr'
    filter_upwards [growN.eventually (eventually_ge_atTop 17)] with k hk
    dsimp only [endpointSpan,a,b]
    rw [Nat.cast_sub hk]
    simp only [n,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_mul]
    field_simp
    ring
  have lo := ratio.mul ((reference_limit.comp growR).sub (edge_limit.comp growR))
  have hi := ratio.mul ((reference_limit.comp growS).add (edge_limit.comp growR))
  rw [sub_zero,one_mul] at lo
  rw [add_zero,one_mul] at hi
  change Tendsto (fun k : ℕ => primeWeight (a k) (b k)/(2:ℝ)^k) atTop (𝓝 v)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  all_goals
    filter_upwards [growN.eventually (eventually_ge_atTop 34),growR.eventually (eventually_ge_atTop 16)]
      with k hn hr
    have split : n k=(r k)^6*2^(k%6) := by
      dsimp [n,r]
      rw [←pow_mul,←pow_add,Nat.mul_comm (k/6) 6,Nat.div_add_mod]
    have lower : (r k)^6≤n k := by rw [split]; exact Nat.le_mul_of_pos_right _ (by positivity)
    have upper : n k≤32*(r k)^6 := by
      rw [split,Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (show k%6≤5 by omega))
    have small : a k<b k := by dsimp [a,b]; omega
    have lt : (r k)^6<b k := by dsimp [b]; omega
    have bot : (r k)^6≤2*a k := by dsimp [a]; omega
    have top : b k≤64*(r k)^6 := by dsimp [b]; omega
    obtain ⟨lo',hi'⟩ := weight_sandwich hr small lt bot top
    have pos : 0<(2:ℝ)^k := by positivity
  · calc
      _ = (endpointSpan (a k) (b k)*(reference (r k)-edgeMass (r k)))/(2:ℝ)^k := by
        change (endpointSpan (a k) (b k)/(2:ℝ)^k)*(reference (r k)-edgeMass (r k))=_
        ring
      _ ≤ _ := (div_le_div_iff_of_pos_right pos).mpr lo'
  · calc
      _ ≤ (endpointSpan (a k) (b k)*(reference (2*r k)+edgeMass (r k)))/(2:ℝ)^k :=
        (div_le_div_iff_of_pos_right pos).mpr hi'
      _ = _ := by
        change _=(endpointSpan (a k) (b k)/(2:ℝ)^k)*(reference (2*r k)+edgeMass (r k))
        ring

end PairPrimeMeasure396

namespace FaultResonances396

private def rectangle (rows cols : List Nat) :=
  rows.flatMap (fun i => cols.map (fun j => (i,j)))

private theorem rectangle_size (rows cols : List Nat) :
    (rectangle rows cols).length = rows.length*cols.length := by
  induction rows with
  | nil => simp [rectangle]
  | cons a rows ih =>
    change ((cols.map (fun j => (a,j))) ++ rectangle rows cols).length = (rows.length+1)*cols.length
    simp [ih,Nat.add_mul,Nat.add_comm]

private def index (p h x : Nat) := (h*x/p,h*x%p)

private theorem index_injective (p h a b : Nat) (hh : 0<h)
    (eq : index p h a = index p h b) : a=b := by
  have q := congrArg Prod.fst eq
  have r := congrArg Prod.snd eq
  change h*a/p=h*b/p at q
  change h*a%p=h*b%p at r
  have base := Nat.div_add_mod (h*a) p
  rw [q,r,Nat.div_add_mod] at base
  exact Nat.eq_of_mul_eq_mul_left hh base.symm

/-- The number of integers with a near-integral rotation is bounded by counting
the quotient strips and the two endpoint intervals of admissible remainders.
This bound does not assume that the values being counted are primes. -/
theorem exceptional_count (p h X w : Nat) (hp : 0<p) (hh : 0<h) :
    ((List.range X).filter (fun x => decide (h*x%p≤w ∨ p≤h*x%p+w))).length ≤
      (h*X/p+1)*(2*(w+1)) := by
  let good := (List.range X).filter (fun x => decide (h*x%p≤w ∨ p≤h*x%p+w))
  let cols := List.range (w+1) ++ List.range' (p-w) (w+1)
  let box := rectangle (List.range (h*X/p+1)) cols
  have unique : (good.map (index p h)).Nodup := by
    apply List.pairwise_map.mpr
    have nodup : good.Nodup := (List.nodup_range (n:=X)).filter _
    exact nodup.imp (fun ab eq => ab (index_injective p h _ _ hh eq))
  have subset : good.map (index p h) ⊆ box := by
    intro pair member
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp member
    obtain ⟨xin, condition⟩ := List.mem_filter.mp hx
    have lt := List.mem_range.mp xin
    have xu := Nat.div_le_div_right (c:=p) (Nat.mul_le_mul_left h (Nat.le_of_lt lt))
    have residue := Nat.mod_lt (h*x) hp
    have inCols : h*x%p ∈ cols := by
      apply List.mem_append.mpr
      rcases of_decide_eq_true condition with low | high
      · exact Or.inl (List.mem_range.mpr (by omega))
      · apply Or.inr
        rw [List.mem_range'_1]
        omega
    apply List.mem_flatMap.mpr
    exact ⟨h*x/p, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨h*x%p,inCols,rfl⟩⟩
  have count := unique.length_le_of_subset subset
  have dim : box.length = (h*X/p+1)*(2*(w+1)) := by
    simp only [box, rectangle_size, List.length_range, cols, List.length_append, List.length_range']
    congr 1
    omega
  rw [dim,List.length_map] at count
  exact count

end FaultResonances396

namespace RotationBlocks396
open Finset

def hits (s L p q : ℕ) :=
  ((range L).filter (fun i => 2*(((s+i)*q)%p) < p)).card

private theorem slot_value (r p q d : ℕ) (hp : 0 < p) (hd : 0 < d) :
    (d*(r*q)/p)%d = (d*((r*q)%p))/p := by
  have decomp := Nat.div_add_mod (r*q) p
  have small : d*((r*q)%p)/p < d := (Nat.div_lt_iff_lt_mul hp).mpr
    ((Nat.mul_lt_mul_left hd).mpr (Nat.mod_lt _ hp))
  have repr : d*(r*q) = d*(r*q/p)*p + d*((r*q)%p) := by
    calc
      _ = d*(p*((r*q)/p)+(r*q)%p) := congrArg (d*·) decomp.symm
      _ = _ := by ring
  rw [repr,Nat.mul_comm (d*(r*q/p)) p,Nat.mul_add_div hp,Nat.mul_comm d (r*q/p),Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt small]

private theorem slot_comparison {p q d a s i : ℕ} (hp : 0 < p) (hi : i ≤ d)
    (close : d * Nat.dist (d*q) (a*p) ≤ p) :
    let j := d*((s+i)*q)/p
    let l := d*(s*q)/p+i*a
    j ≤ l+1 ∧ l ≤ j+1 := by
  have scaled := (Nat.mul_le_mul_right (Nat.dist (d*q) (a*p)) hi).trans close
  rw [←Nat.dist_mul_left] at scaled
  have asym : i*(d*q) ≤ i*(a*p)+p ∧ i*(a*p) ≤ i*(d*q)+p := by
    unfold Nat.dist at scaled
    omega
  let B := d*(s*q)
  have realnum : d*((s+i)*q)=B+i*(d*q) := by dsimp [B]; ring
  have ideal : (B+i*(a*p))/p=B/p+i*a := by
    rw [←Nat.mul_assoc,Nat.add_mul_div_right _ _ hp]
  change d*((s+i)*q)/p ≤ B/p+i*a+1 ∧ B/p+i*a ≤ d*((s+i)*q)/p+1
  rw [realnum,←ideal]
  constructor
  · have h : B+i*(d*q) ≤ (B+i*(a*p))+p := by omega
    simpa only [Nat.add_div_right _ hp] using Nat.div_le_div_right (c:=p) h
  · have h : B+i*(a*p) ≤ (B+i*(d*q))+p := by omega
    simpa only [Nat.add_div_right _ hp] using Nat.div_le_div_right (c:=p) h

private theorem slot_close_mod {j l d : ℕ} (hd : 0 < d) (jl : j ≤ l+1) (lj : l ≤ j+1)
    (safelo : 1 ≤ l%d) (safehi : l%d+1 < d) :
    j%d ≤ l%d+1 ∧ l%d ≤ j%d+1 := by
  have dl := Nat.div_add_mod l d
  have lower : l/d ≤ j/d := (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; omega)
  have upper : j/d < l/d+1 := (Nat.div_lt_iff_lt_mul hd).mpr (by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (l/d) d]; omega)
  have identical : j/d=l/d := by omega
  have dj := Nat.div_add_mod j d
  rw [identical] at dj
  omega

private theorem slot_injective {d a w : ℕ} (cop : d.Coprime a) {i j : ℕ} (hi : i < d) (hj : j < d)
    (h : (w+i*a)%d=(w+j*a)%d) : i=j := by
  have m : i*a ≡ j*a [MOD d] := Nat.ModEq.add_left_cancel' w h
  have result := Nat.ModEq.cancel_right_of_coprime cop m
  change i%d=j%d at result
  rwa [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at result

/-- A reduced Dirichlet approximant whose drift across one full period is at
most one grid cell gives an absolute, translation-independent block error. -/
theorem one_block {s p q d a : ℕ} (hp : 0 < p) (hd : 0 < d) (cop : d.Coprime a)
    (close : d*Nat.dist (d*q) (a*p) ≤ p) :
    2*hits s d p q ≤ d+10 ∧ d ≤ 2*hits s d p q+11 := by
  let good := (range d).filter (fun i => 2*(((s+i)*q)%p) < p)
  let bad := (range d).filter (fun i => ¬2*(((s+i)*q)%p) < p)
  let w := d*(s*q)/p
  let tag i := (w+i*a)%d
  let lows := range (d/2+3) ∪ Ico (d-2) d
  let highs := Ico (d/2-3) d ∪ range 2
  have total : good.card+bad.card=d := by
    rw [←card_range (n:=d)]
    exact card_filter_add_card_filter_not ..
  have pass : good.card ≤ lows.card := by
    apply card_le_card_of_injOn tag
    · intro i hit
      obtain ⟨hi,test⟩ := mem_filter.mp hit
      let j := d*((s+i)*q)/p
      let l := w+i*a
      have grid := slot_comparison (s:=s) hp (mem_range.mp hi).le close
      change j ≤ l+1 ∧ l ≤ j+1 at grid
      have val : j%d=d*(((s+i)*q)%p)/p := slot_value _ _ _ _ hp hd
      have did : 2*(j%d) < d := by
        have rounded := Nat.div_mul_le_self (d*(((s+i)*q)%p)) p
        have prod := (Nat.mul_lt_mul_left hd).mpr test
        rw [val]
        apply (Nat.mul_lt_mul_right hp).mp
        nlinarith only [rounded,prod]
      have lm := Nat.mod_lt l hd
      change l%d∈lows
      apply mem_union.mpr
      by_cases low : l%d < 1
      · exact Or.inl (mem_range.mpr (by omega))
      by_cases high : d ≤ l%d+1
      · exact Or.inr (mem_Ico.mpr ⟨by omega,lm⟩)
      have near := slot_close_mod hd grid.1 grid.2 (by omega) (by omega)
      exact Or.inl (mem_range.mpr (by omega))
    · intro i hi j hj eq
      exact slot_injective cop (mem_range.mp (mem_filter.mp hi).1)
        (mem_range.mp (mem_filter.mp hj).1) eq
  have fail : bad.card ≤ highs.card := by
    apply card_le_card_of_injOn tag
    · intro i hit
      obtain ⟨hi,test⟩ := mem_filter.mp hit
      let j := d*((s+i)*q)/p
      let l := w+i*a
      have grid := slot_comparison (s:=s) hp (mem_range.mp hi).le close
      change j ≤ l+1 ∧ l ≤ j+1 at grid
      have val : j%d=d*(((s+i)*q)%p)/p := slot_value _ _ _ _ hp hd
      have did : d < 2*(j%d+1) := by
        have b := (Nat.div_lt_iff_lt_mul hp).mp
          (show d*(((s+i)*q)%p)/p < d*(((s+i)*q)%p)/p+1 by omega)
        have prod := Nat.mul_le_mul_left d (show p ≤ 2*(((s+i)*q)%p) by omega)
        rw [val]
        apply (Nat.mul_lt_mul_right hp).mp
        nlinarith only [b,prod]
      have lm := Nat.mod_lt l hd
      change l%d∈highs
      apply mem_union.mpr
      by_cases low : l%d < 1
      · exact Or.inr (mem_range.mpr (by omega))
      by_cases high : d ≤ l%d+1
      · exact Or.inl (mem_Ico.mpr ⟨by omega,lm⟩)
      have near := slot_close_mod hd grid.1 grid.2 (by omega) (by omega)
      exact Or.inl (mem_Ico.mpr ⟨by omega,lm⟩)
    · intro i hi j hj eq
      exact slot_injective cop (mem_range.mp (mem_filter.mp hi).1)
        (mem_range.mp (mem_filter.mp hj).1) eq
  have countL : lows.card ≤ d/2+5 := by
    apply (card_union_le ..).trans
    rw [card_range,Nat.card_Ico]
    omega
  have countH : highs.card ≤ d-d/2+5 := by
    apply (card_union_le ..).trans
    rw [card_range,Nat.card_Ico]
    omega
  change 2*good.card ≤ d+10 ∧ d ≤ 2*good.card+11
  omega

theorem hits_le_length (s L p q : ℕ) : hits s L p q ≤ L :=
  (card_filter_le ..).trans_eq (card_range L)

theorem hits_add (s L M p q : ℕ) :
    hits s (L+M) p q = hits s L p q + hits (s+L) M p q := by
  classical
  simp only [hits,card_filter,sum_range_add,Nat.add_assoc]

private theorem full_blocks {p q d a : ℕ} (hp : 0 < p) (hd : 0 < d) (cop : d.Coprime a)
    (close : d*Nat.dist (d*q) (a*p) ≤ p) (s u : ℕ) :
    2*hits s (u*d) p q ≤ u*d+10*u ∧ u*d ≤ 2*hits s (u*d) p q+11*u := by
  induction u with
  | zero => simp [hits]
  | succ u ih =>
    rw [Nat.succ_mul u d,hits_add]
    have block := one_block (s:=s+u*d) hp hd cop close
    omega

/-- Uniform half-interval discrepancy for arbitrary translates and lengths. -/
theorem interval_bounds {p q d a H Q : ℕ} (hp : 0 < p) (hd : 0 < d) (hH : 0 < H)
    (Hle : H ≤ d) (dle : d ≤ Q) (cop : d.Coprime a) (close : d*Nat.dist (d*q) (a*p) ≤ p)
    (s L : ℕ) :
    2*hits s L p q ≤ L+11*(L/H)+2*Q ∧ L ≤ 2*hits s L p q+11*(L/H)+2*Q := by
  have blocks := full_blocks hp hd cop close s (L/d)
  have chunks : L/d*d+L%d=L := by rw [Nat.mul_comm]; exact Nat.div_add_mod L d
  have tail := hits_le_length (s+L/d*d) (L%d) p q
  have split : hits s (L/d*d) p q + hits (s+L/d*d) (L%d) p q = hits s L p q := by
    rw [←hits_add,chunks]
  have tailLen := Nat.mod_lt L hd
  have divBound : L/d ≤ L/H := Nat.div_le_div_left Hle hH
  omega

end RotationBlocks396

namespace RotationApprox396

/-- A natural numerator and a reduced small denominator for a rational rotation.
The estimate is stated in the integer units used by the cofactor digit test. -/
theorem approx {p q Q : ℕ} (hp : 0 < p) (pq : p ≤ q) (hQ : 0 < Q) :
    ∃ d a : ℕ, 0 < d ∧ d ≤ Q ∧ d.Coprime a ∧ Q*Nat.dist (d*q) (a*p) ≤ p := by
  obtain ⟨v,err,den⟩ := Real.exists_rat_abs_sub_le_and_den_le ((q:ℝ)/p) hQ
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp
  have dd : 0 < (v.den:ℝ) := by exact_mod_cast v.pos
  have qq : 0 < (Q:ℝ)+1 := by positivity
  rw [Rat.cast_def,le_div_iff₀ (mul_pos qq dd)] at err
  have diff : (v.den:ℝ)*q-(v.num:ℝ)*p = ((q:ℝ)/p-(v.num:ℝ)/v.den)*(p*v.den) := by
    field_simp
  have cross : |(v.den:ℝ)*q-(v.num:ℝ)*p| * ((Q:ℝ)+1) ≤ p := by
    rw [diff,abs_mul,abs_of_pos (mul_pos pp dd)]
    linarith only [mul_le_mul_of_nonneg_right err pp.le]
  have cross1 : (v.den:ℝ)*q-(v.num:ℝ)*p ≤ p := by
    have ea : |(v.den:ℝ)*q-(v.num:ℝ)*p| ≤ |(v.den:ℝ)*q-(v.num:ℝ)*p| * ((Q:ℝ)+1) := by
      nlinarith only [mul_nonneg (abs_nonneg ((v.den:ℝ)*q-(v.num:ℝ)*p)) (Nat.cast_nonneg (α:=ℝ) Q)]
    exact (le_abs_self _).trans (ea.trans cross)
  have posNum : 0 ≤ v.num := by
    by_contra! neg
    have negR : (v.num:ℝ) < 0 := by exact_mod_cast neg
    have hd1 : 1 ≤ (v.den:ℝ) := by exact_mod_cast v.pos
    have pqR : (p:ℝ) ≤ q := by exact_mod_cast pq
    nlinarith only [cross1,mul_lt_mul_of_pos_right negR pp,
      mul_le_mul_of_nonneg_right hd1 (Nat.cast_nonneg (α:=ℝ) q),pqR]
  have nc : (v.num.natAbs:ℝ) = (v.num:ℝ) := by rw [Nat.cast_natAbs,abs_of_nonneg posNum]
  have castDist (x y : ℕ) : (Nat.dist x y : ℝ) = |(x:ℝ)-y| := by
    by_cases h : x ≤ y
    · have xy : (x:ℝ) ≤ (y:ℝ) := by exact_mod_cast h
      simp only [Nat.dist,Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,
        abs_of_nonpos (sub_nonpos.mpr xy)]
      ring
    · have h' : y ≤ x := by omega
      have yx : (y:ℝ) ≤ (x:ℝ) := by exact_mod_cast h'
      simp only [Nat.dist,Nat.sub_eq_zero_of_le h',Nat.add_zero,Nat.cast_sub h',
        abs_of_nonneg (sub_nonneg.mpr yx)]
  refine ⟨v.den,v.num.natAbs,v.pos,den,v.reduced.symm,?_⟩
  have crossQ : (Q:ℝ)* |(v.den:ℝ)*q-(v.num:ℝ)*p| ≤ p := by
    nlinarith only [cross,abs_nonneg ((v.den:ℝ)*q-(v.num:ℝ)*p)]
  exact_mod_cast (show (Q:ℝ)*(Nat.dist (v.den*q) (v.num.natAbs*p):ℝ) ≤ (p:ℝ) by
    rw [castDist,Nat.cast_mul,Nat.cast_mul,nc]
    exact crossQ)

/-- A nearby integer multiple forces the residue into one of the two edge arcs. -/
theorem edge_of_dist {n a p w : ℕ} (_hp : 0 < p) (bound : Nat.dist n (a*p) ≤ w) :
    n%p ≤ w ∨ p ≤ n%p+w := by
  have dec := Nat.div_add_mod n p
  unfold Nat.dist at bound
  by_cases h : a ≤ n/p
  · have order := Nat.mul_le_mul_right p h
    rw [Nat.mul_comm (n/p) p] at order
    omega
  · have order := Nat.mul_le_mul_right p (show n/p+1 ≤ a by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (n/p) p] at order
    omega

def regular (p q H Q : ℕ) : Prop := ∀ h, 0 < h → h ≤ H →
  ¬(h*q%p ≤ p/Q ∨ p ≤ h*q%p+p/Q)

/-- Excluding just the first H resonances gives uniform cancellation for every
translated interval of cofactors. -/
theorem interval_of_regular {p q H Q : ℕ} (hp : 0 < p) (pq : p ≤ q)
    (hH : 0 < H) (hQ : 0 < Q) (reg : regular p q H Q) (s L : ℕ) :
    2*RotationBlocks396.hits s L p q ≤ L+11*(L/H)+2*Q ∧
    L ≤ 2*RotationBlocks396.hits s L p q+11*(L/H)+2*Q := by
  obtain ⟨d,a,hd,dQ,cop,est⟩ := approx hp pq hQ
  have large : H < d := by
    by_contra! small
    have b : Nat.dist (d*q) (a*p) ≤ p/Q := (Nat.le_div_iff_mul_le hQ).mpr
      (by simpa only [Nat.mul_comm Q] using est)
    exact reg d hd small (edge_of_dist hp b)
  exact RotationBlocks396.interval_bounds hp hd hH large.le dQ cop
    ((Nat.mul_le_mul_right _ dQ).trans est) s L

end RotationApprox396

namespace JointRotation396
open Finset RotationBlocks396

def joint (s L p q : ℕ) : ℕ :=
  ((range L).filter (fun i => 2*(((s+i)*q)%p) < p ∧ 2*(((s+i)*p)%q) < q)).card

def idx (r p q : ℕ) : ℕ := (2*(r*p))/q

private theorem idx_mono {r t : ℕ} (p q : ℕ) (h : r ≤ t) : idx r p q ≤ idx t p q :=
  Nat.div_le_div_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right p h))

private theorem gate {r p q : ℕ} (hq : 0 < q) : 2*((r*p)%q) < q ↔ idx r p q%2=0 := by
  have dec := Nat.div_add_mod (r*p) q
  have eqn : 2*(r*p) = q*(2*((r*p)/q))+2*((r*p)%q) := by
    calc
      _ = 2*(q*((r*p)/q)+(r*p)%q) := congrArg (2*·) dec.symm
      _ = _ := by ring
  have small : 2*((r*p)%q)/q < 2 := (Nat.div_lt_iff_lt_mul hq).mpr
    ((Nat.mul_lt_mul_left (by decide : 0 < 2)).mpr (Nat.mod_lt _ hq))
  rw [idx,eqn,Nat.mul_add_div hq,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt small,
    Nat.div_eq_zero_iff_lt hq]

theorem joint_le (s L p q : ℕ) : joint s L p q ≤ L := (card_filter_le ..).trans_eq (card_range L)

private theorem joint_add (s L M p q : ℕ) :
    joint s (L+M) p q = joint s L p q+joint (s+L) M p q := by
  classical
  simp only [joint,card_filter,sum_range_add,Nat.add_assoc]

private theorem constant_block {s L p q : ℕ} (hq : 0 < q) (he : idx s p q = idx (s+L) p q) :
    (joint s L p q = hits s L p q ∧ hits s L q p = L) ∨
    (joint s L p q = 0 ∧ hits s L q p = 0) := by
  have idxeq (i : ℕ) (hi : i ∈ range L) : idx (s+i) p q = idx s p q := by
    have h1 := idx_mono p q (show s ≤ s+i by omega)
    have h2 := idx_mono p q (Nat.add_le_add_left (mem_range.mp hi).le s)
    omega
  by_cases pass : idx s p q%2=0
  · left
    have allPass (i : ℕ) (hi : i ∈ range L) : 2*(((s+i)*p)%q) < q :=
      (gate hq).mpr (by rw [idxeq i hi]; exact pass)
    constructor
    · unfold joint hits
      congr 1
      ext i
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,allPass i h.1⟩⟩
    · unfold hits
      rw [filter_true_of_mem allPass,card_range]
  · right
    have noPass (i : ℕ) (hi : i ∈ range L) : ¬2*(((s+i)*p)%q) < q := by
      rw [gate hq,idxeq i hi]
      exact pass
    constructor
    · unfold joint
      rw [card_eq_zero,filter_eq_empty_iff]
      exact fun i hi h => noPass i hi h.2
    · unfold hits
      rw [card_eq_zero,filter_eq_empty_iff]
      exact noPass

private theorem chunk {s p q d a : ℕ} (hp : 0 < p) (hq : 0 < q) (hd : 0 < d)
    (cop : d.Coprime a) (close : d*Nat.dist (d*q) (a*p) ≤ p) :
    let E := 11+2*d*(idx (s+d) p q-idx s p q)
    2*joint s d p q ≤ hits s d q p+E ∧ hits s d q p ≤ 2*joint s d p q+E := by
  dsimp only
  by_cases flat : idx s p q = idx (s+d) p q
  · rcases constant_block hq flat with pass | fail
    · rw [pass.1,pass.2,←flat,Nat.sub_self,Nat.mul_zero,Nat.add_zero]
      have b := one_block (s:=s) hp hd cop close
      omega
    · rw [fail.1,fail.2]
      omega
  · have mon := idx_mono p q (show s ≤ s+d by omega)
    have diff : 1 ≤ idx (s+d) p q-idx s p q := by omega
    have major := Nat.mul_le_mul_left (2*d) diff
    rw [Nat.mul_one] at major
    have j := joint_le s d p q
    have h := hits_le_length s d q p
    omega

private theorem chunks {p q d a : ℕ} (hp : 0 < p) (hq : 0 < q) (hd : 0 < d)
    (cop : d.Coprime a) (close : d*Nat.dist (d*q) (a*p) ≤ p) (s u : ℕ) :
    let E := 11*u+2*d*(idx (s+u*d) p q-idx s p q)
    2*joint s (u*d) p q ≤ hits s (u*d) q p+E ∧ hits s (u*d) q p ≤ 2*joint s (u*d) p q+E := by
  dsimp only
  induction u with
  | zero => simp [joint,hits]
  | succ u ih =>
    rw [Nat.succ_mul u d,joint_add,hits_add,←Nat.add_assoc s]
    have h := chunk (s:=s+u*d) hp hq hd cop close
    dsimp only at h
    have mon := idx_mono p q (show s ≤ s+u*d by omega)
    have more := idx_mono p q (show s+u*d ≤ s+u*d+d by omega)
    have telesc : 2*d*(idx (s+u*d) p q-idx s p q) + 2*d*(idx (s+u*d+d) p q-idx (s+u*d) p q) =
        2*d*(idx (s+u*d+d) p q-idx s p q) := by
      rw [←Nat.mul_add]
      congr 1
      omega
    omega

theorem compare_gate {p q d a H Q : ℕ} (hp : 0 < p) (hq : 0 < q) (hd : 0 < d)
    (hH : 0 < H) (Hle : H ≤ d) (dQ : d ≤ Q)
    (cop : d.Coprime a) (close : d*Nat.dist (d*q) (a*p) ≤ p) (s L : ℕ) :
    let E := 11*(L/H)+2*Q*((2*L*p)/q+1)+2*Q
    2*joint s L p q ≤ hits s L q p+E ∧ hits s L q p ≤ 2*joint s L p q+E := by
  dsimp only
  have b := chunks hp hq hd cop close s (L/d)
  dsimp only at b
  have total : L/d*d+L%d=L := by rw [Nat.mul_comm]; exact Nat.div_add_mod L d
  have small := Nat.mod_lt L hd
  have jtail := joint_le (s+L/d*d) (L%d) p q
  have htail := hits_le_length (s+L/d*d) (L%d) q p
  have js : joint s (L/d*d) p q + joint (s+L/d*d) (L%d) p q = joint s L p q := by
    rw [←joint_add,total]
  have hs : hits s (L/d*d) q p + hits (s+L/d*d) (L%d) q p = hits s L q p := by
    rw [←hits_add,total]
  have order := idx_mono p q (show s+L/d*d ≤ s+L by omega)
  have adv : idx (s+L) p q ≤ idx s p q+(2*L*p)/q+1 := by
    have eqn : 2*((s+L)*p)=2*(s*p)+2*L*p := by ring
    rw [idx,idx,eqn,Nat.add_div hq]
    split <;> omega
  have diffBound : idx (s+(L/d)*d) p q-idx s p q ≤ (2*L*p)/q+1 :=
    Nat.sub_le_iff_le_add.mpr (by simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using order.trans adv)
  have coeff := Nat.mul_le_mul (Nat.mul_le_mul_left 2 dQ) diffBound
  have divBound : L/d ≤ L/H := Nat.div_le_div_left Hle hH
  omega

theorem slow {p q : ℕ} (hp : 0 < p) (pq : p ≤ q) (s L : ℕ) :
    let D := q/p
    2*hits s L q p ≤ L+11*(L/D)+2*D ∧ L ≤ 2*hits s L q p+11*(L/D)+2*D := by
  have hd := Nat.div_pos pq hp
  have le := Nat.div_mul_le_self q p
  have dist : Nat.dist (q/p*p) (1*q) = q%p := by
    have du := Nat.div_add_mod q p
    rw [Nat.mul_comm p (q/p)] at du
    unfold Nat.dist
    rw [Nat.one_mul]
    omega
  have close : q/p*Nat.dist (q/p*p) (1*q) ≤ q := by
    rw [dist]
    exact (Nat.mul_le_mul_left _ (Nat.mod_lt q hp).le).trans le
  exact interval_bounds (hp.trans_le pq) hd hd le_rfl le_rfl (Nat.coprime_one_right _) close s L

/-- Simultaneous digit tests over a translated interval. Every term in the
error bound is uniform in the starting cofactor. -/
theorem regular_joint {p q H Q : ℕ} (hp : 0 < p) (pq : p ≤ q)
    (hH : 0 < H) (hQ : 0 < Q) (reg : RotationApprox396.regular p q H Q) (s L : ℕ) :
    let E := 2*(11*(L/H)+2*Q*((2*L*p)/q+1)+2*Q)+11*(L/(q/p))+2*(q/p)
    4*joint s L p q ≤ L+E ∧ L ≤ 4*joint s L p q+E := by
  obtain ⟨d,a,hd,dQ,cop,est⟩ := RotationApprox396.approx hp pq hQ
  have large : H < d := by
    by_contra! small
    have b : Nat.dist (d*q) (a*p) ≤ p/Q := (Nat.le_div_iff_mul_le hQ).mpr
      (by simpa only [Nat.mul_comm Q] using est)
    exact reg d hd small (RotationApprox396.edge_of_dist hp b)
  have j := compare_gate hp (hp.trans_le pq) hd hH large.le dQ cop
    ((Nat.mul_le_mul_right _ dQ).trans est) s L
  have d := slow hp pq s L
  dsimp only at j d ⊢
  omega

end JointRotation396

namespace RotationResonanceWeight396
open Finset

def bad (p h Q x : ℕ) : Prop := p ≤ x ∧ (h*x%p ≤ p/Q ∨ p ≤ h*x%p+p/Q)
instance (p h Q x : ℕ) : Decidable (bad p h Q x) := by unfold bad; infer_instance
noncomputable def term (p h Q x : ℕ) : ℝ := if bad p h Q x then (x:ℝ)⁻¹ else 0

private theorem card_bound (p h Q T : ℕ) (hp : 0 < p) (hh : 0 < h) :
    ((Ico T (2*T)).filter (bad p h Q)).card ≤ (h*(2*T)/p+1)*(2*(p/Q+1)) := by
  let hits := (List.range (2*T)).filter (fun x => decide (h*x%p ≤ p/Q ∨ p ≤ h*x%p+p/Q))
  have sub : ((Ico T (2*T)).filter (bad p h Q)) ⊆ hits.toFinset := by
    intro x hx
    obtain ⟨mem,hit⟩ := mem_filter.mp hx
    apply List.mem_toFinset.mpr
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (mem_Ico.mp mem).2,decide_eq_true hit.2⟩
  exact (card_le_card sub).trans ((List.toFinset_card_le (l:=hits)).trans
    (FaultResonances396.exceptional_count p h (2*T) (p/Q) hp hh))

private theorem block {p h Q T : ℕ} (hp : 0 < p) (hh : 0 < h) (hQ : 0 < Q) (hT : 0 < T) :
    ∑ x ∈ Ico T (2*T), term p h Q x ≤ 4*((h:ℝ)+1)*((Q:ℝ)⁻¹+(p:ℝ)⁻¹) := by
  classical
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp
  have qq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have tt : 0 < (T:ℝ) := by exact_mod_cast hT
  by_cases possible : p ≤ 2*T
  · let ds := (Ico T (2*T)).filter (bad p h Q)
    have count : (ds.card:ℝ) ≤ (↑(h*(2*T)/p)+1)*(2*(↑(p/Q)+1)) := by
      exact_mod_cast card_bound p h Q T hp hh
    have row : (↑(h*(2*T)/p):ℝ)*(p:ℝ) ≤ (h:ℝ)*(2*T) := by exact_mod_cast Nat.div_mul_le_self (h*(2*T)) p
    have col : (↑(p/Q):ℝ)*(Q:ℝ) ≤ p := by exact_mod_cast Nat.div_mul_le_self p Q
    have can : (p:ℝ) ≤ 2*T := by exact_mod_cast possible
    have est1 : (↑(h*(2*T)/p):ℝ)+1 ≤ 2*((h:ℝ)+1)*T/p := by
      apply (le_div_iff₀ pp).mpr
      linarith only [row,can]
    have est2 : 2*((↑(p/Q):ℝ)+1) ≤ 2*((p:ℝ)/Q+1) := by
      have y := (le_div_iff₀ qq).mpr col
      linarith
    have invBound : ∑ x ∈ ds, (x:ℝ)⁻¹ ≤ ∑ _x ∈ ds, (T:ℝ)⁻¹ := by
      apply sum_le_sum
      intro x hx
      exact inv_anti₀ tt (by exact_mod_cast (mem_Ico.mp (mem_filter.mp hx).1).1)
    calc
      _ = ∑ x∈ds, (x:ℝ)⁻¹ := by rw [sum_filter]; rfl
      _ ≤ (ds.card:ℝ)*(T:ℝ)⁻¹ := by simpa using invBound
      _ ≤ (2*((h:ℝ)+1)*T/p)*(2*((p:ℝ)/Q+1))*(T:ℝ)⁻¹ := by
        apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr tt.le)
        exact count.trans (mul_le_mul est1 est2 (by positivity) (by positivity))
      _ = _ := by field_simp; ring
  · have zero : ∑ x ∈ Ico T (2*T), term p h Q x = 0 := by
      apply sum_eq_zero
      intro x hx
      have no : ¬bad p h Q x := fun h => possible (h.1.trans (mem_Ico.mp hx).2.le)
      simp [term,no]
    rw [zero]
    positivity

/-- Uniformly over a prime p, the reciprocal mass of all resonant larger
integers in the first k dyadic bands costs O_h(k/Q+k/p). -/
theorem reciprocal_bound {p h Q : ℕ} (hp : 0 < p) (hh : 0 < h) (hQ : 0 < Q) (k : ℕ) :
    ∑ x ∈ Ico 1 (2^k), term p h Q x ≤ (k:ℝ)*(4*((h:ℝ)+1)*((Q:ℝ)⁻¹+(p:ℝ)⁻¹)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have pos : 1 ≤ (2:ℕ)^k := Nat.one_le_pow k 2 (by decide)
    have ext : (2:ℕ)^k ≤ 2*(2^k) := by omega
    rw [pow_succ, Nat.mul_comm (2^k) 2, ←sum_Ico_consecutive _ pos ext, Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ih (block hp hh hQ (by positivity))

end RotationResonanceWeight396

namespace RotationResonanceWeight396
open Finset RotationApprox396

noncomputable def badMass (p H Q : ℕ) (S : Finset ℕ) : ℝ := by
  classical
  exact ∑ x∈S, if regular p x H Q then 0 else (x:ℝ)⁻¹

/-- Union of all resonances of order at most H. It is enough to sum over
arbitrary integers, so no distribution theorem for primes in progressions
enters this bound. -/
theorem all_resonances {p H Q k : ℕ} {S : Finset ℕ} (hp : 0 < p) (hQ : 0 < Q)
    (support : ∀ q ∈ S, p ≤ q ∧ q < 2^k) :
    badMass p H Q S ≤ (4*(H:ℝ)*(H+1))*k*((Q:ℝ)⁻¹+(p:ℝ)⁻¹) := by
  classical
  have tn (q h : ℕ) : 0 ≤ term p h Q q := by unfold term; split <;> positivity
  unfold badMass
  calc
    _ ≤ ∑ q∈S, ∑ h∈Icc 1 H, term p h Q q := by
      apply sum_le_sum
      intro q hq
      by_cases good : regular p q H Q
      · rw [if_pos good]
        exact sum_nonneg (fun h _ => tn q h)
      · rw [if_neg good]
        unfold regular at good
        push Not at good
        obtain ⟨h,pos,le,hit⟩ := good
        have b : bad p h Q q := ⟨(support q hq).1,hit⟩
        have more := single_le_sum (f:=fun h => term p h Q q) (fun h _ => tn q h)
          (mem_Icc.mpr ⟨pos,le⟩)
        simpa only [term,if_pos b] using more
    _ = ∑ h∈Icc 1 H, ∑ q∈S, term p h Q q := sum_comm
    _ ≤ ∑ h∈Icc 1 H, ∑ q∈Ico 1 (2^k), term p h Q q := by
      apply sum_le_sum
      intro h hh
      apply sum_le_sum_of_subset_of_nonneg
      · intro q hq
        exact mem_Ico.mpr ⟨hp.trans_le (support q hq).1,(support q hq).2⟩
      · exact fun q _ _ => tn q h
    _ ≤ ∑ _h∈Icc 1 H, (k:ℝ)*(4*((H:ℝ)+1)*((Q:ℝ)⁻¹+(p:ℝ)⁻¹)) := by
      apply sum_le_sum
      intro h hh
      obtain ⟨lo,hi⟩ := mem_Icc.mp hh
      have realHi : (h:ℝ) ≤ H := by exact_mod_cast hi
      apply (reciprocal_bound hp lo hQ k).trans
      gcongr
    _ = _ := by simp [Nat.card_Icc]; ring

end RotationResonanceWeight396

namespace PairNarrow396
open Finset Real DyadicPairMertens396

noncomputable def mass (S : Finset ℕ) : ℝ := ∑ q∈S, (q:ℝ)⁻¹

private theorem window {C : ℝ} (unif : ∀ a b : ℕ, 1 < a → a ≤ b → b ≤ a^2 →
    |primeRecipWindow a b-(Real.log (Real.log b)-Real.log (Real.log a))| ≤ C/Real.log a)
    {F a b : ℕ} (ha : 1 < a) (hab : a ≤ b) (haF : b ≤ F*a) (hF : 0 < F)
    (sq : b ≤ a^2) : primeRecipWindow a b ≤ (C+Real.log F)/Real.log a := by
  have A : (1:ℝ) < a := by exact_mod_cast ha
  have ap : (0:ℝ) < a := zero_lt_one.trans A
  have fpos : (0:ℝ) < F := by exact_mod_cast hF
  have ab : (a:ℝ) ≤ b := by exact_mod_cast hab
  have bp := ap.trans_le ab
  have lga := Real.log_pos A
  have lgb := Real.log_pos (A.trans_le ab)
  have logbound := Real.log_le_log bp (show (b:ℝ) ≤ F*a by exact_mod_cast haF)
  rw [Real.log_mul fpos.ne' ap.ne'] at logbound
  have l := Real.log_le_sub_one_of_pos (div_pos lgb lga)
  rw [Real.log_div lgb.ne' lga.ne'] at l
  have d : Real.log (Real.log b)-Real.log (Real.log a) ≤ Real.log F/Real.log a := by
    apply l.trans
    apply (le_div_iff₀ lga).mpr
    rw [sub_mul,one_mul,div_mul_cancel₀ _ lga.ne']
    linarith
  have w := (abs_le.mp (unif a b ha hab sq)).2
  rw [add_div]
  linarith

/-- Every collection of primes contained in a multiplicatively narrow
interval has uniformly vanishing mass as its left endpoint tends to infinity. -/
theorem narrow_mass :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset ℕ) (A F : ℕ), 1 < A → 0 < F → 2*F ≤ A →
      (∀ q∈S, A < q ∧ q.Prime) → (∀ x∈S, ∀ y∈S, x ≤ F*y) →
      mass S ≤ (C+Real.log (2*F:ℕ))/Real.log A := by
  obtain ⟨C,hC,unif⟩ := reciprocal_window_bound
  refine ⟨C,hC,?_⟩
  intro S A F ha hF fA spec diam
  have aa : (1:ℝ) < A := by exact_mod_cast ha
  have posF : 0 ≤ Real.log (2*F:ℕ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*F by omega))
  by_cases non : S.Nonempty
  · let m := S.min' non
    let a := m-1
    let b := S.max' non
    have hm := spec m (min'_mem S non)
    have am : A ≤ a := by dsimp [a]; omega
    have ma : m ≤ 2*a := by dsimp [a]; omega
    have mn : a < m := by dsimp [a]; omega
    have mb : m ≤ b := le_max' S m (min'_mem S non)
    have ba : b ≤ (2*F)*a := by
      calc
        b ≤ F*m := diam b (max'_mem S non) m (min'_mem S non)
        _ ≤ F*(2*a) := Nat.mul_le_mul_left F ma
        _ = _ := by ring
    have sub : S ⊆ (Ioc a b).filter Nat.Prime := by
      intro q hq
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨mn.trans_le (min'_le S q hq),le_max' S q hq⟩,(spec q hq).2⟩
    have subsum : mass S ≤ primeRecipWindow a b :=
      sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by positivity)
    have h := window unif (ha.trans_le am) (mn.le.trans mb) ba (by omega)
      (ba.trans (by simpa [pow_two] using Nat.mul_le_mul_right a (fA.trans am)))
    exact (subsum.trans h).trans (div_le_div_of_nonneg_left (add_nonneg hC posF) (Real.log_pos aa)
      (Real.log_le_log (zero_lt_one.trans aa) (by exact_mod_cast am)))
  · rw [not_nonempty_iff_eq_empty.mp non]
    simp only [mass,sum_empty]
    exact div_nonneg (add_nonneg hC posF) (Real.log_pos aa).le

end PairNarrow396

namespace PairBoundary396
open Finset PairNarrow396 PairPrimeMeasure396 DyadicPairMoment396 Real

def nearGap (p q Q : ℕ) : Prop := q < Q^2*p
def nearCap (p q Q N : ℕ) : Prop := N < Q^2*(p*q)
def nearSquare (q Q N : ℕ) : Prop := q^2 < 2*(2*N) ∧ N < Q*q^2
instance (p q Q : ℕ) : Decidable (nearGap p q Q) := by unfold nearGap; infer_instance
instance (p q Q N : ℕ) : Decidable (nearCap p q Q N) := by unfold nearCap; infer_instance
instance (q Q N : ℕ) : Decidable (nearSquare q Q N) := by unfold nearSquare; infer_instance

def row (N p r : ℕ) : Finset ℕ :=
  (outerBand r).filter (fun q => (p,q)∈supportedPairs (N-17) (2*N))

theorem specs {a b : ℕ} {x : ℕ×ℕ} (h : x∈supportedPairs a b) :
    2*a < x.1^3 ∧ x.1*x.2 < b ∧ x.1 < x.2 ∧ x.1.Prime ∧ x.2.Prime := by
  obtain ⟨pair,cube,prod⟩ := mem_filter.mp h
  obtain ⟨both,order⟩ := mem_filter.mp pair
  obtain ⟨hp,hq⟩ := mem_product.mp both
  exact ⟨cube,prod,order,(mem_filter.mp hp).2.1,(mem_filter.mp hq).2.1⟩

theorem covers {r N : ℕ} (hr : 0 < r) (bot : r^6 ≤ 2*(N-17)) (top : 2*N ≤ 64*r^6)
    {x : ℕ×ℕ} (hx : x∈supportedPairs (N-17) (2*N)) : x.1∈outerBand r ∧ x.2∈outerBand r := by
  obtain ⟨cube,prod,order,pp,qp⟩ := specs hx
  have rb : r^2 < x.1 := by
    by_contra! h
    have sq := Nat.pow_le_pow_left h 3
    rw [←pow_mul] at sq
    change x.1^3 ≤ r^6 at sq
    omega
  have hi : x.2 ≤ 64*r^4 := by
    apply (Nat.mul_le_mul_left_iff (pow_pos hr 2)).mp
    calc
      _ ≤ x.1*x.2 := Nat.mul_le_mul_right _ rb.le
      _ ≤ 64*r^6 := prod.le.trans top
      _ = _ := by ring
  exact ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨rb,order.le.trans hi⟩,pp⟩,
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨rb.trans order,hi⟩,qp⟩⟩

private theorem wide_mass (C : ℝ) (nn : 0 ≤ C)
    (narrow : ∀ (S : Finset ℕ) (A F : ℕ), 1 < A → 0 < F → 2*F ≤ A →
      (∀ q∈S, A < q ∧ q.Prime) → (∀ x∈S, ∀ y∈S, x ≤ F*y) →
      mass S ≤ (C+Real.log (2*F:ℕ))/Real.log A)
    (r : ℕ) (hr : 128 ≤ r) : mass (outerBand r) ≤ 2*(C+1) := by
  let P := outerBand r
  have rp : 0 < r := by omega
  have a : 1 < r^2 := by nlinarith
  have f : 2*(64*r) ≤ r^2 := by nlinarith only [Nat.mul_le_mul_right r hr]
  have al : 1 ≤ Real.log (r^2:ℕ) := by
    have b : Real.exp 1 ≤ (r^2:ℕ) := by
      apply Real.exp_one_lt_three.le.trans
      exact_mod_cast (show 3 ≤ r^2 by nlinarith)
    simpa using Real.log_le_log (Real.exp_pos 1) b
  have posLog : 0 < Real.log (r^2:ℕ) := by linarith
  have size : (C+Real.log (2*(64*r):ℕ))/Real.log (r^2:ℕ) ≤ C+1 := by
    have b := Real.log_le_log (show (0:ℝ)<(2*(64*r):ℕ) by positivity)
      (show ((2*(64*r):ℕ):ℝ) ≤ (r^2:ℕ) by exact_mod_cast f)
    apply (div_le_iff₀ posLog).mpr
    nlinarith only [b,mul_le_mul_of_nonneg_left al nn]
  have spec {q : ℕ} (hq : q∈P) : r^2 < q ∧ q.Prime :=
    ⟨(mem_Ioc.mp (mem_filter.mp hq).1).1,(mem_filter.mp hq).2⟩
  have left := narrow (P.filter (fun q => q ≤ r^3)) (r^2) (64*r) a (by omega) f
    (fun q hq => spec (mem_filter.mp hq).1) (by
      intro x hx y hy
      obtain ⟨_,up⟩ := mem_filter.mp hx
      have bot := (spec (mem_filter.mp hy).1).1.le
      have h := Nat.mul_le_mul_left r bot
      nlinarith only [h,up,Nat.zero_le (r*y)])
  have right := narrow (P.filter (fun q => ¬q ≤ r^3)) (r^2) (64*r) a (by omega) f
    (fun q hq => spec (mem_filter.mp hq).1) (by
      intro x hx y hy
      have up := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hx).1).1).2
      have bot := Nat.le_of_not_ge (mem_filter.mp hy).2
      have h := Nat.mul_le_mul_left (64*r) bot
      nlinarith only [h,up])
  have split : mass P = mass (P.filter (fun q => q ≤ r^3)) + mass (P.filter (fun q => ¬q ≤ r^3)) := by
    rw [mass,mass,mass,sum_filter_add_sum_filter_not]
  change mass P ≤ _
  rw [split]
  linarith

/-- Uniform bounds for the full prime square and for each of the three
geometric strips in a fixed outer row. -/
theorem boundaries :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ r : ℕ, 128 ≤ r → mass (outerBand r) ≤ 2*(C+1)) ∧
    ∀ {N p r Q : ℕ}, 128 ≤ r → 0 < p → 0 < Q → 8*Q^2 ≤ r^2 →
    let S := row N p r
    let e := (C+Real.log (8*Q^2:ℕ))/Real.log (r^2:ℕ)
    mass (S.filter (fun q => nearGap p q Q)) ≤ e ∧
    mass (S.filter (fun q => nearCap p q Q N)) ≤ e ∧
    mass (S.filter (fun q => nearSquare q Q N)) ≤ e := by
  obtain ⟨C,nn,narrow⟩ := narrow_mass
  refine ⟨C,nn,wide_mass C nn narrow,?_⟩
  intro N p r Q hr pp qq bound
  dsimp only
  have a : 1 < r^2 := by nlinarith
  have qq1 : 1 ≤ Q^2 := Nat.one_le_pow 2 Q qq
  have Qsq : Q ≤ Q^2 := by nlinarith only [Nat.mul_le_mul_left Q qq]
  have fac : 2*(4*Q^2)=8*Q^2 := by ring
  have typeB (P : ℕ→Prop) [DecidablePred P]
      (diam : ∀ x∈(row N p r).filter P, ∀ y∈(row N p r).filter P, x ≤ (4*Q^2)*y) :
      mass ((row N p r).filter P) ≤ (C+Real.log (8*Q^2:ℕ))/Real.log (r^2:ℕ) := by
    rw [←fac]
    apply narrow _ _ _ a (by positivity) (by rwa [fac]) _ diam
    intro q h
    have mem := (mem_filter.mp (mem_filter.mp h).1).1
    exact ⟨(mem_Ioc.mp (mem_filter.mp mem).1).1,(mem_filter.mp mem).2⟩
  refine ⟨typeB _ ?_,typeB _ ?_,typeB _ ?_⟩
  · intro x hx y hy
    have hi : x < Q^2*p := (mem_filter.mp hx).2
    have lo := (specs (mem_filter.mp (mem_filter.mp hy).1).2).2.2.1
    change p < y at lo
    nlinarith only [hi,Nat.mul_le_mul_left (Q^2) lo.le,Nat.zero_le (Q^2*y)]
  · intro x hx y hy
    have cap : N < Q^2*(p*y) := (mem_filter.mp hy).2
    have prod := (specs (mem_filter.mp (mem_filter.mp hx).1).2).2.1
    change p*x < 2*N at prod
    apply (Nat.mul_le_mul_left_iff pp).mp
    nlinarith only [cap,prod,Nat.zero_le (Q^2*(p*y))]
  · intro x hx y hy
    have xs : x^2 < 2*(2*N) := (mem_filter.mp hx).2.1
    have ys : N < Q*y^2 := (mem_filter.mp hy).2.2
    have co : 4*Q ≤ (4*Q^2)^2 := by nlinarith only [Qsq,qq1,Nat.mul_le_mul_left (Q^2) qq1]
    have enlarged := Nat.mul_le_mul_right (y^2) co
    by_contra! big
    have major := Nat.pow_le_pow_left big.le 2
    nlinarith only [xs,ys,enlarged,major]

end PairBoundary396

namespace CofactorRow396
open Finset DyadicPairMoment396 PairMomentBase396 RotationBlocks396 JointRotation396

private theorem translate (s t : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Ico s t).filter P).card = ((range (t-s)).filter (fun i => P (s+i))).card := by
  apply card_bij (fun r _ => r-s)
  · intro r hr
    obtain ⟨iv,test⟩ := mem_filter.mp hr
    obtain ⟨lo,hi⟩ := mem_Ico.mp iv
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), by simpa [Nat.add_sub_of_le lo] using test⟩
  · intro r hr u hu eqn
    have := (mem_Ico.mp (mem_filter.mp hr).1).1
    have := (mem_Ico.mp (mem_filter.mp hu).1).1
    omega
  · intro i hi
    obtain ⟨iv,test⟩ := mem_filter.mp hi
    have := mem_range.mp iv
    exact ⟨s+i,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,test⟩,by omega⟩

def visits (a b p q : ℕ) :=
  if q^2 < 2*b then (pairCofactors a b p q).card else (singleCofactors a b p q).card
noncomputable def err (a b p q : ℕ) : ℝ :=
  (visits a b p q:ℝ)-localWeight b q*((cofactorRange a b p q).card:ℝ)
noncomputable def radius (N p q : ℕ) : ℝ := (N:ℝ)/((p:ℝ)*q)

private theorem length_up {N p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hn : 0 < N)
    (prod : p*q ≤ 2*N) :
    ((cofactorRange (N-17) (2*N) p q).card:ℝ) ≤ 4*radius N p q := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp
  have qq : 0 < (q:ℝ) := by exact_mod_cast hq
  have nn : 0 < (N:ℝ) := by exact_mod_cast hn
  have den := mul_pos pp qq
  have twoR : 1 ≤ 2*radius N p q := by
    unfold radius
    rw [←mul_div_assoc]
    apply (le_div_iff₀ den).mpr
    simpa using (show (p:ℝ)*q ≤ 2*N by exact_mod_cast prod)
  have upper : continuousLength (N-17) (2*N) p q ≤ 2*radius N p q := by
    unfold continuousLength radius
    push_cast
    apply max_le (by positivity)
    have bound := min_le_left ((2:ℝ)*N/(p*q)) (((p:ℝ)^2)/(2*q))
    have lower : 0 ≤ ((N-17:ℕ):ℝ)/(p*q) := by positivity
    rw [←mul_div_assoc]
    linarith only [bound,lower]
  have near := (abs_le.mp (length_error (a:=N-17) (b:=2*N) hp hq)).2
  linarith

theorem rough {N p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hn : 0 < N) (prod : p*q ≤ 2*N) :
    |err (N-17) (2*N) p q| ≤ 4*radius N p q := by
  let L := (cofactorRange (N-17) (2*N) p q).card
  have vbound : visits (N-17) (2*N) p q ≤ L := by
    unfold visits
    split <;> apply card_filter_le
  have w : 0 ≤ localWeight (2*N) q ∧ localWeight (2*N) q ≤ 1 := by
    unfold localWeight; split <;> norm_num
  have cl : ((visits (N-17) (2*N) p q):ℝ) ≤ L := by exact_mod_cast vbound
  have cn := Nat.cast_nonneg (α:=ℝ) (visits (N-17) (2*N) p q)
  have cm := Nat.cast_nonneg (α:=ℝ) L
  have wl := mul_nonneg w.1 cm
  have wu := mul_le_of_le_one_left cm w.2
  have lu := length_up hp hq hn prod
  change (L:ℝ) ≤ 4*radius N p q at lu
  unfold err
  change |(visits (N-17) (2*N) p q:ℝ)-localWeight (2*N) q*(L:ℝ)| ≤ _
  rw [abs_le]; constructor <;> linarith

private theorem divBound (x y : ℕ) (hy : 0 < y) : (↑(x/y):ℝ) ≤ (x:ℝ)/y := by
  apply (le_div_iff₀ (by exact_mod_cast hy)).mpr
  exact_mod_cast Nat.div_mul_le_self x y

theorem fine {N p q H Q : ℕ} (hp : 0 < p) (pq : p ≤ q) (hn : 0 < N) (hH : 0 < H)
    (hQ : 0 < Q) (reg : RotationApprox396.regular p q H Q) (big : Q^2*(p*q) ≤ N)
    (sep : Q^2*p ≤ q) (lowSquare : q^2 < 2*(2*N) → Q*q^2 ≤ N) :
    |err (N-17) (2*N) p q| ≤ 100*((H:ℝ)⁻¹+(Q:ℝ)⁻¹)*radius N p q := by
  let s := quotientEnd (p*q) (N-17)
  let L := (cofactorRange (N-17) (2*N) p q).card
  let R := radius N p q
  have hq := hp.trans_le pq
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp
  have qp : 0 < (q:ℝ) := by exact_mod_cast hq
  have hh : 0 < (H:ℝ) := by exact_mod_cast hH
  have qq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have rp : 0 < R := by dsimp [R,radius]; positivity
  have qone : 1 ≤ (Q:ℝ) := by exact_mod_cast hQ
  have denom := mul_pos pp qp
  have qpow : Q ≤ Q^2 := by nlinarith only [Nat.mul_le_mul_left Q hQ]
  have prod : p*q ≤ 2*N := by
    have b := Nat.mul_le_mul_right (p*q) (show 1 ≤ Q^2 by omega)
    rw [Nat.one_mul] at b
    omega
  have len : (L:ℝ) ≤ 4*R := length_up hp hq hn prod
  have lH : (↑(L/H):ℝ) ≤ 4*(R/H) := by
    exact (divBound L H hH).trans (by rw [←mul_div_assoc]; exact div_le_div_of_nonneg_right len hh.le)
  have qR : (Q:ℝ) ≤ R/Q := by
    apply (le_div_iff₀ qq).mpr
    apply (le_div_iff₀ denom).mpr
    have realbig : (Q:ℝ)^2*(p*q) ≤ N := by exact_mod_cast big
    nlinarith only [realbig]
  have indexSlow : Q ≤ q/p := (Nat.le_div_iff_mul_le hp).mpr
    ((Nat.mul_le_mul_right p qpow).trans sep)
  have lhq : (↑(L/(q/p)):ℝ) ≤ 4*(R/Q) := by
    have order := Nat.div_le_div_left (a:=L) indexSlow hQ
    have c : (↑(L/(q/p)):ℝ) ≤ ↑(L/Q) := by exact_mod_cast order
    exact c.trans ((divBound L Q hQ).trans (by rw [←mul_div_assoc]; exact div_le_div_of_nonneg_right len qq.le))
  have mixed : (Q:ℝ)*(↑((2*L*p)/q):ℝ) ≤ 8*(R/Q) := by
    have order := mul_le_mul_of_nonneg_left (divBound (2*L*p) q hq) qq.le
    push_cast at order
    apply order.trans
    have realSep : (Q:ℝ)^2*p ≤ q := by exact_mod_cast sep
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right len
      (mul_nonneg (sq_nonneg (Q:ℝ)) pp.le),mul_le_mul_of_nonneg_left realSep rp.le]
  have pairForm : (pairCofactors (N-17) (2*N) p q).card = joint s L p q := by
    simp only [pairCofactors,joint,s,L,cofactorRange,Nat.card_Ico]
    exact translate .. 
  have singleForm : (singleCofactors (N-17) (2*N) p q).card = hits s L p q := by
    simp only [singleCofactors,hits,s,L,cofactorRange,Nat.card_Ico]
    exact translate ..
  have scale : 100*((H:ℝ)⁻¹+(Q:ℝ)⁻¹)*R = 100*(R/H)+100*(R/Q) := by ring
  rw [show radius N p q=R by rfl,scale]
  unfold err visits localWeight
  rw [show (cofactorRange (N-17) (2*N) p q).card=L by rfl]
  by_cases low : q^2 < 2*(2*N)
  · rw [if_pos low,if_pos low,pairForm,abs_le]
    have ds : (↑(q/p):ℝ) ≤ R/Q := by
      apply (divBound q p hp).trans
      apply (le_div_iff₀ qq).mpr
      apply (le_div_iff₀ denom).mpr
      have nz : (p:ℝ) ≠ 0 := pp.ne'
      have eql : (q/p:ℝ)*Q*((p:ℝ)*q)=(Q:ℝ)*q^2 := by field_simp
      rw [eql]
      exact_mod_cast lowSquare low
    have bounds := regular_joint hp pq hH hQ reg s L
    dsimp only at bounds
    obtain ⟨a,b⟩ := bounds
    have aa := (Nat.cast_le (α:=ℝ)).mpr a
    have bb := (Nat.cast_le (α:=ℝ)).mpr b
    push_cast at aa bb
    constructor <;> nlinarith only [aa,bb,lH,mixed,qR,lhq,ds,div_nonneg rp.le hh.le,div_nonneg rp.le qq.le]
  · rw [if_neg low,if_neg low,singleForm,abs_le]
    obtain ⟨a,b⟩ := RotationApprox396.interval_of_regular hp pq hH hQ reg s L
    have aa := (Nat.cast_le (α:=ℝ)).mpr a
    have bb := (Nat.cast_le (α:=ℝ)).mpr b
    push_cast at aa bb
    constructor <;> nlinarith only [aa,bb,lH,qR,div_nonneg rp.le hh.le,div_nonneg rp.le qq.le]

end CofactorRow396

namespace RotationScales396
open Filter Real
open scoped Topology

def root (t : ℕ) := (2:ℕ)^t
def cutoff (t : ℕ) := t^2
noncomputable def thin (C : ℝ) (t : ℕ) : ℝ :=
  (C+Real.log (8*(cutoff t)^2:ℕ))/Real.log ((root t)^2:ℕ)
noncomputable def rescale (t : ℕ) : ℝ :=
  (13:ℝ)*t*((cutoff t:ℝ)⁻¹+(((root t)^2:ℕ):ℝ)⁻¹)

theorem slow_index : Tendsto (fun k : ℕ => k/6) atTop atTop := by
  apply tendsto_atTop.mpr
  intro t
  filter_upwards [eventually_ge_atTop (t*6)] with k hk
  exact (Nat.le_div_iff_mul_le (by decide)).mpr hk

theorem valid : ∀ᶠ t : ℕ in atTop,
    0 < cutoff t ∧ 128 ≤ root t ∧ 8*(cutoff t)^2 ≤ (root t)^2 := by
  have poly := tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num : (1:ℝ)<4)
  have near : ∀ᶠ t : ℕ in atTop, (t:ℝ)^4/(4:ℝ)^t < 1/8 :=
    poly.eventually_lt_const (by norm_num)
  have grows : Tendsto root atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [near,grows.eventually (eventually_ge_atTop 128),eventually_ge_atTop 1] with t h hr ht
  refine ⟨by dsimp [cutoff]; positivity,hr,?_⟩
  have pos : 0 < (4:ℝ)^t := by positivity
  have bl := (div_lt_iff₀ pos).mp h
  have lit : 8*t^4 ≤ (4:ℕ)^t := by exact_mod_cast (show 8*(t:ℝ)^4 ≤ (4:ℝ)^t by linarith)
  have expo : ((2:ℕ)^t)^2=4^t := by rw [←pow_mul,Nat.mul_comm t 2,pow_mul]; rfl
  simpa only [cutoff,root,expo,←pow_mul] using lit

theorem inv_cutoff : Tendsto (fun t : ℕ => (cutoff t:ℝ)⁻¹) atTop (𝓝 0) := by
  have gr : Tendsto (fun t : ℕ => (cutoff t:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop (by decide : 2≠0))
  exact tendsto_inv_atTop_zero.comp gr

theorem thin_zero (C : ℝ) : Tendsto (thin C) atTop (𝓝 0) := by
  have natTop := tendsto_natCast_atTop_atTop (R:=ℝ)
  have A : Tendsto (fun t : ℕ => (C+Real.log 8)/(t:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop natTop
  have B : Tendsto (fun t : ℕ => Real.log t/t) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp natTop
  have result := (A.add (B.const_mul 4)).div_const (2*Real.log 2)
  simp only [mul_zero,zero_add,zero_div] at result
  apply result.congr'
  filter_upwards [eventually_ge_atTop 1] with t ht
  have tp : 0 < (t:ℝ) := by exact_mod_cast ht
  dsimp only [thin,cutoff,root]
  push_cast
  rw [Real.log_mul (by norm_num) (by positivity)]
  repeat rw [Real.log_pow]
  push_cast
  field_simp
  ring

theorem rescale_zero : Tendsto rescale atTop (𝓝 0) := by
  have inv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have exp := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ)<4)
  simp only [pow_one] at exp
  have result := (inv.add exp).const_mul 13
  simp only [add_zero,mul_zero] at result
  apply result.congr'
  filter_upwards [eventually_ge_atTop 1] with t ht
  have tp : 0 < (t:ℝ) := by exact_mod_cast ht
  dsimp [rescale,cutoff,root]
  push_cast
  rw [←pow_mul, Nat.mul_comm t 2, pow_mul]
  norm_num
  field_simp

end RotationScales396

namespace RotationAggregate396
open Finset PairNarrow396 PairBoundary396 PairPrimeMeasure396 DyadicPairMoment396 CofactorRow396
  RotationApprox396 RotationResonanceWeight396

noncomputable def charge (P : Prop) (q : ℕ) : ℝ := by
  classical
  exact if P then (q:ℝ)⁻¹ else 0

private theorem charge_nonneg (P : Prop) (q : ℕ) : 0 ≤ charge P q := by
  unfold charge; split <;> positivity

noncomputable def budget (N p q H Q : ℕ) : ℝ :=
  100*((H:ℝ)⁻¹+(Q:ℝ)⁻¹)*(q:ℝ)⁻¹ + 4*(charge (¬regular p q H Q) q +
    charge (nearGap p q Q) q + charge (nearCap p q Q N) q + charge (nearSquare q Q N) q)

private theorem pointwise {N p q H Q : ℕ} (hn : 0 < N) (hH : 0 < H) (hQ : 0 < Q)
    (hx : (p,q) ∈ supportedPairs (N-17) (2*N)) :
    |err (N-17) (2*N) p q| ≤ ((N:ℝ)*(p:ℝ)⁻¹)*budget N p q H Q := by
  classical
  obtain ⟨_,prod,order,pp,qp⟩ := specs hx
  have hp := pp.pos
  have hq := qp.pos
  change p < q at order
  let B := charge (¬regular p q H Q) q + charge (nearGap p q Q) q +
    charge (nearCap p q Q N) q + charge (nearSquare q Q N) q
  have r := charge_nonneg (¬regular p q H Q) q
  have g := charge_nonneg (nearGap p q Q) q
  have c := charge_nonneg (nearCap p q Q N) q
  have s := charge_nonneg (nearSquare q Q N) q
  have non : 0 ≤ B := by dsimp [B]; linarith
  have nq : 0 ≤ (N:ℝ)*(p:ℝ)⁻¹ := by positivity
  let A : ℝ := 100*((H:ℝ)⁻¹+(Q:ℝ)⁻¹)
  have aq : 0 ≤ A*(q:ℝ)⁻¹ := by dsimp [A]; positivity
  change _ ≤ ((N:ℝ)*(p:ℝ)⁻¹)*(A*(q:ℝ)⁻¹+4*B)
  have re : radius N p q=((N:ℝ)*(p:ℝ)⁻¹)*(q:ℝ)⁻¹ := by
    unfold radius; rw [div_eq_mul_inv,mul_inv_rev]; ring
  by_cases good : regular p q H Q ∧ ¬nearGap p q Q ∧ ¬nearCap p q Q N ∧ ¬nearSquare q Q N
  · obtain ⟨reg,ga,ca,sq⟩ := good
    have low : q^2 < 2*(2*N) → Q*q^2 ≤ N := fun hh => by
      by_contra! no
      exact sq ⟨hh,no⟩
    have columnBound := fine hp order.le hn hH hQ reg (Nat.le_of_not_gt ca) (Nat.le_of_not_gt ga) low
    change _ ≤ A*radius N p q at columnBound
    rw [re] at columnBound
    calc
      _ ≤ A*(((N:ℝ)*(p:ℝ)⁻¹)*(q:ℝ)⁻¹) := columnBound
      _ = ((N:ℝ)*(p:ℝ)⁻¹)*(A*(q:ℝ)⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) nq
  · have inv : (q:ℝ)⁻¹ ≤ B := by
      dsimp only [B]
      by_cases a : regular p q H Q
      · by_cases b : nearGap p q Q
        · rw [show charge (nearGap p q Q) q=(q:ℝ)⁻¹ by simp [charge,b]]; linarith
        by_cases d : nearCap p q Q N
        · rw [show charge (nearCap p q Q N) q=(q:ℝ)⁻¹ by simp [charge,d]]; linarith
        have e : nearSquare q Q N := by by_contra! u; exact good ⟨a,b,d,u⟩
        rw [show charge (nearSquare q Q N) q=(q:ℝ)⁻¹ by simp [charge,e]]; linarith
      · rw [show charge (¬regular p q H Q) q=(q:ℝ)⁻¹ by simp [charge,a]]; linarith
    have columnBound := rough hp hq hn prod.le
    rw [re] at columnBound
    calc
      _ ≤ 4*(((N:ℝ)*(p:ℝ)⁻¹)*(q:ℝ)⁻¹) := columnBound
      _ = ((N:ℝ)*(p:ℝ)⁻¹)*(4*(q:ℝ)⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) nq

private theorem charge_sum (T : Finset ℕ) (P : ℕ→Prop) [DecidablePred P] :
    (∑ q∈T,charge (P q) q) = mass (T.filter P) := by
  classical
  unfold mass charge; rw [sum_filter]
  apply sum_congr rfl
  intro q _
  by_cases h : P q <;> simp [h]

private theorem budget_sum (N p r H Q : ℕ) :
    (∑ q∈row N p r,budget N p q H Q) =
    100*((H:ℝ)⁻¹+(Q:ℝ)⁻¹)*mass (row N p r) +
      4*(badMass p H Q (row N p r) + mass ((row N p r).filter (fun q => nearGap p q Q)) +
      mass ((row N p r).filter (fun q => nearCap p q Q N)) +
      mass ((row N p r).filter (fun q => nearSquare q Q N))) := by
  classical
  unfold budget
  have resonant : (∑ q∈row N p r,charge (¬regular p q H Q) q)=badMass p H Q (row N p r) := by
    unfold charge badMass
    apply sum_congr rfl
    intro q _
    by_cases h : regular p q H Q <;> simp [h]
  rw [sum_add_distrib,←mul_sum,←mul_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    resonant,charge_sum _ (fun q => nearGap p q Q),charge_sum _ (fun q => nearCap p q Q N),
    charge_sum _ (fun q => nearSquare q Q N)]
  rfl

noncomputable def difference (N : ℕ) : ℝ :=
  (lowerPairTotal (N-17) (2*N):ℝ)+(upperPairTotal (N-17) (2*N):ℝ)-latticeWeight (N-17) (2*N)

private theorem diff_sum (N : ℕ) :
    difference N=∑ x∈supportedPairs (N-17) (2*N),err (N-17) (2*N) x.1 x.2 := by
  unfold difference lowerPairTotal upperPairTotal latticeWeight err visits
  push_cast
  rw [sum_filter,sum_filter,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro x hx
  by_cases low : x.2^2 < 2*(2*N)
  · simp [low,Nat.not_le.mpr low]
  · simp [low,Nat.le_of_not_gt low]

theorem estimate {N r H Q k : ℕ} {C e : ℝ} (hn : 0 < N) (hr : 0 < r) (hH : 0 < H)
    (hQ : 0 < Q) (bot : r^6 ≤ 2*(N-17)) (top : 2*N ≤ 64*r^6) (dyad : 2*N ≤ 2^k)
    (wide : mass (outerBand r) ≤ C) (cn : 0 ≤ C) (en : 0 ≤ e)
    (bands : ∀ p∈outerBand r,
      mass ((row N p r).filter (fun q => nearGap p q Q)) ≤ e ∧
      mass ((row N p r).filter (fun q => nearCap p q Q N)) ≤ e ∧
      mass ((row N p r).filter (fun q => nearSquare q Q N)) ≤ e) :
    |difference N/(N:ℝ)| ≤ C*(100*((H:ℝ)⁻¹+(Q:ℝ)⁻¹)*C +
      4*(4*(H:ℝ)*(H+1)*k*((Q:ℝ)⁻¹+((r^2:ℕ):ℝ)⁻¹)+3*e)) := by
  classical
  let A := 100*((H:ℝ)⁻¹+(Q:ℝ)⁻¹)
  let J := 4*(H:ℝ)*(H+1)*k*((Q:ℝ)⁻¹+((r^2:ℕ):ℝ)⁻¹)
  let U := A*C+4*(J+3*e)
  have upos : 0 ≤ U := by dsimp [U,A,J]; positivity
  have ap : 0 ≤ A := by dsimp [A]; positivity
  have nn : 0 < (N:ℝ) := by exact_mod_cast hn
  have boundRow (p : ℕ) (hp : p∈outerBand r) : (∑ q∈row N p r,budget N p q H Q) ≤ U := by
    have prime := (mem_filter.mp hp).2
    have ppos := prime.pos
    have rb := (mem_Ioc.mp (mem_filter.mp hp).1).1
    obtain ⟨g,c,s⟩ := bands p hp
    have mw : mass (row N p r) ≤ C :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun i _ _ => by positivity)).trans wide
    have res := all_resonances (p:=p) (H:=H) (Q:=Q) (k:=k) (S:=row N p r) ppos hQ (by
      intro q hq
      obtain ⟨_,prod,ord,_,_⟩ := specs (mem_filter.mp hq).2
      exact ⟨ord.le,((Nat.le_mul_of_pos_left q ppos).trans_lt prod).trans_le dyad⟩)
    have vp : (p:ℝ)⁻¹ ≤ ((r^2:ℕ):ℝ)⁻¹ := inv_anti₀ (by positivity) (by exact_mod_cast rb.le)
    have Jbd : badMass p H Q (row N p r) ≤ J := res.trans
      (mul_le_mul_of_nonneg_left (add_le_add_right vp _) (by positivity))
    rw [budget_sum]
    dsimp only [U]
    change A*mass (row N p r)+4*(_+_+_+_) ≤ _
    linarith only [mul_le_mul_of_nonneg_left mw ap,Jbd,g,c,s]
  have rearrange : (∑ x∈supportedPairs (N-17) (2*N),|err (N-17) (2*N) x.1 x.2|) =
      ∑ p∈outerBand r,∑ q∈row N p r,|err (N-17) (2*N) p q| := by
    let S := supportedPairs (N-17) (2*N)
    have sub : S ⊆ (outerBand r).product (outerBand r) :=
      fun x hx => mem_product.mpr (covers hr bot top hx)
    have id : ((outerBand r).product (outerBand r)).filter (fun x => x∈S)=S :=
      (filter_mem_eq_inter ..).trans (inter_eq_right.mpr sub)
    change (∑ x∈S,_) = _
    conv_lhs => rw [←id]
    rw [sum_filter]
    calc
      _ = ∑ p∈outerBand r,∑ q∈outerBand r,
          if (p,q)∈S then |err (N-17) (2*N) p q| else 0 :=
        Finset.sum_product' _ _ _
      _ = _ := by
        apply sum_congr rfl
        intro p hp
        rw [row,sum_filter]
  rw [abs_div,abs_of_pos nn]
  apply (div_le_iff₀ nn).mpr
  rw [diff_sum]
  change _ ≤ (C*U)*(N:ℝ)
  calc
    _ ≤ ∑ x∈supportedPairs (N-17) (2*N),|err (N-17) (2*N) x.1 x.2| := abs_sum_le_sum_abs ..
    _ = _ := rearrange
    _ ≤ ∑ p∈outerBand r, ((N:ℝ)*(p:ℝ)⁻¹)*U := by
      apply sum_le_sum
      intro p hp
      calc
        _ ≤ ∑ q∈row N p r,((N:ℝ)*(p:ℝ)⁻¹)*budget N p q H Q :=
          sum_le_sum (fun q hq => pointwise hn hH hQ (mem_filter.mp hq).2)
        _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left (boundRow p hp) (by positivity)
    _ = ((N:ℝ)*U)*mass (outerBand r) := by
      rw [mass,mul_sum]
      apply sum_congr rfl
      intro p hp; ring
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left wide (mul_nonneg nn.le upos)]

end RotationAggregate396

namespace RotationLimit396
open Filter Finset RotationAggregate396 RotationScales396 PairBoundary396
  PairNarrow396 PairPrimeMeasure396 DyadicPairMoment396
open scoped Topology

/-- The signed discrepancy of the original pair-of-faults cofactor columns
vanishes after normalization by the dyadic interval length. -/
theorem discrepancy_limit :
    Tendsto (fun k : ℕ => difference (2^k)/(2:ℝ)^k) atTop (𝓝 0) := by
  obtain ⟨C,cpos,wide,bands⟩ := boundaries
  let D := 2*(C+1)
  have dp : 0 ≤ D := by dsimp [D]; linarith
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  have inv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have small : Tendsto (fun H : ℕ => D*(100*(H:ℝ)⁻¹*D)) atTop (𝓝 0) := by
    simpa using (((inv.const_mul 100).mul_const D).const_mul D)
  obtain ⟨H,hH,smallH⟩ := ((eventually_ge_atTop 1).and (small.eventually_lt_const pos)).exists
  let V := 4*(H:ℝ)*(H+1)
  have vp : 0 ≤ V := by dsimp [V]; positivity
  let f (t : ℕ) := D*(100*((H:ℝ)⁻¹+(cutoff t:ℝ)⁻¹)*D +
    4*(V*rescale t+3*thin C t))
  have lim : Tendsto f atTop (𝓝 (D*(100*(H:ℝ)⁻¹*D))) := by
    have j := (rescale_zero.const_mul V).add ((thin_zero C).const_mul 3)
    have a := (((tendsto_const_nhds (x:=(H:ℝ)⁻¹)).add inv_cutoff).const_mul 100).mul_const D
    simpa [f] using (a.add (j.const_mul 4)).const_mul D
  have smallf := slow_index.eventually (lim.eventually_lt_const smallH)
  filter_upwards [smallf,slow_index.eventually valid,eventually_ge_atTop 12] with k smallK validK hk
  let t := k/6
  let r := root t
  let Q := cutoff t
  let N := (2:ℕ)^k
  obtain ⟨qq,hr,bnd⟩ := validK
  change 0 < Q at qq
  change 128 ≤ r at hr
  change 8*Q^2 ≤ r^2 at bnd
  have tn : 1 ≤ t := by dsimp [t]; omega
  have rr : 0 < r := by omega
  have npos : 0 < N := by dsimp [N]; positivity
  have nbig : 34 ≤ N := (by decide : 34 ≤ (2:ℕ)^12).trans (Nat.pow_le_pow_right (by decide) hk)
  have split : N=r^6*2^(k%6) := by
    dsimp [N,r,t,root]
    rw [←pow_mul,←pow_add,Nat.mul_comm (k/6) 6,Nat.div_add_mod]
  have lower : r^6 ≤ N := by rw [split]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have upper : N ≤ 32*r^6 := by
    rw [split,Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (show k%6 ≤ 5 by omega))
  have expo : 2*N ≤ 2^(k+1) := by dsimp [N]; rw [pow_succ,Nat.mul_comm]
  have en : 0 ≤ thin C t := by
    have Qone : 1 ≤ 8*Q^2 := by nlinarith only [Nat.one_le_pow 2 Q qq]
    have rt : 1 ≤ r^2 := Nat.one_le_pow 2 r rr
    exact div_nonneg (add_nonneg cpos (Real.log_nonneg (by exact_mod_cast Qone)))
      (Real.log_nonneg (by exact_mod_cast rt))
  have bound := estimate (N:=N) (k:=k+1) npos rr hH qq (by omega) (by omega) expo (wide r hr) dp en (by
    intro p hp
    exact bands hr (mem_filter.mp hp).2.pos qq bnd)
  have natbound : k+1 ≤ 13*t := by dsimp [t]; omega
  have castbound : ((k+1:ℕ):ℝ) ≤ 13*t := by exact_mod_cast natbound
  have resonant : V*((k+1:ℕ):ℝ)*((Q:ℝ)⁻¹+((r^2:ℕ):ℝ)⁻¹) ≤ V*rescale t := by
    unfold rescale
    change V*((k+1:ℕ):ℝ)*_ ≤ V*((13:ℝ)*t*_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right castbound (by positivity)) vp
  have final : |difference N/(N:ℝ)| ≤ f t := by
    change _ ≤ D*(100*((H:ℝ)⁻¹+(Q:ℝ)⁻¹)*D +4*(V*rescale t+3*thin C t))
    apply bound.trans
    apply mul_le_mul_of_nonneg_left _ dp
    linarith only [resonant]
  rw [Real.dist_eq,sub_zero]
  have e : (N:ℝ) = (2:ℝ)^k := by simp [N]
  rw [←e]
  exact final.trans_lt smallK

/-- The second factorial moment of the organizer's dyadic fault set. -/
theorem moment_value :
    Tendsto (fun k : ℕ =>
      ((∑ m∈Ico (2^k-17) (2*2^k), (PairMomentBase396.momentFaults m).card.choose 2:ℕ):ℝ)/(2:ℝ)^k)
      atTop (𝓝 (Real.log (3/2)^2/8 + (∫ v in (1/2:ℝ)..(2/3:ℝ), Real.log (3*(1-v))/v)/2)) := by
  have all := discrepancy_limit.add (weight_error_density_zero.add prime_weight_limit)
  rw [zero_add,zero_add] at all
  apply all.congr'
  filter_upwards [eventually_ge_atTop 5] with k hk
  have h : 17<2^k := (by decide : 17<(2:ℕ)^5).trans_le (Nat.pow_le_pow_right (by decide) hk)
  change difference (2^k)/(2:ℝ)^k + _ = _
  rw [difference,second_moment_bands _ _ (by omega),Nat.cast_add]
  ring

theorem full :
    ∃ b : ℝ, Tendsto (fun k : ℕ =>
      ((∑ m∈Ico (2^k-17) (2*2^k), (PairMomentBase396.momentFaults m).card.choose 2:ℕ):ℝ)/(2:ℝ)^k)
      atTop (𝓝 b) := ⟨_,moment_value⟩

end RotationLimit396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1_H1_R1.H2 := RotationLimit396.full
