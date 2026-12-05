import OMAStatements.S_oeis_a237593
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Consecutive partitions and staircase lengths

A partition into k consecutive positive parts is specified uniquely
by its smallest part. Its sum is k times that part plus 0+...+(k-1).
The length of the kth staircase segment is the difference between two
successive cumulative counts.
-/

namespace Conjectures.DivisorStaircase
open Finset

def tri (k : ℕ) := k*(k+1)/2
def base (k : ℕ) := k*(k-1)/2

theorem base_sum (k : ℕ) : base k=∑ i∈range k, i := (sum_range_id k).symm

theorem base_succ (k : ℕ) : base (k+1)=base k+k := by rw [base_sum,sum_range_succ,←base_sum]
theorem base_next (k : ℕ) : base (k+1)=tri k := by simp [base,tri,Nat.mul_comm]
theorem tri_succ (k : ℕ) : tri (k+1)=tri k+(k+1) := by rw [←base_next,base_succ,base_next]
theorem twice_tri (k : ℕ) : 2*tri k=k*(k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tri_succ,Nat.mul_add,ih]; ring
theorem tri_mono : Monotone tri := monotone_nat_of_le_succ fun k => by rw [tri_succ]; omega
theorem le_tri (k : ℕ) : k≤tri k := by cases k with | zero => decide | succ k => rw [tri_succ]; omega
theorem tri_add (k p : ℕ) : tri (k+p)=base k+k*(p+1)+tri p := by
  induction p with
  | zero => simp [tri,←base_succ,base_next]
  | succ p ih => rw [show k+(p+1)=k+p+1 by omega,tri_succ,ih,tri_succ p]; ring

def levels (n k : ℕ) := (n-base k)/k
def run (n k : ℕ) := levels n k-levels n (k+1)
def rank (n : ℕ) := Nat.findGreatest (fun k => tri k≤n) n

theorem rank_le (n : ℕ) : tri (rank n)≤n :=
  Nat.findGreatest_spec (P:=fun k => tri k≤n) (m:=0) (Nat.zero_le n) (Nat.zero_le n)

theorem le_rank {n k : ℕ} : k≤rank n ↔ tri k≤n :=
  ⟨fun h => (tri_mono h).trans (rank_le n),fun h => Nat.le_findGreatest ((le_tri k).trans h) h⟩

theorem rank_lt (n : ℕ) : n<tri (rank n+1) := by
  by_contra! h
  have := le_rank.mpr h
  omega

def starts (n k : ℕ) := (Icc 1 n).filter fun a => (List.range' a k).sum≤n

theorem part_sum (k a : ℕ) : (List.range' a k).sum=k*a+base k := by simp [List.sum_range',base]

theorem level_ge {n k a : ℕ} (hk : 0<k) (ha : 0<a) :
    a≤levels n k ↔ k*a+base k≤n := by
  rw [levels,Nat.le_div_iff_mul_le hk,Nat.mul_comm a k]
  have hp := Nat.mul_pos hk ha
  omega

theorem starts_eq (n k : ℕ) (hk : 0<k) : starts n k=Icc 1 (levels n k) := by
  ext a
  simp only [starts,mem_filter,mem_Icc,part_sum]
  by_cases ha : 1≤a
  · have h := level_ge (n:=n) hk ha
    have hh : a≤k*a := Nat.le_mul_of_pos_left _ hk
    omega
  · tauto

theorem count_starts (n k : ℕ) (hk : 0<k) : (starts n k).card=levels n k := by
  rw [starts_eq n k hk,Nat.card_Icc]
  omega

def consecutivePartitions (n k : ℕ) := (starts n k).image fun a => List.range' a k

theorem count_partitions (n k : ℕ) (hk : 0<k) : (consecutivePartitions n k).card=levels n k := by
  rw [consecutivePartitions,card_image_of_injective, count_starts n k hk]
  intro a b eq
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simpa only [List.range'_succ,List.cons.injEq] using (show a=b from (List.cons.inj eq).1)

theorem levels_bounds {n k : ℕ} (hk : 0<k) (hb : base k≤n) :
    k*levels n k+base k≤n ∧ n<k*(levels n k+1)+base k := by
  have h := Nat.div_mul_le_self (n-base k) k
  unfold levels at *
  rw [Nat.mul_comm ((n-base k)/k) k] at h
  have hh := Nat.lt_mul_div_succ (n-base k) hk
  omega

theorem levels_eq {n k a : ℕ} (hk : 0<k) (lo : k*a+base k≤n)
    (hi : n<k*(a+1)+base k) : levels n k=a := by
  have ⟨h₁,h₂⟩ := levels_bounds hk (by omega : base k≤n)
  by_contra! hh
  obtain h|h := lt_or_gt_of_ne hh
  · have e := Nat.mul_le_mul_left k (show levels n k+1≤a by omega); omega
  · have e := Nat.mul_le_mul_left k (show a+1≤levels n k by omega); omega

theorem positive_run {n k : ℕ} (hk : 0<k) (hr : tri k≤n) : levels n (k+1)<levels n k := by
  have hb : base k≤n := by rw [←base_next,base_succ] at hr; omega
  have a := (levels_bounds hk hb).2
  have b := (levels_bounds (Nat.zero_lt_succ k) (base_next k ▸ hr)).1
  by_contra! h
  have e := Nat.mul_le_mul_left k h
  change (k+1)*levels n (k+1)+base (k+1)≤n at b
  rw [base_succ,Nat.add_mul,Nat.one_mul] at b
  rw [Nat.mul_add,Nat.mul_one] at a
  omega

end Conjectures.DivisorStaircase

/-! # The rightmost inversion in the consecutive-partition staircase

Index a row of length r backwards from r+1. At reverse offset q,
the triangular number T(q) determines which side of the next change
contains a given row. The first change gives the last inversion.
-/

namespace Conjectures.DivisorStaircase

theorem rank_sqrt (n : ℕ) : rank n=((8*n+1).sqrt-1)/2 := by
  have a := rank_le n
  have b := rank_lt n
  have c := twice_tri (rank n)
  have d := twice_tri (rank n+1)
  have l := Nat.sqrt_le (8*n+1)
  have u := Nat.lt_succ_sqrt (8*n+1)
  have h₁ : 2*rank n+1≤(8*n+1).sqrt := by
    by_contra! h
    have hh := Nat.mul_self_le_mul_self (show (8*n+1).sqrt+1≤2*rank n+1 by omega)
    nlinarith
  have h₂ : (8*n+1).sqrt<2*rank n+3 := by
    by_contra! h
    have hh := Nat.mul_self_le_mul_self h
    nlinarith
  omega

def gap (n : ℕ) := tri (rank n+1)-1-n
def rightmost (n : ℕ) := rank n-rank (gap n)

theorem gap_eq (n : ℕ) : n+gap n+1=tri (rank n+1) := by
  have := rank_lt n
  unfold gap
  omega

theorem gap_le (n : ℕ) : gap n≤rank n := by
  have h := gap_eq n
  rw [tri_succ] at h
  have := rank_le n
  omega

private theorem low_level {n i q : ℕ} (hi : 0 < i) (hr : i+q=rank n+1)
    (hq : tri q≤gap n) : levels n i=q := by
  have g := gap_eq n
  rw [←hr,tri_add] at g
  have h := gap_le n
  have hq' := le_tri q
  apply levels_eq hi <;> simp only [Nat.mul_add,Nat.mul_one] at * <;> omega

private theorem high_level {n i q : ℕ} (hi : 0 < i) (hr : i+q=rank n+1)
    (hq : gap n<tri q) (hq' : tri q≤gap n+i) : levels n i=q+1 := by
  have g := gap_eq n
  rw [←hr,tri_add] at g
  apply levels_eq hi <;> simp only [Nat.mul_add,Nat.mul_one] at * <;> omega

theorem room {n : ℕ} (hn : 231<n) : 3*(rank (gap n)+1)<rank n := by
  have r : 21≤rank n := le_rank.mpr (by change 231≤n; omega)
  have h := gap_le n
  have t := rank_le (gap n)
  have d := twice_tri (rank (gap n))
  by_cases a : rank n=21
  · have g := gap_eq n
    rw [a] at g
    change n+gap n+1=253 at g
    have b : rank (gap n)<6 := by
      by_contra! v
      have := le_rank.mp v
      change 21≤gap n at this
      omega
    omega
  · by_cases b : rank (gap n)≤6
    · omega
    · obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (show 7≤rank (gap n) by omega)
      rw [hx] at d t ⊢
      nlinarith [Nat.zero_le (x*x)]

end Conjectures.DivisorStaircase

/-! # Shoelace area of the actual staircase polygon

Starting on the horizontal axis, follow the given lengths, alternately
up and left. The final vertex lies on the diagonal. The edges to the
origin at the beginning and end contribute zero to the shoelace sum.
-/

namespace Conjectures.DivisorStaircase
open Finset

def entries (n k : ℕ) : ℕ → List ℕ
  | 0 => []
  | m+1 => run n k :: entries n (k+1) m

theorem level_zero {n k : ℕ} (hk : 0<k) (h : n<tri k) : levels n k=0 := by
  have a := level_ge (n:=n) (a:=1) hk (by decide)
  rw [Nat.mul_one] at a
  rw [←base_next,base_succ] at h
  omega

theorem level_down (n k : ℕ) (hk : 0<k) : levels n (k+1)≤levels n k := by
  by_cases h : tri k≤n
  · exact (positive_run hk h).le
  · rw [level_zero (Nat.zero_lt_succ k) (by have := tri_mono (Nat.le_succ k); omega)]
    exact Nat.zero_le _

theorem entry_sum {n k m : ℕ} (hk : 0<k) :
    (entries n k m).sum+levels n (k+m)=levels n k := by
  induction m generalizing k with
  | zero => simp [entries]
  | succ m ih =>
    have t := ih (Nat.zero_lt_succ k)
    have h := level_down n k hk
    simp only [entries,List.sum_cons,run]
    rw [show k+(m+1)=k+1+m by omega]
    change (levels n k-levels n (k+1))+(entries n (k+1) m).sum+levels n (k+1+m)=_
    change (entries n (k+1) m).sum+levels n (k+1+m)=levels n (k+1) at t
    omega

abbrev Point := ℤ×ℤ
def moved (p : Point) (v : Bool) (d : ℕ) : Point :=
  if v then (p.1,p.2+d) else (p.1-d,p.2)
def vertices (p : Point) (v : Bool) : List ℕ → List Point
  | [] => []
  | d::ds => moved p v d :: vertices (moved p v d) (!v) ds
def det (p q : Point) := p.1*q.2-p.2*q.1
def edgeSum (p : Point) : List Point → ℤ
  | [] => 0
  | q::qs => det p q+edgeSum q qs
def squareAlt : List ℕ → ℤ
  | [] => 0
  | d::ds => ((d+ds.sum:ℕ):ℤ)^2-squareAlt ds

theorem shoelace_walk (ds : List ℕ) (v : Bool) (y : ℤ) :
    let c : ℤ := ds.sum
    let p : Point := (y+c,y)
    edgeSum p (vertices p v ds)=y*c+(if v then squareAlt ds else c^2-squareAlt ds) := by
  induction ds generalizing v y with
  | nil => cases v <;> simp [vertices,edgeSum,squareAlt]
  | cons d ds ih =>
    cases v
    · have h := ih true y
      simp only [vertices,edgeSum,moved,Bool.false_eq_true,if_false,Bool.not_false,
        List.sum_cons,Nat.cast_add,Bool.true_eq_false,if_true,squareAlt,det] at h ⊢
      rw [show y+(d+ds.sum)-d=y+ds.sum by ring,h]
      ring
    · have h := ih false (y+d)
      simp only [vertices,edgeSum,moved,if_true,Bool.not_true,List.sum_cons,Nat.cast_add,
        Bool.false_eq_true,if_false,squareAlt,det] at h ⊢
      rw [show y+(d+ds.sum)=y+d+ds.sum by ring,h]
      ring

def turnSign (k : ℕ) : ℤ := -(-1:ℤ)^k
theorem turn_next (k : ℕ) : turnSign (k+1)= -turnSign k := by simp [turnSign,pow_succ]
theorem signed_squares {n k m : ℕ} (hk : 0<k) (he : levels n (k+m)=0) :
    turnSign k*squareAlt (entries n k m)=
      ∑ j∈range m, turnSign (k+j)*(levels n (k+j):ℤ)^2 := by
  induction m generalizing k with
  | zero => simp [entries,squareAlt]
  | succ m ih =>
    have u : k+(m+1)=k+1+m := by omega
    have e := ih (k:=k+1) (by omega) (u ▸ he)
    have sum := entry_sum (n:=n) (k:=k) (m:=m+1) hk
    rw [he,Nat.add_zero] at sum
    change run n k+(entries n (k+1) m).sum=levels n k at sum
    rw [sum_range_succ']
    simp only [entries,squareAlt,sum,Nat.add_zero]
    rw [show (∑ j∈range m, turnSign (k+(j+1))*(levels n (k+(j+1)):ℤ)^2)=
      ∑ j∈range m, turnSign (k+1+j)*(levels n (k+1+j):ℤ)^2 by
        apply sum_congr rfl; intro j _; rw [show k+(j+1)=k+1+j by omega],←e,turn_next]
    ring

@[simp] theorem edge_close (p : Point) (qs : List Point) :
    edgeSum p (qs++[(0,0)])=edgeSum p qs := by
  induction qs generalizing p with
  | nil => simp [edgeSum,det]
  | cons q qs ih => simp [edgeSum,ih]

def polygon (n : ℕ) : List Point :=
  ((n:ℤ),0)::vertices (n,0) true (entries n 1 (rank n))++[(0,0)]
def twiceArea (n : ℕ) : ℤ := |edgeSum (0,0) (polygon n)|

theorem polygon_sum (n : ℕ) : edgeSum (0,0) (polygon n)=
    ∑ j∈range (rank n), turnSign (1+j)*(levels n (1+j):ℤ)^2 := by
  have terminal : levels n (1+rank n)=0 := level_zero (by omega) (by
    rw [Nat.add_comm]; exact rank_lt n)
  have start : levels n 1=n := by simp [levels,base]
  have sum := entry_sum (n:=n) (k:=1) (m:=rank n) (by decide)
  rw [terminal,start,Nat.add_zero] at sum
  have h := shoelace_walk (entries n 1 (rank n)) true 0
  simp only [sum,zero_add,zero_mul,if_true] at h
  have h' := signed_squares (k:=1) (by decide) terminal
  rw [show turnSign 1=1 by decide,one_mul] at h'
  simpa [polygon,edgeSum,det] using h.trans h'

end Conjectures.DivisorStaircase

/-! # Consecutive partitions and odd divisors

A partition with smallest part a and length k has twice its sum equal
to k(2a+k−1). Its two factors have opposite parities. The smaller one
is k, so the odd factor determines both k and a.
-/

namespace Conjectures.DivisorStaircase
open Finset

def total (p : ℕ×ℕ) := p.1*p.2+base p.1
def long (k a : ℕ) := 2*a+k-1
def encode (p : ℕ×ℕ) : ℕ×ℕ :=
  if Odd p.1 then (p.1,long p.1 p.2/2) else (long p.1 p.2,p.1/2)
def decode (q : ℕ×ℕ) : ℕ×ℕ :=
  if q.1<2*q.2 then (q.1,(2*q.2-q.1+1)/2) else (2*q.2,(q.1-2*q.2+1)/2)

theorem factor_sum {k a : ℕ} (hk : 0<k) (ha : 0<a) :
    2*total (k,a)=k*long k a := by
  have h := twice_tri k
  rw [←base_next,base_succ] at h
  have eq : long k a +1=2*a+k := by unfold long; omega
  have t := congrArg (k*·) eq
  change 2*(k*a+base k)=_
  nlinarith

theorem enc_props {k a : ℕ} (hk : 0<k) (ha : 0<a) :
    let q := encode (k,a)
    Odd q.1 ∧ 0<q.2 ∧ q.1*q.2=total (k,a) ∧ decode q=(k,a) ∧
      turnSign k*(2*(a:ℤ)-1)=2*(q.2:ℤ)-q.1 := by
  have fs := factor_sum hk ha
  have ll : k<long k a := by unfold long; omega
  have eq : long k a+1=2*a+k := by unfold long; omega
  by_cases h : Odd k
  · have ko := Nat.odd_iff.mp h
    have e : 2*(long k a/2)=long k a := by omega
    have t := congrArg (k*·) e
    simp only [encode,h,if_true,decode,Prod.fst,Prod.snd]
    rw [if_pos (show k<2*(long k a/2) by omega),turnSign,h.neg_one_pow]
    refine ⟨trivial,by omega,by nlinarith,by congr 1 <;> omega,?_⟩
    omega
  · have ko : k%2=0 := by rw [Nat.odd_iff] at h; omega
    have e : 2*(k/2)=k := by omega
    have t := congrArg (·*long k a) e
    have ho : Odd (long k a) := Nat.odd_iff.mpr (by omega)
    have he : Even k := Nat.even_iff.mpr ko
    simp only [encode,h,if_false,decode,Prod.fst,Prod.snd]
    rw [if_neg (show ¬long k a<2*(k/2) by omega),turnSign,he.neg_one_pow]
    refine ⟨ho,by omega,by nlinarith,by congr 1 <;> omega,?_⟩
    omega

theorem dec_props {d b : ℕ} (hd : Odd d) (hb : 0<b) :
    let p := decode (d,b)
    0<p.1 ∧ 0<p.2 ∧ encode p=(d,b) ∧ total p=d*b := by
  have odd := Nat.odd_iff.mp hd
  have nz : 0<d := by omega
  by_cases h : d<2*b
  · let a := (2*b-d+1)/2
    have ha : 0<a := by dsimp [a]; omega
    have l : long d a=2*b := by dsimp [long,a]; omega
    have e : encode (d,a)=(d,b) := by simp [encode,hd,l]
    have eq := (enc_props nz ha).2.2.1
    rw [e] at eq
    simpa only [decode,Prod.fst,Prod.snd,h,if_true] using
      (show 0<d ∧ 0<a ∧ encode (d,a)=(d,b) ∧ total (d,a)=d*b from ⟨nz,ha,e,eq.symm⟩)
  · let a := (d-2*b+1)/2
    have ha : 0<a := by dsimp [a]; omega
    have l : long (2*b) a=d := by dsimp [long,a]; omega
    have he : ¬Odd (2*b) := by rw [Nat.odd_iff]; omega
    have e : encode (2*b,a)=(d,b) := by simp [encode,he,l]
    have hz : 0<2*b := by omega
    have eq := (enc_props hz ha).2.2.1
    rw [e] at eq
    simpa only [decode,Prod.fst,Prod.snd,h,if_false] using
      (show 0<2*b ∧ 0<a ∧ encode (2*b,a)=(d,b) ∧ total (2*b,a)=d*b from ⟨hz,ha,e,eq.symm⟩)

def counted (n : ℕ) := ((Icc 1 n) ×ˢ (Icc 1 n)).filter fun p => total p≤n
def oddFactors (n : ℕ) := ((Icc 1 n) ×ˢ (Icc 1 n)).filter fun p : ℕ×ℕ => Odd p.1 ∧ p.1*p.2≤n

theorem mem_counted {n k a : ℕ} : (k,a)∈counted n ↔ 0<k ∧ 0<a ∧ total (k,a)≤n := by
  rw [counted,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc]
  change (((1≤k ∧ k≤n) ∧ 1≤a ∧ a≤n) ∧ k*a+base k≤n) ↔ 0<k ∧ 0<a ∧ k*a+base k≤n
  constructor
  · rintro ⟨⟨⟨hk,_⟩,ha,_⟩,h⟩; exact ⟨hk,ha,h⟩
  · rintro ⟨hk,ha,h⟩
    have := Nat.le_mul_of_pos_left a hk
    have := Nat.le_mul_of_pos_right k ha
    exact ⟨⟨⟨hk,by omega⟩,⟨ha,by omega⟩⟩,h⟩

theorem mem_factors {n d b : ℕ} : (d,b)∈oddFactors n ↔ Odd d ∧ 0<b ∧ d*b≤n := by
  simp only [oddFactors,mem_filter,mem_product,mem_Icc,Prod.fst,Prod.snd]
  constructor
  · tauto
  · rintro ⟨o,bp,h⟩
    have dp : 0<d := by have := Nat.odd_iff.mp o; omega
    have := Nat.le_mul_of_pos_left b dp
    have := Nat.le_mul_of_pos_right d bp
    exact ⟨⟨⟨dp,by omega⟩,⟨bp,by omega⟩⟩,o,h⟩

theorem sum_odd_factors {M : Type*} [AddCommMonoid M] (n : ℕ) (F G : ℕ×ℕ → M)
    (h : ∀ k a, 0<k → 0<a → F (k,a)=G (encode (k,a))) :
    ∑ p∈counted n, F p=∑ q∈oddFactors n, G q := by
  apply sum_bij' (fun p _ => encode p) (fun q _ => decode q)
  · rintro ⟨k,a⟩ m
    obtain ⟨hk,ha,hn⟩ := mem_counted.mp m
    obtain ⟨o,hp,eq,_,_⟩ := enc_props hk ha
    exact mem_factors.mpr ⟨o,hp,eq.le.trans hn⟩
  · rintro ⟨d,b⟩ m
    obtain ⟨ho,hb,hn⟩ := mem_factors.mp m
    obtain ⟨hk,ha,_,eq⟩ := dec_props ho hb
    exact mem_counted.mpr ⟨hk,ha,eq.le.trans hn⟩
  · rintro ⟨k,a⟩ m
    obtain ⟨hk,ha,_⟩ := mem_counted.mp m
    exact (enc_props hk ha).2.2.2.1
  · rintro ⟨d,b⟩ m
    obtain ⟨ho,hb,_⟩ := mem_factors.mp m
    exact (dec_props ho hb).2.2.1
  · rintro ⟨k,a⟩ m
    obtain ⟨hk,ha,_⟩ := mem_counted.mp m
    exact h k a hk ha

end Conjectures.DivisorStaircase

/-! # Signed odd divisor weights

Divisor complementation permutes all divisors of m. On the even
divisors, d ↦ 2(m/d) is another involution. Splitting the first sum
by parity and using the second involution evaluates the signed sum.
-/

namespace Conjectures.DivisorStaircase
open Finset

private theorem even_partner {m d : ℕ} (h : d∈m.divisors.filter (fun i => ¬Odd i)) :
    2*(m/d)∈m.divisors.filter (fun i => ¬Odd i) ∧ 2*(m/(2*(m/d)))=d := by
  obtain ⟨hm,ho⟩ := mem_filter.mp h
  obtain ⟨dv,nz⟩ := Nat.mem_divisors.mp hm
  obtain ⟨b,eq⟩ := dv
  have hd : 0<d := Nat.pos_of_dvd_of_pos ⟨b,eq⟩ (by omega)
  have hb : 0<b := by
    by_contra! hh
    have hz : b=0 := by omega
    rw [hz,Nat.mul_zero] at eq
    exact nz eq
  have even : Even d := Nat.even_iff.mpr (by rw [Nat.odd_iff] at ho; omega)
  obtain ⟨a,ha⟩ := even
  have m₁ : m=(2*b)*a := by rw [eq,ha]; ring
  have quot : m/d=b := by rw [eq,Nat.mul_div_cancel_left _ hd]
  rw [quot]
  refine ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨a,m₁⟩,nz⟩,?_⟩,?_⟩
  · rw [Nat.odd_iff]; omega
  · rw [m₁,Nat.mul_div_cancel_left _ (by omega)]; omega

theorem odd_weight (m : ℕ) :
    (∑ d∈m.divisors.filter Odd, (2*((m/d:ℕ):ℤ)-(d:ℤ)))=∑ d∈m.divisors, (d:ℤ) := by
  let E := m.divisors.filter (fun d => ¬Odd d)
  have ev : (∑ d∈E, 2*((m/d:ℕ):ℤ))=∑ d∈E, (d:ℤ) := by
    apply sum_bij' (fun d _ => 2*(m/d)) (fun d _ => 2*(m/d))
    · exact fun d h => (even_partner h).1
    · exact fun d h => (even_partner h).1
    · exact fun d h => (even_partner h).2
    · exact fun d h => (even_partner h).2
    · intro d _; push_cast; rfl
  have allq := Nat.sum_div_divisors m (fun d => (d:ℤ))
  have q := sum_filter_add_sum_filter_not m.divisors Odd (fun d => ((m/d:ℕ):ℤ))
  have a := sum_filter_add_sum_filter_not m.divisors Odd (fun d => (d:ℤ))
  change (∑ d∈E, 2*((m/d:ℕ):ℤ))=∑ d∈E, (d:ℤ) at ev
  rw [←mul_sum] at ev
  unfold E at ev
  rw [sum_sub_distrib,←mul_sum]
  linarith

theorem factors_by_total (n : ℕ) (F : ℕ×ℕ → ℤ) :
    (∑ p∈oddFactors n, F p)=∑ m∈Icc 1 n, ∑ d∈m.divisors.filter Odd, F (d,m/d) := by
  let prod := fun p : ℕ×ℕ => p.1*p.2
  have hm : ∀ p∈oddFactors n, prod p∈Icc 1 n := by
    rintro ⟨d,b⟩ h
    obtain ⟨o,hb,hn⟩ := mem_factors.mp h
    have hd : 0<d := by have := Nat.odd_iff.mp o; omega
    exact mem_Icc.mpr ⟨Nat.mul_pos hd hb,hn⟩
  rw [←sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro m h
  obtain ⟨hp,hn⟩ := mem_Icc.mp h
  apply sum_bij' (fun p _ => p.1) (fun d _ => (d,m/d))
  · rintro ⟨d,b⟩ h
    obtain ⟨h,e⟩ := mem_filter.mp h
    obtain ⟨o,_,_⟩ := mem_factors.mp h
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨b,e.symm⟩,by omega⟩,o⟩
  · intro d h
    obtain ⟨hd,o⟩ := mem_filter.mp h
    have dv := (Nat.mem_divisors.mp hd).1
    have e := Nat.mul_div_cancel' dv
    have hb : 0<m/d := Nat.div_pos (Nat.le_of_dvd hp dv) (Nat.pos_of_dvd_of_pos dv hp)
    exact mem_filter.mpr ⟨mem_factors.mpr ⟨o,hb,e.le.trans hn⟩,e⟩
  · rintro ⟨d,b⟩ h
    obtain ⟨h,e⟩ := mem_filter.mp h
    have o := (mem_factors.mp h).1
    have hd : 0<d := by have := Nat.odd_iff.mp o; omega
    change d*b=m at e
    simp [←e,Nat.mul_div_cancel_left _ hd]
  · intro _ _; rfl
  · rintro ⟨d,b⟩ h
    obtain ⟨h,e⟩ := mem_filter.mp h
    have o := (mem_factors.mp h).1
    have hd : 0<d := by have := Nat.odd_iff.mp o; omega
    change d*b=m at e
    simp [←e,Nat.mul_div_cancel_left _ hd]

end Conjectures.DivisorStaircase

/-! # Area from cumulative divisor sums -/

namespace Conjectures.DivisorStaircase
open Finset

theorem shift_sum {M : Type*} [AddCommMonoid M] (r : ℕ) (f : ℕ → M) :
    (∑ j∈range r, f (1+j))=∑ k∈Icc 1 r, f k := by
  induction r with
  | zero => simp
  | succ r ih => rw [sum_range_succ,sum_Icc_succ_top (by omega),ih,Nat.add_comm 1 r]

theorem sum_counted {M : Type*} [AddCommMonoid M] (n : ℕ) (F : ℕ×ℕ → M) :
    (∑ p∈counted n, F p)=∑ k∈Icc 1 n, ∑ a∈Icc 1 (levels n k), F (k,a) := by
  rw [counted,sum_filter,sum_product]
  apply sum_congr rfl
  intro k hk
  have hpos := (mem_Icc.mp hk).1
  rw [←sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext a
  change a∈(Icc 1 n).filter (fun a => total (k,a)≤n) ↔ _
  rw [mem_filter,mem_Icc,mem_Icc]
  have hh := level_ge (n:=n) (a:=a) hpos
  change (1≤a ∧ a≤n) ∧ k*a+base k≤n ↔ 1≤a ∧ a≤levels n k
  have := Nat.le_mul_of_pos_left a hpos
  by_cases ha : 0<a
  · specialize hh ha; omega
  · omega

theorem odd_sum_square (c : ℕ) : (∑ a∈Icc 1 c, (2*(a:ℤ)-1))=(c:ℤ)^2 := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [sum_Icc_succ_top (by omega),ih]
    push_cast
    ring

theorem stair_weight (n : ℕ) :
    edgeSum (0,0) (polygon n) =
      ∑ p∈counted n, turnSign p.1*(2*(p.2:ℤ)-1) := by
  rw [polygon_sum,shift_sum (rank n) (fun k => turnSign k*(levels n k:ℤ)^2),sum_counted]
  simp_rw [←mul_sum,odd_sum_square]
  apply sum_subset
  · apply Icc_subset_Icc le_rfl
    exact (le_tri _).trans (rank_le n)
  · intro k hk hn
    have hp := (mem_Icc.mp hk).1
    have notr : ¬k≤rank n := fun h => hn (mem_Icc.mpr ⟨hp,h⟩)
    have hz := level_zero hp (show n<tri k by have := le_rank (n:=n) (k:=k); omega)
    simp [hz]

def sigmaSum (n : ℕ) : ℤ := ∑ m∈Icc 1 n, ∑ d∈m.divisors, (d:ℤ)

theorem signed_area (n : ℕ) : edgeSum (0,0) (polygon n)=sigmaSum n := by
  rw [stair_weight,sum_odd_factors n _ (fun p => 2*(p.2:ℤ)-p.1),factors_by_total]
  · exact sum_congr rfl fun m _ => odd_weight m
  · intro k a hk ha
    exact (enc_props hk ha).2.2.2.2

end Conjectures.DivisorStaircase

/-! # Nonnegative changes in clipped staircase widths

Write a positive integer as v times its odd part u, with v a power of
two. Pair the odd divisor d with c = u/d. If one marks an even-length
partition, its partner marks a shorter odd-length partition with at
least the same smallest part. Cancellation works at every height t.
-/

namespace Conjectures.DivisorStaircase
open Finset

def partWidth (t : ℕ) (p : ℕ×ℕ) : ℤ := if t<p.2 then turnSign p.1 else 0
def factorWidth (t d b : ℕ) := partWidth t (decode (d,b))
def width (n t : ℕ) := ∑ p∈counted n, partWidth t p
def changeWidth (m t : ℕ) := ∑ d∈m.divisors.filter Odd, factorWidth t d (m/d)

theorem width_sum (n t : ℕ) : width n t=∑ m∈Icc 1 n, changeWidth m t := by
  unfold width changeWidth
  rw [sum_odd_factors n _ (fun q => partWidth t (decode q)),factors_by_total]
  · rfl
  · intro k a hk ha
    rw [(enc_props hk ha).2.2.2.1]

theorem width_term {t d b : ℕ} (o : Odd d) :
    factorWidth t d b =
      if d<2*b then (if t<(2*b-d+1)/2 then 1 else 0)
      else (if t<(d-2*b+1)/2 then -1 else 0) := by
  have he : Even (2*b) := ⟨b,by omega⟩
  by_cases h : d<2*b <;> simp [factorWidth,partWidth,decode,h,turnSign,o.neg_one_pow,he.neg_one_pow]

theorem width_pair {t v d c : ℕ} (hv : 0<v) (hd : Odd d) (hc : Odd c) :
    0≤factorWidth t d (v*c)+factorWidth t c (v*d) := by
  wlog hdc : d≤c generalizing d c
  · rw [add_comm]; exact this hc hd (by omega)
  have dp : 0<d := by have := Nat.odd_iff.mp hd; omega
  have cp : 0<c := by omega
  have d' := Nat.le_mul_of_pos_left d hv
  have c' := Nat.le_mul_of_pos_left c hv
  rw [width_term hd,width_term hc,if_pos (show d<2*(v*c) by omega)]
  by_cases h : c<2*(v*d)
  · rw [if_pos h]; split <;> split <;> omega
  · rw [if_neg h]; split <;> split <;> omega

theorem width_change_nonneg (m t : ℕ) : 0≤changeWidth m t := by
  by_cases hz : m=0
  · simp [changeWidth,hz]
  obtain ⟨s,u,uo,hm⟩ := Nat.exists_eq_two_pow_mul_odd hz
  let v := 2^s
  have hv : 0<v := by dsimp [v]; positivity
  change m=v*u at hm
  have up : 0<u := by have := Nat.odd_iff.mp uo; omega
  have divs : m.divisors.filter Odd=u.divisors := by
    ext d
    rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h,_⟩,o⟩
      rw [hm] at h
      exact ⟨(o.coprime_two_right.pow_right s).dvd_of_dvd_mul_left h,up.ne'⟩
    · rintro ⟨h,_⟩
      exact ⟨⟨hm ▸ dvd_mul_of_dvd_right h v,hz⟩,uo.of_dvd_nat h⟩
  have mdiv {d : ℕ} (hd : d∈u.divisors) : m/d=v*(u/d) := by
    have h := (Nat.mem_divisors.mp hd).1
    obtain ⟨c,e⟩ := h
    have dp : 0<d := Nat.pos_of_dvd_of_pos ⟨c,e⟩ up
    rw [hm,e,Nat.mul_div_cancel_left _ dp,show v*(d*c)=d*(v*c) by ring,
      Nat.mul_div_cancel_left _ dp]
  let W := fun d => factorWidth t d (v*(u/d))
  have w : changeWidth m t=∑ d∈u.divisors,W d := by
    rw [changeWidth,divs]
    exact sum_congr rfl fun d hd => congrArg (factorWidth t d) (mdiv hd)
  rw [w]
  have hsum : 0≤∑ d∈u.divisors, (W d+W (u/d)) := by
    apply sum_nonneg
    intro d hd
    have dv := (Nat.mem_divisors.mp hd).1
    have ho := uo.of_dvd_nat dv
    have qo := uo.of_dvd_nat (Nat.div_dvd_of_dvd dv)
    have eq : u/(u/d)=d := Nat.div_div_self dv up.ne'
    unfold W
    rw [eq]
    exact width_pair hv ho qo
  rw [sum_add_distrib,Nat.sum_div_divisors] at hsum
  change 0≤(∑ d∈u.divisors,W d)+(∑ d∈u.divisors,W d) at hsum
  omega

theorem width_mono (n t : ℕ) : width n t≤width (n+1) t := by
  rw [width_sum,width_sum,sum_Icc_succ_top (by omega)]
  have := width_change_nonneg (n+1) t
  omega

end Conjectures.DivisorStaircase

/-! # Diagonal coordinates of the symmetric path

Each up or left unit step decreases x−y by one. At a fixed distance
t from the diagonal, the y-coordinate counts the up steps already
taken. Clipping the cumulative counts at t computes this coordinate.
-/

namespace Conjectures.DivisorStaircase
open Finset

def climb (v : Bool) : List ℕ → ℕ → ℕ
  | [],_ => 0
  | d::ds,s => (if v then min d s else 0)+climb (!v) ds (s-d)

def clipped (t : ℕ) : List ℕ → ℤ
  | [] => 0
  | d::ds => ((d+ds.sum-t:ℕ):ℤ)-clipped t ds

theorem climb_clip (ds : List ℕ) (t : ℕ) (v : Bool) :
    (climb v ds (ds.sum-t):ℤ)=if v then clipped t ds else (ds.sum-t:ℕ)-clipped t ds := by
  induction ds generalizing v with
  | nil => cases v <;> simp [climb,clipped]
  | cons d ds ih =>
    have e : d+ds.sum-t-d=ds.sum-t := by omega
    have h : min d (d+ds.sum-t)+(ds.sum-t)=d+ds.sum-t := by omega
    cases v <;> simp only [List.sum_cons,climb,clipped,Bool.false_eq_true,if_false,if_true,
      Bool.not_true,Bool.not_false,e,Nat.cast_add,ih] <;> omega

theorem signed_clip {n k m : ℕ} (hk : 0<k) (he : levels n (k+m)=0) (t : ℕ) :
    turnSign k*clipped t (entries n k m)=
      ∑ j∈range m, turnSign (k+j)*((levels n (k+j)-t:ℕ):ℤ) := by
  induction m generalizing k with
  | zero => simp [entries,clipped]
  | succ m ih =>
    have u : k+(m+1)=k+1+m := by omega
    have e := ih (k:=k+1) (by omega) (u ▸ he)
    have sum := entry_sum (n:=n) (k:=k) (m:=m+1) hk
    rw [he,Nat.add_zero] at sum
    change run n k+(entries n (k+1) m).sum=levels n k at sum
    rw [sum_range_succ']
    simp only [entries,clipped,sum,Nat.add_zero]
    rw [show (∑ j∈range m, turnSign (k+(j+1))*((levels n (k+(j+1))-t:ℕ):ℤ))=
      ∑ j∈range m, turnSign (k+1+j)*((levels n (k+1+j)-t:ℕ):ℤ) by
        apply sum_congr rfl; intro j _; rw [show k+(j+1)=k+1+j by omega],←e,turn_next]
    ring

theorem width_columns (n t : ℕ) :
    width n t=∑ k∈Icc 1 n,turnSign k*((levels n k-t:ℕ):ℤ) := by
  rw [width,sum_counted]
  apply sum_congr rfl
  intro k _
  simp only [partWidth,Prod.fst,Prod.snd]
  rw [←sum_filter]
  have eq : (Icc 1 (levels n k)).filter (fun a => t<a)=Icc (t+1) (levels n k) := by
    ext a; simp only [mem_filter,mem_Icc]; omega
  rw [eq,sum_const,Nat.card_Icc]
  rw [show levels n k+1-(t+1)=levels n k-t by omega]
  simp [nsmul_eq_mul,mul_comm]

def halfRuns (n : ℕ) := entries n 1 (rank n)
def yVertex (n t : ℕ) := climb true (halfRuns n) (n-t)

theorem half_sum (n : ℕ) : (halfRuns n).sum=n := by
  have he : levels n (1+rank n)=0 := level_zero (by omega) (by rw [Nat.add_comm]; exact rank_lt n)
  have s := entry_sum (n:=n) (k:=1) (m:=rank n) (by decide)
  rw [he,Nat.add_zero] at s
  simpa [levels,base,halfRuns] using s

theorem ordinate (n t : ℕ) : (yVertex n t:ℤ)=width n t := by
  have he : levels n (1+rank n)=0 := level_zero (by omega) (by rw [Nat.add_comm]; exact rank_lt n)
  have h := signed_clip (k:=1) (by decide) he t
  rw [show turnSign 1=1 by decide,one_mul,shift_sum (rank n)
    (fun k => turnSign k*((levels n k-t:ℕ):ℤ))] at h
  have a := climb_clip (halfRuns n) t true
  rw [half_sum n,if_pos rfl] at a
  rw [yVertex,a,width_columns]
  change clipped t (entries n 1 (rank n))=_
  rw [h]
  apply sum_subset
  · exact Icc_subset_Icc le_rfl ((le_tri _).trans (rank_le n))
  · intro k hk hn
    have hp := (mem_Icc.mp hk).1
    have notr : ¬k≤rank n := fun h => hn (mem_Icc.mpr ⟨hp,h⟩)
    have hz := level_zero hp (show n<tri k by have := le_rank (n:=n) (k:=k); omega)
    simp [hz]

theorem vertex_nesting (n t : ℕ) : yVertex n t≤yVertex (n+1) t := by
  exact_mod_cast (show (yVertex n t:ℤ)≤(yVertex (n+1) t:ℤ) by
    rw [ordinate,ordinate]; exact width_mono n t)

end Conjectures.DivisorStaircase

/-! # Reflection, area, and nesting of the complete Dyck path -/

namespace Conjectures.DivisorStaircase
open Finset

def endpoint (p : Point) (v : Bool) : List ℕ → Point
  | [] => p
  | d::ds => endpoint (moved p v d) (!v) ds

theorem end_gap (p : Point) (v : Bool) (ds : List ℕ) :
    (endpoint p v ds).1-(endpoint p v ds).2=p.1-p.2-ds.sum := by
  induction ds generalizing p v with
  | nil => simp [endpoint]
  | cons d ds ih => cases v <;> simp [endpoint,ih,moved] <;> ring

private theorem two_last (p : Point) (qs : List Point) (q r : Point) :
    edgeSum p (qs++[q,r])=edgeSum p (qs++[q])+det q r := by
  induction qs generalizing p with
  | nil => simp [edgeSum]
  | cons v vs ih => simp [edgeSum,ih,add_assoc]

def halfPath (n : ℕ) : List Point := ((n:ℤ),0)::vertices (n,0) true (halfRuns n)
def fullPath (n : ℕ) : List Point := halfPath n++(halfPath n).reverse.map Prod.swap++[(0,0)]

theorem paired_walk (p : Point) (v : Bool) (ds : List ℕ) :
    let vs := vertices p v ds
    edgeSum p (vs++vs.reverse.map Prod.swap++[p.swap])=
      2*edgeSum p vs+det (endpoint p v ds) (endpoint p v ds).swap := by
  induction ds generalizing p v with
  | nil => simp [vertices,endpoint,edgeSum]
  | cons d ds ih =>
    let q := moved p v d
    let us := vertices q (!v) ds
    dsimp only
    simp only [vertices,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
      List.cons_append,List.append_assoc,edgeSum,endpoint]
    change det p q+edgeSum q (us++(us.reverse.map Prod.swap++[q.swap,p.swap]))=_
    have e := two_last q (us++us.reverse.map Prod.swap) q.swap p.swap
    have h := ih q (!v)
    change edgeSum q (us++us.reverse.map Prod.swap++[q.swap])=_ at h
    simp only [List.append_assoc,List.cons_append,List.nil_append] at e h ⊢
    rw [e,h]
    change det p q+(2*edgeSum q us+det (endpoint q (!v) ds) (endpoint q (!v) ds).swap+det q.swap p.swap)=
      2*(det p q+edgeSum q us)+det (endpoint q (!v) ds) (endpoint q (!v) ds).swap
    simp [det]; ring

theorem complete_area (n : ℕ) : edgeSum (0,0) (fullPath n)=2*sigmaSum n := by
  let p : Point := (n,0)
  let ds := halfRuns n
  let vs := vertices p true ds
  have h := paired_walk p true ds
  have e := end_gap p true ds
  have s : ds.sum=n := half_sum n
  rw [s] at e
  have diag : (endpoint p true ds).1=(endpoint p true ds).2 := by
    change _-_=(n:ℤ)-0-n at e; omega
  have zero : det (endpoint p true ds) (endpoint p true ds).swap=0 := by simp [det,diag]
  change edgeSum p (vs++vs.reverse.map Prod.swap++[p.swap])=
    2*edgeSum p vs+det (endpoint p true ds) (endpoint p true ds).swap at h
  rw [zero,add_zero] at h
  have old := signed_area n
  change edgeSum (0,0) (p::vs++[(0,0)])=sigmaSum n at old
  simp only [List.cons_append,edgeSum,edge_close,det,zero_mul,sub_self,zero_add] at old
  change edgeSum (0,0) ((p::vs)++(p::vs).reverse.map Prod.swap++[(0,0)])=_
  rw [edge_close]
  simp only [List.cons_append,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,edgeSum,
    det,zero_mul,sub_self,zero_add]
  change edgeSum p (vs++(vs.reverse.map Prod.swap++[p.swap]))=_
  rw [←List.append_assoc,h,old]

noncomputable def pathOrdinate (n : ℕ) (s : ℝ) : ℝ :=
  let t := ⌊|s|⌋₊
  let z := |s|-(t:ℝ)
  (1-z)*yVertex n t+z*yVertex n (t+1)

theorem path_nesting (n : ℕ) (s : ℝ) : pathOrdinate n s≤pathOrdinate (n+1) s := by
  let t := ⌊|s|⌋₊
  have h₁ := Nat.floor_le (abs_nonneg s)
  have h₂ := Nat.lt_floor_add_one |s|
  have a : 0≤|s|-(t:ℝ) := by dsimp [t]; linarith
  have b : 0≤1-(|s|-(t:ℝ)) := by dsimp [t]; linarith
  exact add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast vertex_nesting n t) b)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast vertex_nesting n (t+1)) a)

end Conjectures.DivisorStaircase

open Conjectures.DivisorStaircase
private theorem same_run {n k : ℕ} (hk : 0<k) : OMA.S_oeis_a237593.f n k=run n k := by
  change (consecutivePartitions n k).card-(consecutivePartitions n (k+1)).card=_
  rw [count_partitions n k hk,count_partitions n (k+1) (by omega)]
  rfl
private theorem same_lengths (n k m : ℕ) (hk : 0<k) : OMA.S_oeis_a237593.lengths n k m=entries n k m := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => simp only [OMA.S_oeis_a237593.lengths,entries,same_run hk,ih (k+1) (by omega)]
private theorem same_walk (p : Point) (v : Bool) (ds : List ℕ) : OMA.S_oeis_a237593.walk p v ds=vertices p v ds := by
  induction ds generalizing p v with
  | nil => rfl
  | cons d ds ih => simp only [OMA.S_oeis_a237593.walk,vertices,ih]; rfl
private theorem same_cross (p : Point) (qs : List Point) : OMA.S_oeis_a237593.crossSum p qs=edgeSum p qs := by
  induction qs generalizing p with
  | nil => rfl
  | cons q qs ih => simp only [OMA.S_oeis_a237593.crossSum,edgeSum,ih,det]
private theorem same_up (v : Bool) (ds : List ℕ) (j : ℕ) : OMA.S_oeis_a237593.upSteps v ds j=climb v ds j := by
  induction ds generalizing v j with
  | nil => rfl
  | cons d ds ih => simp only [OMA.S_oeis_a237593.upSteps,climb,ih]
private theorem same_y (n t : ℕ) : OMA.S_oeis_a237593.y n t=yVertex n t := by
  rw [OMA.S_oeis_a237593.y,same_up,same_lengths n 1 _ (by decide),show OMA.S_oeis_a237593.r n=rank n from (rank_sqrt n).symm]
  rfl
private theorem same_full (n : ℕ) : OMA.S_oeis_a237593.full n=fullPath n := by
  unfold OMA.S_oeis_a237593.full OMA.S_oeis_a237593.half fullPath halfPath
  rw [same_walk,same_lengths n 1 _ (by decide),show OMA.S_oeis_a237593.r n=rank n from (rank_sqrt n).symm]
  rfl
private theorem same_area (n : ℕ) : OMA.S_oeis_a237593.area2 n=2*sigmaSum n := by
  rw [OMA.S_oeis_a237593.area2,same_cross,same_full,complete_area,abs_of_nonneg]
  unfold sigmaSum
  positivity

theorem OMA.solution : type_of% @OMA.S_oeis_a237593.main := by
  refine ⟨fun n => same_area n,?_,?_⟩
  · intro n s _
    simp only [OMA.S_oeis_a237593.ordinate,same_y]
    exact path_nesting n s
  · intro n
    rw [same_area,same_area]
    unfold sigmaSum
    rw [Finset.sum_Icc_succ_top (by omega)]
    ring
