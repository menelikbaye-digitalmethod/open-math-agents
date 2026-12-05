import OMAReductions.R_oeis_a343268_R1
import Mathlib

/-!
An elementary covering argument for Conjecture 16 in the arXiv version of Madhusudan, Nowotka,
Rajasekaran and Shallit, "Lagrange's Theorem for Binary Squares",
https://arxiv.org/abs/1710.04247. The four summands are all positive.

For a power of two A, a repeated block of scale A has value (A+1)m
with A/2 ≤ m < A. Take A=Rq, R either 8 or 32. Multiplying by R
modulo A+1 changes the weights q+1 and 2q+1 to R-1 and R-2.
These consecutive weights cover a full residue system in the allowed
digit ranges. The large blocks absorb the quotient.

The bands [520q²,2080q²] meet end to end as q doubles. Below the first
band, a verified bitset records exact sums of four positive blocks.
-/

namespace BinaryFour
open OMA.S_oeis_a343268
private def Four (n : ℕ) : Prop := ∃ a b c d : ℕ, IsBinSquare a ∧ IsBinSquare b ∧ IsBinSquare c ∧ IsBinSquare d ∧ a+b+c+d=n
private def Scale (q : ℤ) := ∃ k : ℕ, q=2^(k+1)
private def Word (w : ℤ) := ∃ q m : ℤ, Scale q ∧ q≤2*m ∧ m<q ∧ w=(q+1)*m
private def ZFour (n : ℤ) := ∃ a b c d : ℤ, Word a ∧ Word b ∧ Word c ∧ Word d ∧ a+b+c+d=n

private lemma scale_pow (s : ℕ) {q : ℤ} (h : Scale q) : Scale ((2:ℤ)^s*q) := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨s+k,by rw [← pow_add]; congr 1⟩

private lemma word_nat {w : ℤ} (h : Word w) : ∃ a : ℕ, IsBinSquare a ∧ (a:ℤ)=w := by
  obtain ⟨q,m,⟨k,hq⟩,lo,hi,rfl⟩ := h
  subst q
  have hp : (0:ℤ)<2^k := by positivity
  rw [pow_succ] at lo hi ⊢
  have hm : 0 ≤ m := by omega
  lift m to ℕ using hm
  refine ⟨m*(2^(k+1)+1),⟨k+1,m,by omega,?_,?_,rfl⟩,?_⟩
  · simp; exact_mod_cast (show (2:ℤ)^k ≤ m by omega)
  · rw [pow_succ]; exact_mod_cast hi
  · push_cast; rw [pow_succ]; ring

private lemma to_four {n : ℕ} (h : ZFour n) : Four n := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,h⟩ := h
  obtain ⟨a',aa,rfl⟩ := word_nat ha
  obtain ⟨b',bb,rfl⟩ := word_nat hb
  obtain ⟨c',cc,rfl⟩ := word_nat hc
  obtain ⟨d',dd,rfl⟩ := word_nat hd
  exact ⟨a',b',c',d',aa,bb,cc,dd,by exact_mod_cast h⟩

/-- A consecutive interval of each residue class. The width conditions ensure
that solving for the first digit modulo u leaves the other digit in bounds. -/

private lemma correct8 (q n : ℤ) (hq : 256 ≤ q) :
    ∃ x y m : ℤ, q ≤ 2*x ∧ x<q ∧ q≤y ∧ y<2*q ∧
      n=(q+1)*x+(2*q+1)*y+(8*q+1)*m := by
  let lo := 7*((q+1)/2+6)+6*q
  let z := lo+(8*n-lo)%(8*q+1)
  let k := (8*n-lo)/(8*q+1)
  have hk : (8*q+1)*k+z=8*n := by
    dsimp [k,z]; have hh := Int.emod_add_mul_ediv (8*n-lo) (8*q+1); linarith
  have rz := Int.emod_nonneg (8*n-lo) (by omega : 8*q+1≠0)
  have rz' := Int.emod_lt_of_pos (8*n-lo) (by omega : 0<8*q+1)
  let low := max ((q+1)/2) ((z-6*(2*q-1)+6)/7)
  let x := low+(z-low)%6
  let y := (z-7*x)/6
  have hxy : 7*x+6*y=z := by dsimp [x,y]; omega
  have good : q≤2*x ∧ x<q ∧ q≤y ∧ y<2*q := by
    have bounds : lo ≤ z ∧ z < lo+8*q+1 := by dsimp [z]; omega
    dsimp [lo] at bounds
    by_cases hh : (q+1)/2 ≤ (z-6*(2*q-1)+6)/7
    · dsimp [x,y,low]; rw [max_eq_right hh]; omega
    · dsimp [x,y,low]; rw [max_eq_left (by omega : (z-6*(2*q-1)+6)/7 ≤ (q+1)/2)]; omega
  refine ⟨x,y,n-q*k-(x+y),good.1,good.2.1,good.2.2.1,good.2.2.2,?_⟩
  linear_combination q*hk + q*hxy

private lemma correct32 (q n : ℤ) (hq : 256 ≤ q) :
    ∃ x y m : ℤ, q ≤ 2*x ∧ x<q ∧ q≤y ∧ y<2*q ∧
      n=(q+1)*x+(2*q+1)*y+(32*q+1)*m := by
  let lo := 31*((q+1)/2+30)+30*q
  let z := lo+(32*n-lo)%(32*q+1)
  let k := (32*n-lo)/(32*q+1)
  have hk : (32*q+1)*k+z=32*n := by
    dsimp [k,z]; have hh := Int.emod_add_mul_ediv (32*n-lo) (32*q+1); linarith
  have rz := Int.emod_nonneg (32*n-lo) (by omega : 32*q+1≠0)
  have rz' := Int.emod_lt_of_pos (32*n-lo) (by omega : 0<32*q+1)
  let low := max ((q+1)/2) ((z-30*(2*q-1)+30)/31)
  let x := low+(z-low)%30
  let y := (z-31*x)/30
  have hxy : 31*x+30*y=z := by dsimp [x,y]; omega
  have good : q≤2*x ∧ x<q ∧ q≤y ∧ y<2*q := by
    have bounds : lo ≤ z ∧ z < lo+32*q+1 := by dsimp [z]; omega
    dsimp [lo] at bounds
    by_cases hh : (q+1)/2 ≤ (z-30*(2*q-1)+30)/31
    · dsimp [x,y,low]; rw [max_eq_right hh]; omega
    · dsimp [x,y,low]; rw [max_eq_left (by omega : (z-30*(2*q-1)+30)/31 ≤ (q+1)/2)]; omega
  refine ⟨x,y,n-q*k-(x+y),good.1,good.2.1,good.2.2.1,good.2.2.2,?_⟩
  linear_combination q*hk + q*hxy
private lemma small_bounds {q x y : ℤ} (hq : 0<q) (h1 : q ≤ 2*x) (h2 : x<q)
    (h3 : q ≤ y) (h4 : y<2*q) :
    5*q^2+3*q  ≤  2*((q+1)*x+(2*q+1)*y) ∧ (q+1)*x+(2*q+1)*y  ≤  5*q^2-2 := by
  constructor
  · nlinarith only [mul_nonneg (show 0  ≤  q+1 by omega) (show 0  ≤  2*x-q by omega),
      mul_nonneg (show 0  ≤  2*q+1 by omega) (show 0  ≤  y-q by omega)]
  · nlinarith only [mul_nonneg (show 0  ≤  q+1 by omega) (show 0  ≤  q-1-x by omega),
      mul_nonneg (show 0  ≤  2*q+1 by omega) (show 0  ≤  2*q-1-y by omega)]

private theorem cover {n q : ℤ} (sq : Scale q) (big : 256 ≤ q)
    (bottom : 520*q^2 ≤ n) (top : n ≤ 2080*q^2) : ZFour n := by
  have s2 : Scale (2*q) := by simpa using scale_pow 1 sq
  have s4 : Scale (4*q) := by convert scale_pow 2 sq using 1; norm_num
  have s8 : Scale (8*q) := by convert scale_pow 3 sq using 1; norm_num
  have s16 : Scale (16*q) := by convert scale_pow 4 sq using 1; norm_num
  have s32 : Scale (32*q) := by convert scale_pow 5 sq using 1; norm_num
  have hp : 0 ≤ 32*q+1 := by omega
  have surplus := mul_nonneg (show 0 ≤ q-256 by omega) (show 0 ≤ q by omega)
  by_cases low : n ≤ 960*q^2
  · obtain ⟨x,y,m,hx,hx',hy,hy',he⟩ := correct32 q (n-3) big
    obtain ⟨hmin,hmax⟩ := small_bounds (by omega) hx hx' hy hy'
    have ml : 16*q ≤ m := by
      by_contra! no
      nlinarith only [he,hmax,bottom,surplus,big,mul_nonneg hp (show 0 ≤ 16*q-1-m by omega)]
    have mu : m<32*q := by
      by_contra! no
      nlinarith only [he,hmin,low,surplus,big,mul_nonneg hp (show 0 ≤ m-32*q by omega)]
    exact ⟨_,_,_,3,⟨q,x,sq,hx,hx',rfl⟩,⟨2*q,y,s2,by omega,hy',rfl⟩,
      ⟨32*q,m,s32,by omega,mu,rfl⟩,⟨2,1,⟨0,by decide⟩,by decide,by decide,by decide⟩,by linarith only [he]⟩
  by_cases mid : n ≤ 1120*q^2
  · let fixed := (16*q+1)*(8*q)
    obtain ⟨x,y,m,hx,hx',hy,hy',he⟩ := correct8 (4*q) (n-fixed) (by omega)
    obtain ⟨hmin,hmax⟩ := small_bounds (by omega) hx hx' hy hy'
    dsimp [fixed] at he
    have ml : 16*q ≤ m := by
      by_contra! no
      nlinarith only [he,hmax,low,surplus,big,mul_nonneg hp (show 0 ≤ 16*q-1-m by omega)]
    have mu : m<32*q := by
      by_contra! no
      nlinarith only [he,hmin,mid,surplus,big,mul_nonneg hp (show 0 ≤ m-32*q by omega)]
    exact ⟨_,_,_,fixed,⟨4*q,x,s4,hx,hx',rfl⟩,⟨8*q,y,s8,by omega,by omega,rfl⟩,
      ⟨32*q,m,s32,by omega,mu,rfl⟩,⟨16*q,8*q,s16,by omega,by omega,rfl⟩,by dsimp [fixed]; linarith only [he]⟩
  · obtain ⟨x,y,m,hx,hx',hy,hy',he⟩ := correct8 (4*q) n (by omega)
    obtain ⟨hmin,hmax⟩ := small_bounds (by omega) hx hx' hy hy'
    have ml : 32*q ≤ m := by
      by_contra! no
      nlinarith only [he,hmax,mid,surplus,big,mul_nonneg hp (show 0 ≤ 32*q-1-m by omega)]
    have mu : m ≤ 64*q-2 := by
      by_contra! no
      nlinarith only [he,hmin,top,surplus,big,mul_nonneg hp (show 0 ≤ m-(64*q-1) by omega)]
    refine ⟨_,_,_,_,⟨4*q,x,s4,hx,hx',rfl⟩,⟨8*q,y,s8,by omega,by omega,rfl⟩,
      ⟨32*q,m/2,s32,by omega,by omega,rfl⟩,⟨32*q,m-m/2,s32,by omega,by omega,rfl⟩,?_⟩
    linear_combination -he

private lemma find_scale (n : ℕ) (h : 520*256^2 ≤ n) :
    ∃ q : ℕ, Scale q ∧ 256 ≤ q ∧ 520*q^2 ≤ n ∧ n ≤ 2080*q^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hi : n ≤ 2080*256^2
    · exact ⟨256,⟨7,by decide⟩,by decide,h,hi⟩
    obtain ⟨q,s,b,lo,up⟩ := ih (n-1) (by omega) (by omega)
    by_cases last : n  ≤  2080*q^2
    · exact ⟨q,s,b,by omega,last⟩
    · have boundary : n=2080*q^2+1 := by omega
      refine ⟨2*q,?_,by omega,?_,?_⟩
      · push_cast
        simpa using scale_pow 1 s
      · rw [boundary]; nlinarith
      · rw [boundary]; nlinarith [Nat.mul_self_le_mul_self b]

/-- Extend a sumset by an arithmetic progression of length 2^i and step s. -/
private def spread (s : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | i+1, a => spread s i (a ||| (a <<< (s*2^i)))

private def bands (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => bands a i ||| (spread (2^(i+1)+1) i a <<< ((2^(i+1)+1)*2^i))

private lemma from_shift {a k n : ℕ} (h : (a <<< k).testBit n = true) :
    k ≤ n ∧ a.testBit (n-k) = true := by
  simpa [Nat.testBit_shiftLeft] using h

private lemma from_spread (s i a n : ℕ) (h : (spread s i a).testBit n = true) :
    ∃ j < 2^i, ∃ m, a.testBit m = true ∧ n=m+s*j := by
  induction i generalizing a n with
  | zero => exact ⟨0,by decide,n,h,by simp⟩
  | succ i ih =>
    obtain ⟨j,hj,m,hm,hn⟩ := ih _ _ h
    rw [Nat.testBit_lor,Bool.or_eq_true] at hm
    rcases hm with hm|hm
    · exact ⟨j,by rw [pow_succ];omega,m,hm,hn⟩
    · obtain ⟨le,bit⟩ := from_shift hm
      refine ⟨2^i+j,by rw [pow_succ];omega,m-s*2^i,bit,?_⟩
      rw [Nat.mul_add]; omega

private lemma from_bands (a k n : ℕ) (h : (bands a k).testBit n = true) :
    ∃ m v, a.testBit m = true ∧ IsBinSquare v ∧ n=m+v := by
  induction k with
  | zero => simp [bands] at h
  | succ i ih =>
    rw [bands,Nat.testBit_lor,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ih h
    obtain ⟨le,bit⟩ := from_shift h
    obtain ⟨j,hj,m,b,eq⟩ := from_spread _ _ _ _ bit
    let s := 2^(i+1)+1
    refine ⟨m,(2^i+j)*s,b,⟨i+1,2^i+j,by omega,by simp,by rw [pow_succ];omega,rfl⟩,?_⟩
    dsimp [s] at *
    rw [Nat.add_mul,Nat.mul_comm (2^i),Nat.mul_comm j]; omega

private def mask : ℕ := bands (bands (bands (bands 1 12) 12) 12) 12

private theorem four_passes_sound (k n : ℕ)
    (h : (bands (bands (bands (bands 1 k) k) k) k).testBit n = true) : Four n := by
  obtain ⟨m3,d,h3,hd,e3⟩ := from_bands _ _ _ h
  obtain ⟨m2,c,h2,hc,e2⟩ := from_bands _ _ _ h3
  obtain ⟨m1,b,h1,hb,e1⟩ := from_bands _ _ _ h2
  obtain ⟨m0,a,h0,ha,e0⟩ := from_bands _ _ _ h1
  have hm0 : m0=0 := by
    cases m0 with
    | zero => rfl
    | succ k => simp [Nat.testBit_succ] at h0
  exact ⟨a,b,c,d,ha,hb,hc,hd,by omega⟩

private def limit : ℕ := 520*256^2
private def window : ℕ := (1 <<< (limit-1773))-1
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem certificate : ((mask >>> 1773) &&& window) = window := by decide

private lemma read_window {a low high n : ℕ} (hl : low≤n) (hh : n<high)
    (h : (a >>> low) &&& ((1 <<< (high-low))-1) = (1 <<< (high-low))-1) :
    a.testBit n = true := by
  have e := congrArg (fun v : ℕ => v.testBit (n-low)) h
  have b : ((1 <<< (high-low))-1 : ℕ).testBit (n-low) = true := by
    rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]
    simp only [decide_eq_true_eq]; omega
  simpa [Nat.testBit_land,Nat.testBit_shiftRight,b,show low+(n-low)=n by omega,
    show n-low+low=n by omega] using e

private theorem finite_range {n : ℕ} (lower : 1773 ≤ n) (upper : n < limit) : Four n :=
  four_passes_sound 12 n (read_window (a:=mask) lower upper certificate)


theorem every_above_1772 {n : ℕ} (h : 1772 < n) :
    ∃ a b c d : ℕ, IsBinSquare a ∧ IsBinSquare b ∧ IsBinSquare c ∧ IsBinSquare d ∧
      a+b+c+d=n := by
  by_cases small : n<limit
  · exact finite_range (by omega) small
  obtain ⟨q,s,b,lo,hi⟩ := find_scale n (Nat.le_of_not_gt small)
  apply to_four
  exact cover s (by exact_mod_cast b) (by exact_mod_cast lo) (by exact_mod_cast hi)

private lemma into_spread {a m : ℕ} (b : a.testBit m=true) (s i j : ℕ) (hj : j<2^i) :
    (spread s i a).testBit (m+s*j)=true := by
  induction i generalizing a m j with
  | zero =>
    have : j=0 := by simpa using hj
    simpa [this,spread] using b
  | succ i ih =>
    rw [spread]
    by_cases small : j<2^i
    · apply ih _ j small; simp [b]
    · have eq : m+s*j=(m+s*2^i)+s*(j-2^i) := by
        rw [Nat.add_assoc,← Nat.mul_add,show 2^i+(j-2^i)=j by omega]
      rw [eq]
      apply ih _ (j-2^i) (by rw [pow_succ] at hj; omega)
      simp [Nat.testBit_shiftLeft,b]

private lemma into_bands {a m i k j : ℕ} (b : a.testBit m=true) (hk : i<k) (hj : j<2^i) :
    (bands a k).testBit (m+(2^(i+1)+1)*(2^i+j))=true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [bands,Nat.testBit_lor,Bool.or_eq_true]
    rcases Nat.lt_or_ge i k with il|il
    · exact Or.inl (ih il)
    have : i=k := by omega
    subst i
    right
    rw [Nat.mul_add,Nat.testBit_shiftLeft]
    have e := into_spread b (2^(k+1)+1) k j hj
    simpa [show (2^(k+1)+1)*2^k  ≤  m+((2^(k+1)+1)*2^k+(2^(k+1)+1)*j) by omega,
      show m+((2^(k+1)+1)*2^k+(2^(k+1)+1)*j)-(2^(k+1)+1)*2^k=m+(2^(k+1)+1)*j by omega] using e

private lemma add_small {a m v : ℕ} (b : a.testBit m=true)
    (hv : IsBinSquare v) (upper : v ≤ 1772) : (bands a 5).testBit (m+v)=true := by
  obtain ⟨k,x,hk,hl,hu,rfl⟩ := hv
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  simp only [Nat.succ_sub_one] at hl
  have hi : i<5 := by
    by_contra! no
    have h1 := Nat.pow_le_pow_right (by decide : 0<2) no
    have h2 := Nat.pow_le_pow_right (by decide : 0<2) (show 6 ≤ i+1 by omega)
    norm_num at h1 h2
    have lower := Nat.mul_le_mul (show 32 ≤ x by omega) (show 65 ≤ 2^(i+1)+1 by omega)
    exact (by decide : ¬(32*65 : ℕ) ≤ 1772) (le_trans lower upper)
  have h := into_bands b (k:=5) (j:=x-2^i) hi (by rw [pow_succ] at hu; omega)
  rwa [show 2^i+(x-2^i)=x by omega,Nat.mul_comm (2^(i+1)+1)] at h

private def smallMask := bands (bands (bands (bands 1 5) 5) 5) 5
private lemma small_complete {n : ℕ} (le : n ≤ 1772) (h : Four n) : smallMask.testBit n=true := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,rfl⟩ := h
  have h0 : (1:ℕ).testBit 0=true := by decide
  have h1 := add_small h0 ha (by omega)
  exact add_small (add_small (add_small (by simpa using h1) hb (by omega)) hc (by omega)) hd (by omega)

/-- The 112 exceptions in the positive-summand conjecture, including zero. -/
def exceptions : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16,
   17, 18, 20, 21, 22, 23, 25, 27, 28, 29, 30, 32, 34, 35, 37, 39,
   41, 42, 44, 46, 47, 49, 51, 53, 56, 58, 62, 65, 67, 74, 83, 88,
   95, 100, 104, 107, 109, 113, 116, 122, 125, 131, 134, 140, 143, 148, 149, 155,
   158, 160, 161, 167, 170, 173, 175, 182, 184, 368, 385, 402, 407, 419, 424, 436,
   441, 458, 475, 492, 509, 526, 543, 552, 560, 569, 587, 599, 608, 613, 620, 625,
   638, 647, 653, 671, 686, 698, 713, 1508, 1541, 1574, 1607, 1640, 1673, 1706, 1739, 1772]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma checked_list : ∀ i : Fin 1773, (smallMask.testBit i = false ↔ i.val ∈ exceptions) := by decide

/-- Exactly the listed numbers fail to be a sum of four positive binary squares. -/
theorem classification (n : ℕ) : (¬ ∃ a b c d : ℕ, IsBinSquare a ∧ IsBinSquare b ∧
    IsBinSquare c ∧ IsBinSquare d ∧ a+b+c+d=n) ↔ n ∈ exceptions := by
  change (¬ Four n) ↔ _
  by_cases le : n ≤ 1772
  · have eq := checked_list ⟨n,by omega⟩
    change (smallMask.testBit n=false ↔ n ∈ exceptions) at eq
    constructor
    · intro no; apply eq.mp; cases h : smallMask.testBit n
      · rfl
      · exact (no (four_passes_sound 5 n h)).elim
    · intro mem h
      have e := eq.mpr mem
      rw [small_complete le h] at e
      contradiction
  · have bound : ∀ k ∈ exceptions, k ≤ 1772 := by decide
    exact ⟨fun no => (no (every_above_1772 (by omega))).elim,fun mem => (le (bound n mem)).elim⟩

/-- The greatest exceptional integer in the original OEIS formulation. -/
theorem last_exception : IsGreatest {n : ℕ | ¬ ∃ a b c d : ℕ, IsBinSquare a ∧
    IsBinSquare b ∧ IsBinSquare c ∧ IsBinSquare d ∧ a+b+c+d=n} 1772 := by
  refine ⟨(classification 1772).mpr (by decide),?_⟩
  intro n no
  by_contra! h
  exact no (every_above_1772 h)

end BinaryFour

theorem OMA.solution : OMA.R_oeis_a343268_R1.H2 := by
  intro n hn
  exact BinaryFour.last_exception.2 hn
