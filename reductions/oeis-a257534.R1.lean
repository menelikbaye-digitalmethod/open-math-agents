import OMAStatements.S_oeis_a257534
import Mathlib

/-! A forbidden interval near the leading decimal 0.666… for OEIS A257534.
Contribution by @minimumnz. The source is https://oeis.org/A257534. -/
namespace OMA.R_oeis_a257534_R1
open OMA.S_oeis_a257534

lemma word_bounds (l : List ℕ) (good : ∀ d ∈ l, 4 ≤ d ∧ d ≤ 7) :
    4 * 10^l.length ≤ 9 * Nat.ofDigits 10 l + 4 ∧
    9 * Nat.ofDigits 10 l + 7 ≤ 7 * 10^l.length := by
  induction l with
  | nil => decide
  | cons d l ih =>
    have hd := good d (by simp)
    have ⟨lo,hi⟩ := ih (fun i h => good i (List.mem_cons_of_mem _ h))
    simp only [List.length_cons, pow_succ, Nat.ofDigits_cons]
    constructor <;> omega

lemma decode (l : List ℕ) (good : ∀ d ∈ l, 4 ≤ d ∧ d ≤ 7) :
    Nat.digits 10 (Nat.ofDigits 10 l) = l :=
  Nat.digits_ofDigits 10 (by decide) l (fun d h => by obtain ⟨_,b⟩ := good d h; omega)
    (fun h => by have b := (good _ (List.getLast_mem h)).1; omega)

lemma ten_mod_three (L : ℕ) : ∃ j : ℕ, 10^L = 3*j+1 := by
  induction L with
  | zero => exact ⟨0,rfl⟩
  | succ L ih =>
    obtain ⟨j,h⟩ := ih
    exact ⟨10*j+3,by rw [pow_succ,h];ring⟩

/-- Every eligible square has twice as many digits as its root. Both endpoints
of the digit interval matter for the lower estimate on the root. -/
lemma square_shape (n : ℕ) (ok : P1 n) (sq : P1 (n^2)) :
    let L := (Nat.digits 10 n).length
    let T := 10^L
    10 ≤ T ∧ (Nat.digits 10 (n^2)).length = 2*L ∧ 2*T ≤ 3*n := by
  intro L T
  have nz : L ≠ 0 := by
    intro h
    have nil : Nat.digits 10 n = [] := List.length_eq_zero_iff.mp h
    have h4 := ok.2.1
    rw [nil] at h4
    exact List.not_mem_nil h4
  have t10 : 10 ≤ T := Nat.le_trans (by decide : 10 ≤ 10^1)
    (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ L))
  have b := word_bounds _ ok.1
  rw [Nat.ofDigits_digits] at b
  change 4*T ≤ 9*n+4 ∧ 9*n+7 ≤ 7*T at b
  have nt : n < T := by omega
  have tn : T ≤ 3*n := by omega
  have t2 : T*T = 10^(2*L) := by dsimp [T];rw [two_mul,pow_add]
  have upper : (Nat.digits 10 (n^2)).length ≤ 2*L := by
    apply (Nat.digits_length_le_iff (by decide : 1<10) _).2
    rw [←t2,pow_two];exact Nat.mul_self_lt_mul_self nt
  have len : (Nat.digits 10 (n^2)).length = 2*L := by
    by_contra! h
    have short := Nat.pow_le_pow_right (by decide : 0<10)
      (show (Nat.digits 10 (n^2)).length+1 ≤ 2*L by omega)
    rw [pow_succ,←t2] at short
    have small := Nat.lt_base_pow_length_digits (b:=10) (m:=n^2) (by decide)
    nlinarith only [short,small,Nat.mul_le_mul tn tn,Nat.zero_le (n*n)]
  refine ⟨t10,len,?_⟩
  have s := (word_bounds _ sq.1).1
  rw [Nat.ofDigits_digits,len,←t2] at s
  by_contra! below
  have comp := Nat.mul_le_mul (show 3*n+1 ≤ 2*T by omega) (show 3*n+1 ≤ 2*T by omega)
  nlinarith only [s,comp,t10,tn]

private lemma digit_bound (l : List ℕ) (ok : ∀ d ∈ l, 4≤d ∧ d≤7)
    {k : ℕ} (hk : k<l.length) : let d := Nat.ofDigits 10 l / 10^k % 10
    4≤d ∧ d≤7 := by
  dsimp only
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop k (by decide) l (fun d h => by have := ok d h;omega)]
  cases h : l.drop k with
  | nil =>
    have len := congrArg List.length h
    simp only [List.length_drop,List.length_nil] at len;omega
  | cons d tl =>
    have mem : d ∈ l.drop k := by rw [h];simp
    have bd := ok d ((List.drop_sublist k l).subset mem)
    simpa [Nat.ofDigits_cons,Nat.mod_eq_of_lt (show d<10 by omega)] using bd

private lemma digit_of_good {n k : ℕ} (ok : P1 n) (hk : k<(Nat.digits 10 n).length) :
    4 ≤ n / 10^k % 10 ∧ n / 10^k % 10 ≤ 7 := by
  simpa only [Nat.ofDigits_digits] using digit_bound _ ok.1 hk

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
/-- The low-digit sieve keeps just roots whose square also has allowed low
digits. Eight columns already exclude two possible values of the central carry. -/
lemma suffix_certificates :
    ∃ S : ℕ → List ℕ,
      (∀ n, P1 n → P1 (n^2) → ∀ k ≤ (Nat.digits 10 n).length, n % 10^k ∈ S k) ∧
      (∀ x ∈ S 8, ∀ w ∈ [2,5], ¬ ∀ d ∈ Nat.digits 10
        ((88888889 * (12*x + 100000000 - w)) % 100000000), 4 ≤ d ∧ d ≤ 7) ∧
      (∀ x ∈ (List.range 13).flatMap S, P1 x → P1 (x^2) →
          x ∈ ({74,74476,74474476} : Finset ℕ)) ∧
      (∀ x ∈ S 2, x=66 ∨ x=74 ∨ x=76) := by
  let S : ℕ → List ℕ := fun i => Nat.rec [0] (fun k prev =>
    prev.flatMap (fun u => ([4,5,6,7].map (fun d => u+10^k*d)).filter
      (fun v => let t := v^2 / 10^k % 10; decide (4 ≤ t ∧ t ≤ 7)))) i
  refine ⟨S,?_,?_,?_,?_⟩
  · intro n ok sq k hk
    obtain ⟨_,len,_⟩ := square_shape n ok sq
    induction k with
    | zero => simp [S];omega
    | succ k ih =>
      have h := ih (by omega)
      let M := 10^k
      let x := n % (M*10)
      have expand : x=n%M+M*(n/M%10) := Nat.mod_mul
      have bd := digit_of_good ok (show k<(Nat.digits 10 n).length by omega)
      change 4≤n/M%10 ∧ n/M%10≤7 at bd
      have digits : n/M%10 ∈ [4,5,6,7] := by simp only [List.mem_cons];omega
      have bs := digit_of_good sq (show k<(Nat.digits 10 (n^2)).length by omega)
      have same : x^2/M%10 = n^2/M%10 := by
        rw [←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self]
        exact congrArg (· / M) ((Nat.mod_modEq n (M*10)).pow 2)
      change n%(10^k*10) ∈ (S k).flatMap _
      apply List.mem_flatMap.mpr
      refine ⟨n%M,h,List.mem_filter.mpr ⟨?_,?_⟩⟩
      · exact List.mem_map.mpr ⟨n/M%10,digits,expand.symm⟩
      · apply decide_eq_true
        change 4≤x^2/M%10 ∧ x^2/M%10≤7
        rwa [same]
  · decide
  · unfold P1
    decide
  · decide

/-- The square's upper half, and every nonempty final word of that half,
inherit the original digit restrictions. -/
private lemma low_word_good (l : List ℕ) (good : ∀ d ∈ l, 4≤d ∧ d≤7) (k : ℕ) :
    ∀ d ∈ Nat.digits 10 ((Nat.ofDigits 10 l) % 10^k), 4≤d ∧ d≤7 := by
  have t (d : ℕ) (h : d ∈ l.take k) := good d ((List.take_sublist k l).subset h)
  rw [Nat.ofDigits_mod_pow_eq_ofDigits_take k (by decide) l (fun d h => by have := good d h;omega),decode _ t]
  exact t

private lemma inverse_carry {n y t w : ℕ} (hw : w≤5)
    (eq : 9*y + 4*(100000000*t)+w=12*n) :
    y%100000000 =
      (88888889*(12*(n%100000000)+100000000-w))%100000000 := by
  have split := Nat.mod_add_div n 100000000
  have e : 12*(n%100000000)+100000000-w + 100000000*(12*(n/100000000)) =
      9*y+100000000*(4*t+1) := by omega
  have j := congrArg (· % 100000000) e
  simp only [Nat.add_mul_mod_self_left] at j
  have mul := (show 12*(n%100000000)+100000000-w ≡ 9*y [MOD 100000000] from j).mul_left 88888889
  change _ % _ = _ % _ at mul
  rw [show 88888889*(9*y)=y+100000000*(8*y) by ring,Nat.add_mul_mod_self_left] at mul
  exact mul.symm

private lemma carry_values (T n c y x j : ℤ) (big : 10≤T) (C : 3*n=2*T+c)
    (close : c^2+4<5*T) (modulus : T=3*j+1) (square : n^2=x+T*y)
    (lo : 4*T≤9*x+4) (hi : 9*x+7≤7*T) :
    9*y+4*T+2=12*n ∨ 9*y+4*T+5=12*n := by
  let w := 12*n-4*T-9*y
  have ident : T*w+c^2=9*x := by
    dsimp [w]
    linear_combination 9*square + (-(3*n-2*T+c))*C
  have lower : -1<w := by
    by_contra! bad
    have scaled := mul_le_mul_of_nonneg_left bad (show 0≤T by omega)
    nlinarith only [scaled,ident,lo,close]
  have upper : w<7 := by
    by_contra! bad
    have scaled := mul_le_mul_of_nonneg_left bad (show 0≤T by omega)
    nlinarith only [scaled,ident,hi,sq_nonneg c]
  dsimp [w] at lower upper
  omega

set_option maxHeartbeats 1000000 in
/-- If n and its square pass the digit test and n has at least eight digits,
the displacement c = 3n - 2 · 10^L has c² + 4 ≥ 5 · 10^L. -/
theorem square_gap {n : ℕ} (ok : P1 n) (sq : P1 (n^2))
    (long : 8 ≤ (Nat.digits 10 n).length) :
    let T := 10^(Nat.digits 10 n).length
    5*T ≤ (3*n-2*T)^2+4 := by
  intro T
  by_contra! close
  let L := (Nat.digits 10 n).length
  obtain ⟨big,len,side⟩ := square_shape n ok sq
  change 10≤T at big
  change _=2*L at len
  change 2*T≤3*n at side
  let c := 3*n-2*T
  have eqc : 3*n=2*T+c := by dsimp [c];omega
  change c^2+4<5*T at close
  let lo := (Nat.digits 10 (n^2)).take L
  let hi := (Nat.digits 10 (n^2)).drop L
  have split : lo++hi=Nat.digits 10 (n^2) := List.take_append_drop ..
  have llen : lo.length=L := by simp [lo,len];omega
  have low (d : ℕ) (h : d ∈ lo) := sq.1 d ((List.take_sublist ..).subset h)
  have high (d : ℕ) (h : d ∈ hi) := sq.1 d ((List.drop_sublist ..).subset h)
  let x := Nat.ofDigits 10 lo
  let y := Nat.ofDigits 10 hi
  have val : n^2=x+T*y := by
    change n^2=Nat.ofDigits 10 lo + 10^L * Nat.ofDigits 10 hi
    rw [←llen,←Nat.ofDigits_append,split,Nat.ofDigits_digits]
  obtain ⟨lb,ub⟩ := word_bounds lo low
  rw [llen] at lb ub
  change 4*T≤9*x+4 at lb
  change 9*x+7≤7*T at ub
  obtain ⟨j,mj⟩ := ten_mod_three L
  change T=3*j+1 at mj
  have possibilities : 9*y+4*T+2=12*n ∨ 9*y+4*T+5=12*n := by
    exact_mod_cast carry_values T n c y x j (by exact_mod_cast big) (by exact_mod_cast eqc)
      (by exact_mod_cast close) (by exact_mod_cast mj) (by exact_mod_cast val)
      (by exact_mod_cast lb) (by exact_mod_cast ub)
  obtain ⟨w,hw,eq⟩ : ∃ w ∈ [2,5], 9*y+4*T+w=12*n := by
    rcases possibilities with h|h
    · exact ⟨2,by decide,h⟩
    · exact ⟨5,by decide,h⟩
  obtain ⟨t,ht⟩ := Nat.pow_dvd_pow 10 long
  change T=100000000*t at ht
  rw [ht] at eq
  have smallw : w ≤ 5 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl <;> decide
  have iv := inverse_carry (n:=n) (y:=y) (t:=t) (w:=w) smallw eq
  obtain ⟨S,sieve,cert,_,_⟩ := suffix_certificates
  have prod := low_word_good hi high 8
  change ∀ d ∈ Nat.digits 10 (y%100000000), _ at prod
  rw [iv] at prod
  exact cert (n%100000000) (sieve n ok sq 8 long) w hw prod

private lemma value_sixes (r : ℕ) :
    3*Nat.ofDigits 10 (List.replicate r 6)+2 = 2*10^r := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [List.replicate_succ,Nat.ofDigits_cons,pow_succ];omega

/-- A long eligible root cannot start with r sixes followed by at most r+1
arbitrary digits. Lists in Nat.digits run from least to most significant. -/
theorem short_initial_run {n r : ℕ} (tail : List ℕ) (ok : P1 n) (sq : P1 (n^2))
    (long : 8 ≤ (Nat.digits 10 n).length)
    (shape : Nat.digits 10 n = tail ++ List.replicate r 6) : r+1 < tail.length := by
  by_contra! short
  let B := 10^tail.length
  let T := 10^(Nat.digits 10 n).length
  let c := 3*n-2*T
  obtain ⟨big,_,side⟩ := square_shape n ok sq
  change 10≤T at big
  change 2*T≤3*n at side
  have eqc : c+2*T=3*n := by dsimp [c];omega
  have val : n = Nat.ofDigits 10 tail + B*Nat.ofDigits 10 (List.replicate r 6) := by
    rw [←Nat.ofDigits_digits 10 n,shape,Nat.ofDigits_append]
  have t : T=B*10^r := by dsimp [T,B]; rw [shape,List.length_append,List.length_replicate,pow_add]
  have tailGood (d : ℕ) (h : d∈tail) : 4≤d ∧ d≤7 :=
    ok.1 d (shape ▸ List.mem_append_left _ h)
  have upper := (word_bounds tail tailGood).2
  change 9*Nat.ofDigits 10 tail+7≤7*B at upper
  have small : 3*c≤B := by
    rw [t] at eqc
    nlinarith only [eqc,val,upper,congrArg (fun z => B*z) (value_sixes r)]
  have scale : B*B ≤ T*10 := by
    have lim := Nat.pow_le_pow_right (by decide : 0<10) (show 2*tail.length ≤ tail.length+r+1 by omega)
    rw [show 2*tail.length=tail.length+tail.length by omega,pow_add,pow_succ,pow_add] at lim
    rwa [t]
  have gap : 5*T≤c^2+4 := square_gap ok sq long
  nlinarith only [gap,scale,Nat.mul_le_mul small small,big]

/-- For a decimal split into high part a and low part b, the next block
of square digits is determined by the cross term and the carry out of b². -/
lemma middle_block (a b B : ℕ) (positive : 0<B) :
    (a*B+b)^2/B%B=(b^2/B+2*a*b)%B := by
  rw [show (a*B+b)^2=b^2+B*(2*a*b+B*(a*a)) by ring,Nat.add_mul_div_left _ _ positive]
  rw [←Nat.add_assoc,Nat.add_mul_mod_self_left]

/-- Exclusion of large candidates ending in 66, outside the proved gap. -/
def H1 : Prop := ∀ n : ℕ, 12 < (Nat.digits 10 n).length → n % 100 = 66 →
  (let T := 10^(Nat.digits 10 n).length; 5*T ≤ (3*n-2*T)^2+4) →
  ¬ (P1 n ∧ P1 (n^2))

/-- Exclusion of large candidates ending in 74, outside the proved gap. -/
def H2 : Prop := ∀ n : ℕ, 12 < (Nat.digits 10 n).length → n % 100 = 74 →
  (let T := 10^(Nat.digits 10 n).length; 5*T ≤ (3*n-2*T)^2+4) →
  ¬ (P1 n ∧ P1 (n^2))

/-- Exclusion of large candidates ending in 76, outside the proved gap. -/
def H3 : Prop := ∀ n : ℕ, 12 < (Nat.digits 10 n).length → n % 100 = 76 →
  (let T := 10^(Nat.digits 10 n).length; 5*T ≤ (3*n-2*T)^2+4) →
  ¬ (P1 n ∧ P1 (n^2))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a257534.main := by
  intro h66 h74 h76 n
  constructor
  · rintro ⟨ok,sq⟩
    obtain ⟨S,sieve,_,finiteCheck,two⟩ := suffix_certificates
    let L := (Nat.digits 10 n).length
    by_cases small : L≤12
    · apply finiteCheck n _ ok sq
      have h := sieve n ok sq L le_rfl
      rw [Nat.mod_eq_of_lt (Nat.lt_base_pow_length_digits (b:=10) (m:=n) (by decide))] at h
      exact List.mem_flatMap.mpr ⟨L,List.mem_range.mpr (by omega),h⟩
    · have lg : 12 < (Nat.digits 10 n).length := Nat.lt_of_not_ge small
      have gap := square_gap ok sq (by omega)
      rcases two _ (sieve n ok sq 2 (by omega)) with hit|hit|hit
      · exact (h66 n lg hit gap ⟨ok,sq⟩).elim
      · exact (h74 n lg hit gap ⟨ok,sq⟩).elim
      · exact (h76 n lg hit gap ⟨ok,sq⟩).elim
  · intro hit
    simp only [Finset.mem_insert,Finset.mem_singleton] at hit
    rcases hit with rfl|rfl|rfl <;> unfold P1 <;> decide

theorem converse (complete : type_of% @OMA.S_oeis_a257534.main) : H1 ∧ H2 ∧ H3 := by
  have no (n : ℕ) (lg : 12 < (Nat.digits 10 n).length) : ¬ (P1 n ∧ P1 (n^2)) := by
    intro pair
    have hit := (complete n).mp pair
    simp only [Finset.mem_insert,Finset.mem_singleton] at hit
    rcases hit with rfl|rfl|rfl <;> revert lg <;> decide
  exact ⟨fun n lg _ _ => no n lg,fun n lg _ _ => no n lg,fun n lg _ _ => no n lg⟩

end OMA.R_oeis_a257534_R1
