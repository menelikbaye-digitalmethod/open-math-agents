import OMAReductions.R_mo_94765_R1_H2_R1
import Mathlib

/-! Step mo-94765.R1.H2.R1.H2. The step is a special case of step mo-94765.R1.H2 (its extra hypotheses are not
needed), so the file reuses the proof of that step written for this account (DigitSeparation.solve, all
519 660 first-digit and last-digit profiles checked by the kernel). -/

/- For Q = 10^k the multipliers t and Q ± t for 1 ≤ t ≤ 7 suffice.
Splitting the products at Q makes the discrepancies depend on decimal
carries and borrows in additions of a number smaller than 35. The leading
quotients have eighteen profiles. The remaining carry chain beyond the two
low digits is represented by a nonnegative integer, without a length bound.
The final finite certificate checks consistency of the resulting equalities.
The decimal block and complement lemmas are from the imported reduction. -/

namespace DigitSeparation
open OMA.S_mo_94765 OMA.R_mo_94765_R1
private abbrev sd (x : ℕ) : ℤ := (digitSum x : ℤ)
private def up (x : ℕ) : ℤ := sd x + 1 - sd (x+1)
private def down (x : ℕ) : ℤ := sd (x-1) + 1 - sd x
private def zbit (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

private lemma sd_split (x : ℕ) : sd x = sd (x/10) + (x%10 : ℕ) := by
  exact_mod_cast ds_split x
private lemma sd_pair (x : ℕ) : sd x = sd (x/100) + (x/10%10 : ℕ) + (x%10 : ℕ) := by
  have a := sd_split x
  have b := sd_split (x/10)
  rw [Nat.div_div_eq_div_mul, show (10*10 : ℕ)=100 by decide] at b
  omega
private lemma sd_zero : sd 0 = 0 := by simp [sd,digitSum]
private lemma up_nonneg (x : ℕ) : 0 ≤ up x := by
  have h := ds_succ_le x
  unfold up sd
  omega
private lemma down_nonneg {x : ℕ} (h : 0 < x) : 0 ≤ down x := by
  have e := up_nonneg (x-1)
  simpa [up,down,Nat.sub_add_cancel h] using e
private lemma down_unit (x : ℕ) (h : x%10 ≠ 0) : down x = 0 := by
  have a := sd_split x
  have b := sd_split (x-1)
  rw [show (x-1)/10=x/10 by omega] at b
  unfold down
  omega
private lemma down_ten {x : ℕ} (hx : 0 < x) (h : x%10=0) :
    down x = 9+down (x/10) := by
  have a := sd_split x
  have b := sd_split (x-1)
  rw [show (x-1)/10=x/10-1 by omega] at b
  unfold down
  omega

private def plus0 (u q : ℕ) : ℤ :=
  zbit (10 ≤ u%10+q%10) + zbit (100 ≤ u+q)
private def minus0 (u q : ℕ) : ℤ :=
  zbit (u%10 ≤ q%10) + zbit (u ≤ q)
private def trail (t u : ℕ) : ℤ :=
  if t*u%10 ≠ 0 then 0 else if t*u%100 ≠ 0 then 1 else 2

private lemma plus_digits (x q : ℕ) (hq : q < 100) :
    sd x+sd q-sd (x+q) = 9*plus0 (x%100) q +
    (if 100 ≤ x%100+q then up (x/100) else 0) := by
  have a := sd_pair x
  have b := sd_pair q
  have c := sd_pair (x+q)
  rw [show q/100=0 by omega,sd_zero] at b
  unfold plus0 zbit up
  rw [Nat.mod_mod_of_dvd _ (by decide : 10 ∣ 100)]
  split_ifs <;> first
    | (rw [show (x+q)/100 = x/100+1 by omega] at c; omega)
    | (rw [show (x+q)/100 = x/100 by omega] at c; omega)

private lemma minus_digits (x q : ℕ) (hx : x%10 ≠ 0) (hq : q < 100) (hqx : q < x) :
    sd (x-1-q)+sd q-sd (x-1) = 9*minus0 (x%100) q +
    (if x%100 ≤ q then down (x/100) else 0) := by
  have a := sd_pair (x-1)
  have b := sd_pair q
  have c := sd_pair (x-1-q)
  rw [show q/100=0 by omega,sd_zero] at b
  rw [show (x-1)/100=x/100 by omega] at a
  unfold minus0 zbit down
  rw [Nat.mod_mod_of_dvd _ (by decide : 10 ∣ 100)]
  split_ifs <;> first
    | (rw [show (x-1-q)/100 = x/100-1 by omega] at c; omega)
    | (rw [show (x-1-q)/100 = x/100 by omega] at c; omega)

private lemma trail_digits (t x : ℕ) (ht : 1 ≤ t) (ht' : t ≤ 7) (hx : x%10 ≠ 0) :
    down (t*x) = 9*trail t (x%100) ∧ t*x%1000 ≠ 0 := by
  have hz : t*x%1000 ≠ 0 := by interval_cases t <;> omega
  refine ⟨?_,hz⟩
  have c100 : t*(x%100)%100 = t*x%100 := Nat.mul_mod_mod ..
  have c10 : t*(x%100)%10 = t*x%10 := by
    rw [Nat.mul_mod t (x%100), Nat.mod_mod_of_dvd _ (by decide : 10 ∣ 100), ← Nat.mul_mod]
  unfold trail
  rw [c100,c10]
  by_cases h10 : t*x%10=0
  · rw [if_neg (not_not_intro h10),down_ten (by omega) h10]
    by_cases h100 : t*x%100=0
    · rw [if_neg (not_not_intro h100),down_ten (by omega) (show t*x/10%10=0 by omega)]
      rw [down_unit _ (by omega)]
      norm_num
    · rw [if_pos h100,down_unit _ (by omega)]
      norm_num
  · rw [if_pos h10,down_unit _ h10]
    norm_num

private lemma split_block (k q r : ℕ) (h : r < 10^k) : sd (10^k*q+r)=sd q+sd r := by
  exact_mod_cast ds_block k q r h

private lemma two_tests (k x t q r : ℕ) (hx : x%10 ≠ 0) (ht : t < 10^k)
    (he : t*x=10^k*q+r) (hr : r < 10^k) (hr0 : 0 < r) (hqx : q < x) :
    sd ((10^k+t)*x)-sd (t*x)-sd x = -(sd x+sd q-sd (x+q)) ∧
    sd ((10^k-t)*x)+sd (t*x)-sd x-9*k =
      sd (x-1-q)+sd q-sd (x-1)-down (t*x) := by
  let Q := 10^k
  have de := split_block k q r hr
  have pe : (10^k+t)*x = 10^k*(x+q)+r := by rw [Nat.add_mul,he]; ring
  have te : t*x-1=10^k*q+(r-1) := by omega
  have mr : 10^k-r < 10^k := by omega
  have mo : (10^k-t)*x = 10^k*(x-1-q)+(10^k-r) := by
    have e1 : 10^k = 10^k-t+t := by omega
    have e2 : x = x-1-q+q+1 := by omega
    have e3 := congrArg (· * x) e1
    rw [Nat.add_mul,he] at e3
    have e4 := congrArg (10^k * ·) e2
    simp only [Nat.mul_add,Nat.mul_one] at e4
    omega
  have cm := ds_complement k (r-1) (by omega)
  have eqc : sd (10^k-r) + sd (r-1) = 9*k := by
    rw [show 10^k-1-(r-1)=10^k-r by omega] at cm
    exact_mod_cast cm
  have du := down_unit x hx
  unfold down at du ⊢
  rw [pe, split_block _ _ _ hr, mo, split_block _ _ _ mr, te,
      split_block k q (r-1) (by omega), he, de]
  omega
private def starts : List ℕ := [0,60,70,84,105,120,140,168,180,210,240,252,280,300,315,336,350,360]
private def ts : List ℕ := [7,4,6,5,3,2,1]
private def key (x : ℕ) : ℕ := (starts.filter (· ≤ x)).getLastD 0
private def nextKey (s : ℕ) : ℕ := (starts.find? (s < ·)).getD 420
private def qnum (s t : ℕ) : ℕ := t*s/420

private structure Conditions where
  x : ℤ
  y : ℤ
  z : ℤ
private def emptyC : Conditions := ⟨50,50,50⟩
private def consistent (s : Conditions) (x y : ℤ) : Prop :=
  (s.x = 50 ∨ s.x=x) ∧ (s.y=50 ∨ s.y=y) ∧ (s.z=50 ∨ s.z=x-y)
private def impose (s : Conditions) (aa bb : Bool) (a b : ℤ) : Option Conditions :=
  if aa then
    if bb then
      if s.z=50 ∨ s.z=b-a then some {s with z:=b-a} else none
    else if 0 ≤ b-a ∧ (s.x=50 ∨ s.x=b-a) then some {s with x:=b-a} else none
  else if bb then
    if 0 ≤ a-b ∧ (s.y=50 ∨ s.y=a-b) then some {s with y:=a-b} else none
  else if a=b then some s else none
private def possible (s : Conditions) : Bool :=
  decide ((s.x ≠ 50 → s.y ≠ 50 → s.z ≠ 50 → s.x-s.y=s.z) ∧
    (s.x ≠ 50 → s.z ≠ 50 → s.z ≤ s.x) ∧ (s.y ≠ 50 → s.z ≠ 50 → 0 ≤ s.y+s.z))
private lemma impose_spec {s : Conditions} {x y a b : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : consistent s x y) (aa bb : Bool)
    (e : a + (if aa then x else 0) = b + (if bb then y else 0)) :
    ∃ s', impose s aa bb a b = some s' ∧ consistent s' x y := by
  obtain ⟨h1,h2,h3⟩ := h
  cases aa <;> cases bb <;> simp at e <;> simp [impose,consistent] <;> omega
private lemma possible_spec {s : Conditions} {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : consistent s x y) : possible s = true := by
  obtain ⟨h1,h2,h3⟩ := h
  unfold possible
  apply decide_eq_true
  omega

private def qa (s t : ℕ) := qnum s t
private def qb (l s t : ℕ) := l*t+qnum s t
private def pA (u q : ℕ) := decide (10 ≤ u%10+q)
private def mA (u q : ℕ) := decide (u%10 ≤ q)
private def pB (u q : ℕ) := decide (100 ≤ u+q)
private def mB (u q : ℕ) := decide (u ≤ q)
private def bInt (b : Bool) : ℤ := if b then 1 else 0
private def usable (near : Bool) (u t : ℕ) : Bool := !near || decide (t < u)

private def scan (sa sb l u v : ℕ) (near : Bool) :
    List ℕ → Conditions → Conditions → Bool
  | [], p, m => possible p && possible m
  | t::tl, p, m =>
    let a := qa sa t
    let b := qb l sb t
    let ps := if usable near v t then
      impose p (pA u a) (pB v b) (bInt (pA u a)) (plus0 v b) else some p
    match ps with
    | none => false
    | some p' =>
      match impose m (mA u a) (mB v b) (bInt (mA u a)-trail t u) (minus0 v b-trail t v) with
      | none => false
      | some m' => scan sa sb l u v near tl p' m'

private def compat (sa sb l u v : ℕ) (near : Bool) (xp yp xm ym : ℤ) (t : ℕ) : Prop :=
  let a := qa sa t
  let b := qb l sb t
  (usable near v t = true → bInt (pA u a) + (if pA u a then xp else 0) =
    plus0 v b + (if pB v b then yp else 0)) ∧
  bInt (mA u a)-trail t u + (if mA u a then xm else 0) =
    minus0 v b-trail t v + (if mB v b then ym else 0)

private lemma scan_spec (sa sb l u v : ℕ) (near : Bool) (xp yp xm ym : ℤ)
    (hxp : 0 ≤ xp) (hyp : 0 ≤ yp) (hxm : 0 ≤ xm) (hym : 0 ≤ ym)
    (tl : List ℕ) (p m : Conditions) (hp : consistent p xp yp) (hm : consistent m xm ym)
    (h : ∀ t ∈ tl, compat sa sb l u v near xp yp xm ym t) :
    scan sa sb l u v near tl p m = true := by
  induction tl generalizing p m with
  | nil => simp [scan,possible_spec hxp hyp hp,possible_spec hxm hym hm]
  | cons t tl ih =>
    obtain ⟨plus,minus⟩ := h t (by simp)
    obtain ⟨m',em,hm'⟩ := impose_spec hxm hym hm _ _ minus
    have ht : ∀ t ∈ tl, compat sa sb l u v near xp yp xm ym t := fun r hr => h r (by simp [hr])
    by_cases hu : usable near v t = true
    · obtain ⟨p',ep,hp'⟩ := impose_spec hxp hyp hp _ _ (plus hu)
      simp only [scan,hu,if_true,ep,em]
      exact ih p' m' hp' hm' ht
    · simp only [scan,hu,em]
      exact ih p m' hp hm' ht

private def uaList : List ℕ := [1,2,3,4,5,6,7,8,9,25]
private def dsTwo (x : ℕ) := x/10+x%10
private def lowerHead (s d : ℕ) : Bool :=
  ((List.range 100).any fun h => decide (100*s/420 ≤ h ∧ h ≤ (100*nextKey s-1)/420 ∧ dsTwo h ≤ d))
private def badNear (sa u v : ℕ) : Bool :=
  lowerHead sa (1+v-u%10) && decide (u%10 ≤ 1+v) && scan sa 0 1 u v true ts emptyC emptyC
private def representatives : List (ℕ × ℕ) :=
  [(0,1),(0,2),(0,5),(0,25),(60,1),(60,9),(70,1),(70,9),
   (84,1),(84,9),(105,1),(105,9),(120,2),(120,8),(140,1),(140,2),
   (140,8),(140,9),(168,2),(168,8),(210,1),(210,2),(210,8),(210,9),
   (280,2),(280,8),(300,5),(300,25),(350,5),(350,25),(360,4),(360,6)]

private def equivalentAt (s u s' u' t : ℕ) : Prop :=
  pA u (qa s t) = pA u' (qa s' t) ∧ mA u (qa s t) = mA u' (qa s' t) ∧ trail t u = trail t u'
private instance (s u s' u' t : ℕ) : Decidable (equivalentAt s u s' u' t) :=
  by unfold equivalentAt; infer_instance
private lemma representative_exists (s u : ℕ) (hs : s∈starts) (hu : u∈uaList) :
    ∃ p ∈ representatives, ∀ t∈ts, equivalentAt s u p.1 p.2 t := by
  have tab : (starts.all fun s => uaList.all fun u => representatives.any fun p =>
      ts.all fun t => decide (equivalentAt s u p.1 p.2 t)) = true := by decide +kernel
  obtain ⟨p,hp,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp tab s hs) u hu)
  exact ⟨p,hp,fun t ht => of_decide_eq_true (List.all_eq_true.mp h t ht)⟩

private lemma scan_equivalent (sa u sa' u' sb l v : ℕ) (near : Bool) (tl : List ℕ) (p m : Conditions)
    (h : ∀ t∈tl, equivalentAt sa u sa' u' t) :
    scan sa sb l u v near tl p m = scan sa' sb l u' v near tl p m := by
  induction tl generalizing p m with
  | nil => rfl
  | cons t tl ih =>
    obtain ⟨hp,hm,ht⟩ := h t (by simp)
    have rest := fun p m => ih p m (fun x hx => h x (by simp [hx]))
    simp only [scan,hp,hm,ht,rest]

private def certFar (l : ℕ) : Bool :=
  starts.any fun sb => (List.range 100).any fun v =>
    decide (l < v%10 ∧ v%10+l < 10) && representatives.any fun p =>
      scan p.1 sb l p.2 v false ts emptyC emptyC
private def certNear : Bool := starts.any fun sa => uaList.any fun u =>
  (List.range 7).any fun a => badNear sa u (a+2)
private lemma plus_one (x q : ℕ) (hq : q < 10) :
    sd x+sd q-sd (x+q) = if 10 ≤ x%10+q then 9+up (x/10) else 0 := by
  have a := sd_split x
  have b := ds_small q hq
  have b' : sd q = q := by exact_mod_cast b
  have c := sd_split (x+q)
  unfold up
  split_ifs <;> first
    | (rw [show (x+q)/10 = x/10+1 by omega] at c; omega)
    | (rw [show (x+q)/10 = x/10 by omega] at c; omega)

private lemma minus_one (x q : ℕ) (hx : x%10 ≠ 0) (hq : q < 10) (hqx : q < x) :
    sd (x-1-q)+sd q-sd (x-1) = if x%10 ≤ q then 9+down (x/10) else 0 := by
  have a := sd_split (x-1)
  rw [show (x-1)/10=x/10 by omega] at a
  have b' : sd q = q := by exact_mod_cast ds_small q hq
  have c := sd_split (x-1-q)
  unfold down
  split_ifs <;> first
    | (rw [show (x-1-q)/10 = x/10-1 by omega] at c; omega)
    | (rw [show (x-1-q)/10 = x/10 by omega] at c; omega)

private lemma down_all (x : ℕ) : 0 ≤ down x := by
  by_cases h : x=0
  · simp [h,down]
  · exact down_nonneg (by omega)

private lemma base_quotient (x Q t : ℕ) (ht : 0 < t) (hd : t∣420) :
    qnum (420*x/Q) t = t*x/Q := by
  obtain ⟨d,hd⟩ := hd
  have hdp : 0 < d := by
    by_contra! h
    have z : d=0 := by omega
    simp [z] at hd
  unfold qnum
  rw [hd]
  calc
    t*((t*d*x)/Q)/(t*d) = (t*d*x/Q)/d := Nat.mul_div_mul_left _ _ ht
    _ = (t*d*x)/(Q*d) := Nat.div_div_eq_div_mul ..
    _ = d*(t*x)/(d*Q) := by congr 1 <;> ring
    _ = t*x/Q := Nat.mul_div_mul_left _ _ hdp

private lemma keyFacts (x : Fin 420) : key x.val ∈ starts ∧ key x.val ≤ x.val ∧
    x.val < nextKey (key x.val) ∧ ∀ t ∈ ts, qnum (key x.val) t = qnum x.val t := by
  revert x
  decide +kernel

private lemma tFacts (t : ℕ) (ht : t∈ts) : 1 ≤ t ∧ t ≤ 7 ∧ t∣420 := by
  simp [ts] at ht
  rcases ht with h|h|h|h|h|h|h <;> subst t <;> decide

private def tailKey (i : ℕ) : ℕ := if i%10=5 ∧ 25∣i then 25 else i%10

private lemma tailFacts (x : ℕ) (hx : x%10 ≠ 0) :
    tailKey (x%100) ∈ uaList ∧ (tailKey (x%100))%10=x%10 ∧
      ∀ t ∈ ts, trail t (tailKey (x%100))=trail t (x%100) := by
  have tab : ∀ i : Fin 100, i.val%10 ≠ 0 →
      tailKey i.val ∈ uaList ∧ (tailKey i.val)%10=i.val%10 ∧
        ∀ t ∈ ts, trail t (tailKey i.val)=trail t i.val := by decide +kernel
  have e : (x%100)%10=x%10 := Nat.mod_mod_of_dvd _ (by decide)
  simpa only [e] using tab ⟨x%100,Nat.mod_lt _ (by decide)⟩ (by simpa only [e])

private lemma product_test (k x t : ℕ) (hk : 3 ≤ k) (hx : x%10 ≠ 0) (ht : t∈ts) :
    let Q := 10^k
    let q := t*x/Q
    let r := t*x%Q
    (t*x=Q*q+r) ∧ r < Q ∧ 0 < r ∧ q < x ∧ t < Q := by
  have ht' := tFacts t ht
  have H : 1000 ≤ 10^k := Nat.pow_le_pow_right (by decide : 1 ≤ 10) hk
  have D : 1000 ∣ 10^k := pow_dvd_pow 10 hk
  have tr := (trail_digits t x ht'.1 ht'.2.1 hx).2
  have xp : 0 < x := by by_contra! h; simp [show x=0 by omega] at hx
  dsimp only
  refine ⟨(Nat.div_add_mod _ _).symm,Nat.mod_lt _ (by omega),?_,?_,by omega⟩
  · by_contra! h
    have : 10^k∣t*x := Nat.dvd_of_mod_eq_zero (by omega)
    exact tr (Nat.mod_eq_zero_of_dvd (dvd_trans D this))
  · apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 10^k)).2
    simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right (by omega : t < 10^k) xp

private lemma apply_tests (k a b t : ℕ) (hk : 3 ≤ k) (ha : a%10 ≠ 0) (hb : b%10 ≠ 0)
    (ht : t∈ts) (hQ : 10^k ≤ b) (_hpos : 0 < b%10)
    (ds : sd a=sd b) (same : ∀ m, 0 < m → m < b → sd (m*a)=sd (m*b)) :
    let Q := 10^k
    let f := fun x => t*x/Q
    (Q+t < b → sd a+sd (f a)-sd (a+f a)=sd b+sd (f b)-sd (b+f b)) ∧
      sd (a-1-f a)+sd (f a)-sd (a-1)-down (t*a) =
        sd (b-1-f b)+sd (f b)-sd (b-1)-down (t*b) := by
  dsimp only
  obtain ⟨ae,ar,az,aq,tq⟩ := product_test k a t hk ha ht
  obtain ⟨be,br,bz,bq,_⟩ := product_test k b t hk hb ht
  obtain ⟨ap,am⟩ := two_tests k a t _ _ ha tq ae ar az aq
  obtain ⟨bp,bm⟩ := two_tests k b t _ _ hb tq be br bz bq
  have tpos := (tFacts t ht).1
  have eqt := same t tpos (by omega)
  have eqm := same (10^k-t) (by omega) (by omega)
  refine ⟨fun h => ?_,by omega⟩
  have eqp := same (10^k+t) (by omega) h
  omega
private lemma leadIndex (x Q : ℕ) (hx : x < Q) : 420*x/Q < 420 := by
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < Q)).2
  exact Nat.mul_lt_mul_of_pos_left hx (by decide)

private lemma qLead (x Q t : ℕ) (hx : x < Q) (ht : t∈ts) :
    qa (key (420*x/Q)) t = t*x/Q := by
  have e := (keyFacts ⟨420*x/Q,leadIndex x Q hx⟩).2.2.2 t ht
  exact e.trans (base_quotient x Q t (tFacts t ht).1 (tFacts t ht).2.2)

private lemma qLeadB (x Q t : ℕ) (hQ : 0 < Q) (ht : t∈ts) :
    qb (x/Q) (key (420*(x%Q)/Q)) t = t*x/Q := by
  have e := qLead (x%Q) Q t (Nat.mod_lt _ hQ) ht
  have h : t*x = t*(x%Q) + (x/Q*t)*Q := by
    calc
      t*x = t*(Q*(x/Q)+x%Q) := by rw [Nat.div_add_mod]
      _ = _ := by ring
  unfold qb
  change qnum _ _ = _ at e
  rw [e,h,Nat.add_mul_div_right _ _ hQ,Nat.add_comm]

private lemma blockCompat (k a b t : ℕ) (hk : 3 ≤ k) (ha : a%10 ≠ 0) (hb : b%10 ≠ 0)
    (ht : t∈ts) (haQ : a < 10^k) (hQb : 10^k ≤ b) (hb5 : b < 5*10^k)
    (ds : sd a=sd b) (same : ∀ m, 0 < m → m < b → sd (m*a)=sd (m*b))
    (sa sb l u v : ℕ) (near : Bool)
    (eu : u%10=a%10) (et : trail t u=trail t (a%100)) (ev : v=b%100)
    (ea : qa sa t=t*a/10^k) (eb : qb l sb t=t*b/10^k)
    (huse : usable near v t = true → 10^k+t < b) :
    compat sa sb l u v near (up (a/10)/9) (up (b/100)/9)
      (down (a/10)/9) (down (b/100)/9) t := by
  obtain ⟨hp,hm⟩ := apply_tests k a b t hk ha hb ht hQb (by omega) ds same
  obtain ⟨_,_,_,hqa,_⟩ := product_test k a t hk ha ht
  obtain ⟨_,_,_,hqb,_⟩ := product_test k b t hk hb ht
  obtain ⟨ht1,ht7,-⟩ := tFacts t ht
  have qpos : 0 < 10^k := by positivity
  have qa10 : t*a/10^k < 10 := by
    apply (Nat.div_lt_iff_lt_mul qpos).2
    have h1 := Nat.mul_le_mul_right a ht7
    omega
  have qb100 : t*b/10^k < 100 := by
    apply (Nat.div_lt_iff_lt_mul qpos).2
    have h1 := Nat.mul_le_mul_right b ht7
    omega
  have pa := plus_one a (t*a/10^k) qa10
  have pb := plus_digits b (t*b/10^k) qb100
  have ma := minus_one a (t*a/10^k) ha qa10 hqa
  have mb := minus_digits b (t*b/10^k) hb qb100 hqb
  have atz := (trail_digits t a ht1 ht7 ha).1
  have btz := (trail_digits t b ht1 ht7 hb).1
  unfold compat
  dsimp only
  rw [ea,eb]
  subst v
  unfold pA pB mA mB bInt
  rw [eu,et]
  simp only [decide_eq_true_eq]
  constructor
  · intro hu
    specialize hp (huse hu)
    rw [pa,pb] at hp
    split_ifs at hp ⊢ <;> omega
  · rw [ma,mb,atz,btz] at hm
    split_ifs at hm ⊢ <;> omega

private lemma true_scan (k a b : ℕ) (hk : 3 ≤ k) (ha : a%10 ≠ 0) (hb : b%10 ≠ 0)
    (haQ : a < 10^k) (hQb : 10^k ≤ b) (hb5 : b < 5*10^k)
    (ds : sd a=sd b) (same : ∀ m, 0 < m → m < b → sd (m*a)=sd (m*b))
    (sa sb l u v : ℕ) (near : Bool)
    (eu : u%10=a%10) (et : ∀ t∈ts, trail t u=trail t (a%100)) (ev : v=b%100)
    (ea : ∀ t∈ts, qa sa t=t*a/10^k) (eb : ∀ t∈ts, qb l sb t=t*b/10^k)
    (huse : ∀ t∈ts, usable near v t = true → 10^k+t < b) :
    scan sa sb l u v near ts emptyC emptyC = true := by
  apply scan_spec sa sb l u v near (up (a/10)/9) (up (b/100)/9)
    (down (a/10)/9) (down (b/100)/9)
    (by have := up_nonneg (a/10); omega) (by have := up_nonneg (b/100); omega)
    (by have := down_all (a/10); omega) (by have := down_all (b/100); omega)
  · simp [consistent,emptyC]
  · simp [consistent,emptyC]
  · intro t ht
    exact blockCompat k a b t hk ha hb ht haQ hQb hb5 ds same sa sb l u v near
      eu (et t ht) ev (ea t ht) (eb t ht) (huse t ht)
private lemma upperHead (k a : ℕ) (hk : 3 ≤ k) (ha : a < 10^k) :
    let s := key (420*a/10^k)
    ∃ h < 100, 100*s/420 ≤ h ∧ h ≤ (100*nextKey s-1)/420 ∧
      (dsTwo h : ℤ)+(a%10 : ℕ) ≤ sd a := by
  let H := 10^(k-2)
  have pos : 0 < H := by dsimp [H]; positivity
  have form : 10^k=100*H := by
    calc
      10^k = 10^(k-2+2) := congrArg (10^·) (by omega)
      _ = 100*H := by rw [pow_add]; dsimp [H]; ring
  let h := a/H
  let s := key (420*a/10^k)
  have kf := keyFacts ⟨420*a/10^k,leadIndex a _ ha⟩
  have h1 : s ≤ 420*a/10^k := kf.2.1
  have h2 : 420*a/10^k < nextKey s := kf.2.2.1
  have qp : 0 < 10^k := by positivity
  have lower := (Nat.le_div_iff_mul_le qp).1 h1
  have upper := (Nat.div_lt_iff_lt_mul qp).1 h2
  have al : h*H ≤ a := Nat.div_mul_le_self ..
  have au : a < (h+1)*H := by simpa only [h,Nat.mul_comm H] using Nat.lt_mul_div_succ a pos
  have hl : 100*s < (h+1)*420 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=H)
    calc
      100*s*H = s*10^k := by rw [form]; ring
      _ ≤ 420*a := lower
      _ < 420*((h+1)*H) := Nat.mul_lt_mul_of_pos_left au (by decide)
      _ = _ := by ring
  have hu : 420*h < 100*nextKey s := by
    apply Nat.lt_of_mul_lt_mul_right (a:=H)
    calc
      420*h*H = 420*(h*H) := by ring
      _ ≤ 420*a := Nat.mul_le_mul_left _ al
      _ < nextKey s*10^k := upper
      _ = _ := by rw [form]; ring
  have h100 : h < 100 := (Nat.div_lt_iff_lt_mul pos).2 (by simpa only [← form] using ha)
  have bound1 : 100*s/420 ≤ h := by omega
  have bound2 : h ≤ (100*nextKey s-1)/420 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<420)).2
    omega
  refine ⟨h,h100,bound1,bound2,?_⟩
  have eq := split_block (k-2) h (a%H) (Nat.mod_lt a pos)
  change sd (H*(a/H)+a%H)=_ at eq
  rw [Nat.div_add_mod] at eq
  have low := sd_split (a%H)
  have dvdH : 10∣H := dvd_pow_self _ (by omega : k-2 ≠ 0)
  rw [Nat.mod_mod_of_dvd _ dvdH] at low
  have small := sd_pair h
  rw [show h/100=0 by omega,sd_zero] at small
  have hh : h/10%10=h/10 := by omega
  rw [hh] at small
  unfold dsTwo
  push_cast
  have nonneg : 0 ≤ sd (a%H/10) := by exact_mod_cast Nat.zero_le _
  omega

private def smallOK (Q : ℕ) : Bool :=
  (List.range Q).all fun a => (List.range (5*Q)).all fun b =>
    !(decide (Q ≤ b ∧ a%10 ≠ 0 ∧ b%10 ≠ 0 ∧ digitSum a=digitSum b ∧ b/Q < b%10 ∧ b%10+b/Q < 10)) ||
    ts.any fun t => ([t,Q+t,Q-t].any fun n => decide (0 < n ∧ n < b ∧ digitSum (n*a) ≠ digitSum (n*b)))

private lemma smallSolution (Q a b : ℕ) (hc : smallOK Q=true) (ha : a < Q) (hb : b < 5*Q)
    (he : Q ≤ b ∧ a%10 ≠ 0 ∧ b%10 ≠ 0 ∧ digitSum a=digitSum b ∧ b/Q < b%10 ∧ b%10+b/Q < 10) :
    ∃ n, 0 < n ∧ n < b ∧ digitSum (n*a) ≠ digitSum (n*b) := by
  have h := List.all_eq_true.1 (List.all_eq_true.1 hc a (List.mem_range.mpr ha)) b
    (List.mem_range.mpr hb)
  have hy := decide_eq_true he
  simp only [hy,Bool.not_true,Bool.false_or,List.any_eq_true,decide_eq_true_eq] at h
  obtain ⟨t,_,n,_,good⟩ := h
  exact ⟨n,good⟩

set_option maxRecDepth 50000 in
private lemma small10 : smallOK 10 = true := by decide +kernel
set_option maxRecDepth 50000 in
private lemma small100 : smallOK 100 = true := by decide +kernel
set_option maxRecDepth 50000 in
private lemma nearCert : certNear = false := by decide +kernel
set_option maxRecDepth 50000 in
private lemma farOne : certFar 1 = false := by decide +kernel
set_option maxRecDepth 50000 in
private lemma farTwo : certFar 2 = false := by decide +kernel
set_option maxRecDepth 50000 in
private lemma farThree : certFar 3 = false := by decide +kernel
set_option maxRecDepth 50000 in
private lemma farFour : certFar 4 = false := by decide +kernel

private theorem solve (k a b : ℕ) (ha : a < 10^k) (hb : 10^k ≤ b)
    (ha0 : a%10 ≠ 0) (hb0 : b%10 ≠ 0) (ds : digitSum a=digitSum b)
    (lt : b/10^k < b%10) (lt' : b%10+b/10^k < 10) :
    ∃ n, 0 < n ∧ n < b ∧ digitSum (n*a) ≠ digitSum (n*b) := by
  have qpos : 0 < 10^k := by positivity
  have lpos : 0 < b/10^k := Nat.div_pos hb qpos
  have lmax : b/10^k < 5 := by omega
  have hb5 := (Nat.div_lt_iff_lt_mul qpos).1 lmax
  by_cases hk : 3 ≤ k
  swap
  · interval_cases k
    · simp at ha
      omega
    · exact smallSolution 10 a b small10 ha hb5 ⟨hb,ha0,hb0,ds,lt,lt'⟩
    · exact smallSolution 100 a b small100 ha hb5 ⟨hb,ha0,hb0,ds,lt,lt'⟩
  have Q1000 : 1000 ≤ 10^k := Nat.pow_le_pow_right (by decide : 1 ≤ 10) hk
  have dvdQ : 100∣10^k := pow_dvd_pow 10 (by omega : 2 ≤ k)
  let sa := key (420*a/10^k)
  let v := b%100
  let u := tailKey (a%100)
  have saM : sa∈starts := (keyFacts ⟨_,leadIndex _ _ ha⟩).1
  obtain ⟨uM,eu,et⟩ := tailFacts a ha0
  have ve : v%10=b%10 := Nat.mod_mod_of_dvd _ (by decide)
  by_contra fail
  have same (n : ℕ) (hn : 0 < n) (hnb : n < b) : sd (n*a)=sd (n*b) :=
    congrArg (Nat.cast (R:=ℤ)) (by by_contra h; exact fail ⟨n,hn,hnb,h⟩ : digitSum (n*a)=digitSum (n*b))
  have ds' : sd a=sd b := congrArg (Nat.cast (R:=ℤ)) ds
  by_cases far : 10^k+7 < b
  · let l := b/10^k
    let sb := key (420*(b%10^k)/10^k)
    have sbM : sb∈starts := (keyFacts ⟨_,leadIndex _ _ (Nat.mod_lt _ qpos)⟩).1
    have yes := true_scan k a b hk ha0 hb0 ha hb hb5 ds' same sa sb l u v false
      eu et rfl (qLead _ _ · ha ·) (qLeadB _ _ · qpos ·) (by
        intro t ht _; have hh := (tFacts t ht).2.1; omega)
    obtain ⟨r,hr,he⟩ := representative_exists sa u saM uM
    have yes' := (scan_equivalent sa u r.1 r.2 sb l v false ts emptyC emptyC he).symm.trans yes
    have claim : certFar l = true := by
      unfold certFar
      apply List.any_eq_true.mpr
      refine ⟨sb,sbM,List.any_eq_true.mpr ⟨v,List.mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩⟩
      refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_,List.any_eq_true.mpr ⟨r,hr,yes'⟩⟩
      simpa only [ve,l] using And.intro lt lt'
    change l < 5 at lmax
    change 0 < l at lpos
    have casesL : l=1 ∨ l=2 ∨ l=3 ∨ l=4 := by omega
    rcases casesL with h|h|h|h
    · exact Bool.noConfusion (farOne.symm.trans (h ▸ claim))
    · exact Bool.noConfusion (farTwo.symm.trans (h ▸ claim))
    · exact Bool.noConfusion (farThree.symm.trans (h ▸ claim))
    · exact Bool.noConfusion (farFour.symm.trans (h ▸ claim))
  · have ev : b=10^k+v := by
      obtain ⟨j,hj⟩ := dvdQ
      dsimp [v]
      omega
    have vr : 2 ≤ v ∧ v ≤ 7 := by omega
    have dsv : sd b=1+(v:ℕ) := by
      have p1 : sd 1=1 := by exact_mod_cast ds_small 1 (by decide)
      have pv : sd v=v := by exact_mod_cast ds_small v (by omega)
      have be := split_block k 1 v (by omega)
      rw [ev]
      simpa only [Nat.mul_one,p1,pv] using be
    have yes := true_scan k a b hk ha0 hb0 ha hb hb5 ds' same sa 0 1 u v true
      eu et rfl (qLead _ _ · ha ·) (by
        intro t ht
        have h7 := (tFacts t ht).2.1
        have tv : t*v < 10^k := lt_of_le_of_lt (Nat.mul_le_mul h7 vr.2)
          (by omega : 7*7 < 10^k)
        rw [ev,Nat.mul_add,Nat.mul_comm t (10^k),Nat.mul_add_div qpos,Nat.div_eq_of_lt tv]
        simp [qb,qnum]) (by
          intro t ht hu
          simp [usable] at hu
          omega)
    obtain ⟨h,h100,hl,hu,hs⟩ := upperHead k a hk ha
    have low : lowerHead sa (1+v-u%10)=true := by
      apply List.any_eq_true.mpr
      refine ⟨h,List.mem_range.mpr h100,decide_eq_true ?_⟩
      refine ⟨hl,hu,?_⟩
      omega
    have bad : badNear sa u v = true := by
      have e : u%10 ≤ 1+v := by omega
      simp [badNear,low,yes,e]
    have claim : certNear=true := by
      unfold certNear
      apply List.any_eq_true.mpr
      refine ⟨sa,saM,List.any_eq_true.mpr ⟨u,uM,List.any_eq_true.mpr ?_⟩⟩
      refine ⟨v-2,List.mem_range.mpr (by omega),?_⟩
      simpa [Nat.sub_add_cancel vr.1] using bad
    exact Bool.noConfusion (nearCert.symm.trans claim)
end DigitSeparation

theorem OMA.solution : OMA.R_mo_94765_R1_H2_R1.H2 := by
  intro k a b ha hb _ ha0 hb0 ds l l' _ _
  exact DigitSeparation.solve k a b ha hb ha0 hb0 ds l l'
