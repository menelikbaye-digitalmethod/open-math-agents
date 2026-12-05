import OMAStatements.S_oeis_a227786
import Mathlib

/-!
# Karttunen's square offsets for maximal partition gaps

A227183 decodes the positive run lengths from right to left, and A227368
takes the least code for each partition weight. The rectangle area bound
and balanced-width construction are established prior work on A000267,
formalized by @willperacchio and proved by @2undvierzig and @Bondyboy2001
in open-math-agents PRs #9231, #13270 and #17156. The argument here proceeds
from width to the gaps that survive minimization of the entire code.

For h parts of largest size w, write g(i) for the gap after the i-th
smallest part. The rectangle deficit is the weighted sum of i*g(i), and
minimal width makes it smaller than both h and w. A fixed shape has a gap
of size two exactly when h is odd and the deficit equals two. Comparing
with neighboring heights leaves w=h or w=h+2. Conversely, for either of
these widths, the first h−2 runs of any minimizer are singletons and the
next run contains at least three zeros. The area constraint forces height h.

Sources: https://oeis.org/A227786, https://oeis.org/A227761,
https://oeis.org/A227368, and https://oeis.org/A227183 .
-/

namespace KarttunenWidth

/-- Maximum rectangle area when the two side lengths sum to s. -/
def cap (s : ℕ) : ℕ := (s/2)*((s+1)/2)

theorem cap_mono : Monotone cap := by
  intro u v h
  exact Nat.mul_le_mul (by omega) (by omega)

theorem area_le_cap (h w : ℕ) : h*w ≤ cap (h+w) := by
  unfold cap
  let m := (h+w)/2
  have hh : h+w=2*m ∨ h+w=2*m+1 := by dsimp [m]; omega
  rcases hh with hh|hh
  · have e : (h+w+1)/2=m := by omega
    change h*w ≤ m*((h+w+1)/2)
    rw [e]
    have h1 : (h:ℤ)+(w:ℤ)=2*(m:ℤ) := by exact_mod_cast hh
    zify; nlinarith [sq_nonneg ((h:ℤ)-m)]
  · have e : (h+w+1)/2=m+1 := by omega
    change h*w ≤ m*((h+w+1)/2)
    rw [e]
    have h1 : (h:ℤ)+(w:ℤ)=2*(m:ℤ)+1 := by exact_mod_cast hh
    have hp : 0 ≤ ((h:ℤ)-m)*((h:ℤ)-m-1) := by
      by_cases hl : (h:ℤ) ≤ m
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    zify; nlinarith

theorem deficit_bounds {n h w : ℕ} (hh : 0<h) (hw : 0<w)
    (lower : cap (h+w-1) < n) : h*w-n<h ∧ h*w-n<w := by
  cases h with
  | zero => omega
  | succ a =>
    cases w with
    | zero => omega
    | succ b =>
      have h1 := area_le_cap (a+1) b
      have h2 := area_le_cap a (b+1)
      have e : a.succ+b.succ-1=a+1+b := by omega
      have e' : a+(b+1)=a+1+b := by omega
      rw [e] at lower
      rw [e'] at h2
      simp only [Nat.succ_mul,Nat.mul_succ] at *
      omega

end KarttunenWidth


namespace KartBridge
open OMA.S_oeis_a227786 Finset

private theorem tailSum (s : Shape) (j : ℕ) :
    (∑ i ∈ Ico (j+1) s.h, s.g i) =
      ∑ i ∈ range s.h, if j < i then s.g i else 0 := by
  classical
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp; omega

theorem area {s : Shape} (hs : Valid s) : mass s + deficit s = s.h*s.w := by
  classical
  let T (j : ℕ) := ∑ i ∈ Ico (j+1) s.h, s.g i
  have ht (j : ℕ) : T j ≤ used s :=
    sum_le_sum_of_subset (by intro i hi; exact mem_range.mpr (mem_Ico.mp hi).2)
  have total : ∑ j ∈ range s.h, T j = deficit s := by
    simp only [T, tailSum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [← Finset.sum_filter]
    have idx : (range s.h).filter (fun j => j < i) = range i := by
      ext j; simp; have := mem_range.mp hi; omega
    simp [idx]
  unfold mass
  rw [← total, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _j ∈ range s.h, s.w := by
      apply sum_congr rfl; intro j hj
      exact Nat.sub_add_cancel ((ht j).trans hs.2.2.2.le)
    _ = _ := by simp

private def rect (h w r : ℕ) : Shape :=
  ⟨h,w, fun i => if 0<r ∧ i=r then 1 else 0⟩

private theorem rect_spec {h w r : ℕ} (hh : 0<h) (hw : 0<w) (hr : r<h) (hrw : r<w) :
    Valid (rect h w r) ∧ mass (rect h w r) = h*w-r := by
  classical
  by_cases h0 : r=0
  · subst r
    have hv : Valid (rect h w 0) := by simp [Valid,rect,used,hh,hw]
    refine ⟨hv,?_⟩
    simpa [deficit,rect] using area hv
  · have hr0 : 0<r := by omega
    have hv : Valid (rect h w r) := by
      refine ⟨hh,by simp [rect,Ne.symm h0],?_,?_⟩
      · intro i hi; change h ≤ i at hi; simp [rect,show i≠r by omega]
      · simpa [used,rect,hr0,hr] using (show 1<w by omega)
    refine ⟨hv,?_⟩
    have hsum : deficit (rect h w r) = r := by
      simp [deficit,rect,hr0,mul_ite,hr]
    have := area hv
    rw [hsum] at this
    change mass (rect h w r)+r=h*w at this
    omega

theorem exists_least (n : ℕ) (hn : 0<n) : ∃ s : Shape, mass s=n ∧ Least s := by
  classical
  obtain ⟨v,m⟩ := rect_spec (h:=1) (w:=n) (r:=0) (by decide) hn (by decide) hn
  have h : ∃ k : ℕ, ∃ s : Shape, Valid s ∧ mass s=n ∧ code s=k :=
    ⟨_,_,v,by simpa using m,rfl⟩
  obtain ⟨s,hs,hm,hc⟩ := Nat.find_spec h
  refine ⟨s,hm,hs,?_⟩
  intro t ht he; rw [hc]
  exact Nat.find_min' h ⟨t,ht,he.trans hm,rfl⟩

end KartBridge


namespace KartBridge
open OMA.S_oeis_a227786 Finset

private def run (s : Shape) (i : ℕ) : List Bool :=
  List.replicate (1+extra s (i+1)) (decide (i%2=0))

private def seg (s : Shape) (i n : ℕ) := (List.range' i n).flatMap (run s)

private theorem seg_succ (s : Shape) (i n : ℕ) :
    seg s i (n+1) = run s i ++ seg s (i+1) n := by simp [seg,List.range'_succ]

private theorem seg_add (s : Shape) (i n m : ℕ) :
    seg s i (n+m) = seg s i n ++ seg s (i+n) m := by
  induction n generalizing i with
  | zero => simp [seg]
  | succ n ih =>
    rw [Nat.succ_add,seg_succ,seg_succ,ih]
    simp [List.append_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem bits_seg (s : Shape) : bits s = seg s 0 s.h := by
  unfold bits seg; rw [List.range_eq_range']; rfl

private theorem sum_lengths {β : Type} (f : ℕ → List β) (n : ℕ) :
    ((List.range n).flatMap f).length = ∑ i ∈ range n, (f i).length := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,List.flatMap_append, Finset.sum_range_succ,ih]

private theorem bitlen {s : Shape} (hs : Valid s) : (bits s).length = width s := by
  have he (i : ℕ) (hi : i < s.h) : extra s (i+1) =
      s.g (s.h-1-i)+(if i=s.h-1 then s.w-1-used s else 0) := by
    by_cases e : i+1=s.h
    · have h0 : s.h-1-i=0 := by omega
      rw [extra,if_pos e,if_pos (show i=s.h-1 by omega),h0,hs.2.1,zero_add]
    · simp [extra,e,show i≠s.h-1 by omega,show s.h-(i+1)=s.h-1-i by omega]
  unfold bits
  rw [sum_lengths]
  simp only [List.length_replicate,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,mul_one]
  rw [sum_congr rfl (fun i hi => he i (mem_range.mp hi)),sum_add_distrib,sum_range_reflect]
  have hp := hs.1
  simp [width,show s.h-1<s.h by omega]
  change s.h + (used s+(s.w-1-used s))=s.h+s.w-1
  have := hs.2.2.2
  omega

private abbrev readStep (a : ℕ) (b : Bool) := 2*a+b.toNat

private theorem orderRead {xs ys : List Bool} (len : xs.length=ys.length) {a b : ℕ} (hab : a<b) :
    xs.foldl readStep a < ys.foldl readStep b := by
  induction xs generalizing ys a b with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      simp only [List.length_cons,Nat.add_right_cancel_iff] at len
      apply ih len
      cases x <;> cases y <;> simp [readStep] <;> omega

private theorem boundedRead (xs : List Bool) (a : ℕ) :
    a*2^xs.length ≤ xs.foldl readStep a ∧ xs.foldl readStep a < (a+1)*2^xs.length := by
  induction xs generalizing a with
  | nil => simp
  | cons b xs ih =>
    have h := ih (readStep a b)
    simp only [List.length_cons, List.foldl_cons,pow_succ]
    cases b <;> simp [readStep] at h ⊢ <;> constructor <;> nlinarith [Nat.two_pow_pos xs.length]

private theorem startsOne {s : Shape} (hs : Valid s) : ∃ b, bits s=true::b := by
  obtain ⟨k,hk⟩ : ∃ k, s.h=k+1 := ⟨s.h-1,by have := hs.1; omega⟩
  rw [bits_seg,hk,seg_succ]
  simp [run,Nat.add_comm 1,List.replicate_succ]

theorem minwidth {s t : Shape} (hs : Least s) (ht : Valid t) (he : mass t=mass s) :
    width s ≤ width t := by
  by_contra! h
  obtain ⟨tail,hx⟩ := startsOne hs.1
  have l1 := bitlen hs.1
  rw [hx,List.length_cons] at l1
  have hh : (bits t).length ≤ tail.length := by rw [bitlen ht]; omega
  have hp : 2^(bits t).length ≤ (2:ℕ)^tail.length := Nat.pow_le_pow_right (by decide) hh
  have hi := (boundedRead (bits t) 0).2
  have lo := (boundedRead tail 1).1
  have hc := hs.2 t ht he
  simp only [code,hx,List.foldl_cons] at hc
  change tail.foldl readStep 1 ≤ (bits t).foldl readStep 0 at hc
  omega

end KartBridge


namespace KartBridge
open OMA.S_oeis_a227786 KarttunenWidth

private theorem cap_eq (m : ℕ) : cap m = m^2/4 := by
  obtain ⟨k,hk|hk⟩ : ∃ k, m=2*k ∨ m=2*k+1 := ⟨m/2,by omega⟩
  · subst m
    unfold cap
    rw [show 2*k/2=k by omega,show (2*k+1)/2=k by omega,
      show (2*k)^2=4*(k*k) by ring]; omega
  · subst m
    unfold cap
    rw [show (2*k+1)/2=k by omega,show (2*k+1+1)/2=k+1 by omega,
      show (2*k+1)^2=4*(k*(k+1))+1 by ring]; omega

theorem tight {s : Shape} (hs : Least s) : width s ^ 2 / 4 < mass s := by
  classical
  have hh := hs.1.1
  have hw := hs.1.2.2.2
  have hn : 0 < mass s := by
    unfold mass
    apply Finset.sum_pos'
    · intro i hi; omega
    · refine ⟨0,Finset.mem_range.mpr hh,?_⟩
      have le : (∑ i ∈ Finset.Ico (0+1) s.h, s.g i) ≤ used s :=
        Finset.sum_le_sum_of_subset (by intro i hi; exact Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)
      omega
  let n := mass s
  have h : ∃ k, n ≤ cap k := by
    refine ⟨n+1,?_⟩
    simpa using area_le_cap n 1
  let k := Nat.find h
  have hnext : n ≤ cap k := Nat.find_spec h
  have hk : 2≤k := by
    by_contra! he
    have he : k=0 ∨ k=1 := by omega
    rcases he with he|he <;> rw [he] at hnext <;> norm_num [cap,n] at hnext <;> omega
  have hprev : cap (k-1) < n := Nat.lt_of_not_ge (Nat.find_min h (show k-1<k by omega))
  let a := k/2
  let b := (k+1)/2
  have ha : 0<a := by dsimp [a]; omega
  have hb : 0<b := by dsimp [b]; omega
  have hab : a+b=k := by dsimp [a,b]; omega
  have hnab : n ≤ a*b := hnext
  have hr := deficit_bounds ha hb (show cap (a+b-1)<n by rwa [hab])
  obtain ⟨ht,hm⟩ := rect_spec ha hb hr.1 hr.2
  have hm' : mass (rect a b (a*b-n)) = mass s := hm.trans (by change a*b-(a*b-n)=n; omega)
  have wl := minwidth hs ht hm'
  change width s ≤ a+b-1 at wl
  rw [hab] at wl
  rw [← cap_eq]
  exact (cap_mono wl).trans_lt hprev

end KartBridge


namespace KartBridge
open OMA.S_oeis_a227786

private theorem seg_eq {s t : Shape} (i n : ℕ)
    (hp : ∀ k, i ≤ k → k < i+n → extra s (k+1)=extra t (k+1)) :
    seg s i n = seg t i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [seg_succ,seg_succ]
    have hh : run s i = run t i := by unfold run; rw [hp i le_rfl (by omega)]
    rw [hh, ih (i+1) (by intro k hk hkn; exact hp k (by omega) (by omega))]

private theorem nextBit (s : Shape) (i n : ℕ) :
    seg s (i+1) n=[] ∨ ∃ xs, seg s (i+1) n=(!(decide (i%2=0)))::xs := by
  cases n with
  | zero => exact Or.inl rfl
  | succ n =>
    right
    have eqb : decide ((i+1)%2=0) = !(decide (i%2=0)) := by
      by_cases h : i%2=0 <;> simp [h,show (i+1)%2= (if i%2=0 then 1 else 0) by split <;> omega]
    simp [seg_succ,run,Nat.add_comm 1,List.replicate_succ,eqb]

private theorem longer {b : Bool} {m n : ℕ} {l r : List Bool} (hm : m < n)
    (hlen : m+l.length=n+r.length) (hn : l=[] ∨ ∃ tail, l=(!b)::tail) (a : ℕ) :
    let x := (List.replicate m b++l).foldl readStep a
    let y := (List.replicate n b++r).foldl readStep a
    if b then x < y else y < x := by
  rcases hn with e|⟨q,rfl⟩
  · subst l; simp at hlen; omega
  obtain ⟨k,hk⟩ : ∃ k, n=m+(k+1) := ⟨n-m-1,by omega⟩
  subst n
  simp only [List.replicate_add, List.replicate_succ, List.append_assoc,
      List.cons_append, List.foldl_append, List.foldl_cons]
  have hq : q.length = (List.replicate k b++r).length := by simpa using (show q.length=k+r.length by simp at hlen; omega)
  cases b <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,↓reduceIte]
  · have rr := orderRead (a:=readStep ((List.replicate m false).foldl readStep a) false)
        (b:=readStep ((List.replicate m false).foldl readStep a) true) hq.symm (by simp [readStep])
    simpa only [List.foldl_append] using rr
  · have rr := orderRead (a:=readStep ((List.replicate m true).foldl readStep a) false)
        (b:=readStep ((List.replicate m true).foldl readStep a) true) hq (by simp [readStep])
    simpa only [List.foldl_append] using rr

private theorem segment_split (s : Shape) {i : ℕ} (hi : i < s.h) :
    bits s=seg s 0 i ++ (run s i ++ seg s (i+1) (s.h-(i+1))) := by
  rw [bits_seg]
  have e : s.h=i+(s.h-(i+1)+1) := by omega
  conv_lhs => rw [e,seg_add]
  simp only [Nat.zero_add,seg_succ]

theorem lex {s t : Shape} (hs : Valid s) (ht : Valid t) (hw : width s=width t)
    {j : ℕ} (hj : 0 < j) (hjs : j ≤ s.h) (hjt : j ≤ t.h)
    (hp : ∀ i, 0 < i → i < j → extra s i=extra t i)
    (hd : (j%2=0 ∧ extra t j < extra s j) ∨ (j%2=1 ∧ extra s j < extra t j)) :
    code s < code t := by
  obtain ⟨i,rfl⟩ : ∃ i, j=i+1 := ⟨j-1,by omega⟩
  have pref := seg_eq (s:=s) (t:=t) 0 i (by intro k _ hk; exact hp (k+1) (by omega) (by omega))
  have es := segment_split s (show i < s.h by omega)
  have et := segment_split t (show i < t.h by omega)
  rw [← pref] at et
  have hlen := (bitlen hs).trans (hw.trans (bitlen ht).symm)
  rw [es,et] at hlen
  simp only [List.length_append,run,List.length_replicate,Nat.add_left_cancel_iff] at hlen
  unfold code
  rw [es,et]
  simp only [List.foldl_append (l:=seg s 0 i)]
  rcases hd with ⟨par,lt⟩|⟨par,lt⟩
  · have hi : i%2≠0 := by omega
    have h := longer (b:=decide (i%2=0)) (m:=1+extra t (i+1)) (n:=1+extra s (i+1))
      (by omega) hlen.symm (nextBit t i _) ((seg s 0 i).foldl readStep 0)
    simpa only [run,decide_eq_false hi,Bool.false_eq_true,↓reduceIte] using h
  · have hi : i%2=0 := by omega
    have h := longer (b:=decide (i%2=0)) (m:=1+extra s (i+1)) (n:=1+extra t (i+1))
      (by omega) hlen (nextBit s i _) ((seg s 0 i).foldl readStep 0)
    simpa only [run,decide_eq_true hi,↓reduceIte] using h

end KartBridge

namespace KartGaps
open OMA.S_oeis_a227786 Finset

private theorem prod_bound (x y : ℕ) : x*y ≤ (x+y)^2/4 := by
  apply (Nat.le_div_iff_mul_le (by decide)).mpr
  rcases le_total x y with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h; nlinarith [Nat.zero_le (d^2)]
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h; nlinarith [Nat.zero_le (d^2)]

private theorem room {L n h w r : ℕ} (hn : L^2/4 < n)
    (hh : 0 < h) (hw : 0 < w) (hlen : h+w=L+1) (hr : n+r=h*w) : r < h ∧ r < w := by
  have hb := prod_bound h (w-1)
  have hc := prod_bound (h-1) w
  rw [show h+(w-1)=L by omega] at hb
  rw [show h-1+w=L by omega] at hc
  rw [Nat.mul_sub,Nat.mul_one] at hb
  rw [Nat.sub_mul,Nat.one_mul] at hc
  omega

private theorem room_s {s : Shape} (hs : Least s) : deficit s < s.h ∧ deficit s < s.w := by
  have hv := hs.1
  have hu := hv.2.2.2
  exact room (KartBridge.tight hs) hv.1 (by omega) (by unfold width; omega) (KartBridge.area hv)

private theorem one_le {s : Shape} (hs : Valid s) (i : ℕ) : i*s.g i ≤ deficit s := by
  by_cases hi : i < s.h
  · exact single_le_sum (f := fun j => j*s.g j) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
  · simp [hs.2.2.1 i (by omega)]

private theorem two_le {s : Shape} (hs : Valid s) {i j : ℕ} (hne : i≠j) :
    i*s.g i+j*s.g j ≤ deficit s := by
  by_cases hi : i < s.h
  · by_cases hj : j < s.h
    · have sub : ({i,j}:Finset ℕ) ⊆ range s.h := by
        intro x hx
        simp only [mem_insert,mem_singleton] at hx
        rcases hx with rfl|rfl <;> simpa
      have hh := sum_le_sum_of_subset_of_nonneg (f := fun t => t*s.g t) sub (fun _ _ _ => Nat.zero_le _)
      simpa [hne,deficit] using hh
    · simpa [hs.2.2.1 j (by omega)] using one_le hs i
  · simpa [hs.2.2.1 i (by omega)] using one_le hs j

private theorem above {s : Shape} (hs : Valid s) {i : ℕ} (hi : deficit s < i) : s.g i=0 := by
  have h := one_le hs i
  by_contra hg
  have hh : i ≤ i*s.g i := Nat.le_mul_of_pos_right _ (by omega)
  omega

private theorem sparse_deficit {s : Shape} {i : ℕ} (hi : i < s.h)
    (hc : ∀ j, j≠i → s.g j=0) : deficit s = i*s.g i := by
  unfold deficit
  apply sum_eq_single_of_mem i (mem_range.mpr hi)
  intro j _ hn; simp [hc _ hn]

private def sparse (h w i m : ℕ) : Shape :=
  ⟨h,w,fun j => (if j=i then 1 else 0)+(if j=1 then m else 0)⟩

private theorem sparse_info {h w i m : ℕ} (hi : 0 < i) (hih : i < h) (hw : 1+m < w) :
    Valid (sparse h w i m) ∧ deficit (sparse h w i m)=i+m := by
  have h1 : 1 < h := by omega
  have he (j : ℕ) : j*((if j=i then 1 else 0)+(if j=1 then m else 0)) =
      (if j=i then i else 0)+(if j=1 then m else 0)  := by
    rw [Nat.mul_add]
    have hleft : j*(if j=i then 1 else 0) = (if j=i then i else 0) := by
      by_cases he : j=i <;> simp [he]
    have hright : j*(if j=1 then m else 0) = (if j=1 then m else 0) := by
      by_cases he : j=1 <;> simp [he]
    rw [hleft,hright]
  have hu : used (sparse h w i m)=1+m := by simp [used,sparse,sum_add_distrib,hih,h1]
  refine ⟨⟨by exact Nat.zero_lt_of_lt hih,?_,?_,by change used (sparse h w i m)<w; rwa [hu]⟩,?_⟩
  · simp [sparse,show 0≠i by omega]
  · intro j hj
    change h ≤ j at hj
    simp [sparse,show j≠i by omega,show j≠1 by omega]
  · simp [deficit,sparse,he,sum_add_distrib,hih,h1]

private theorem no_better {s t : Shape} (hs : Least s) (ht : Valid t) (hm : mass t=mass s)
    (hw : width t=width s) {j : ℕ} (hj : 0 < j) (hjt : j ≤ t.h) (hjs : j ≤ s.h)
    (hp : ∀ i, 0 < i → i < j → extra t i=extra s i)
    (hd : (j%2=0 ∧ extra s j < extra t j) ∨ (j%2=1 ∧ extra t j < extra s j)) : False :=
  (Nat.not_lt_of_ge (hs.2 t ht hm)) (KartBridge.lex ht hs.1 hw hj hjt hjs hp hd)

private theorem at_gap (s : Shape) {j : ℕ} (hj : j < s.h) : extra s j=s.g (s.h-j) :=
  if_neg (by omega)

private theorem required {s : Shape} (hs : Least s) {i : ℕ}
    (hi : 0 < i) (hlo : i ≤ deficit s) (hhi : deficit s ≤ i+1) (hp : (s.h-i)%2=0)
    (hr : 2 ≤ deficit s) : 0 < s.g i := by
  by_contra! zero
  let m := deficit s-i
  have hm : m ≤ 1 := by dsimp [m]; omega
  have hrange := room_s hs
  let t := sparse s.h s.w i m
  obtain ⟨vt,dt⟩ := sparse_info (m := m) hi (by omega : i < s.h) (by omega : 1+m < s.w)
  have equalMass : mass t=mass s := by
    have ht := KartBridge.area vt
    have hh := KartBridge.area hs.1
    change mass t+deficit (sparse s.h s.w i m)=s.h*s.w at ht
    rw [dt] at ht
    dsimp [m] at ht
    omega
  have before (j : ℕ) (hj : j < i ∨ i < j) (hj1 : j≠1) : t.g j=0 := by
    change (if j=i then 1 else 0)+(if j=1 then m else 0)=0
    simp [show j≠i by omega,hj1]
  by_cases hg : 0 < s.g (i+1)
  · have hgt : i+1 < s.h := by
      by_contra! hn
      rw [hs.1.2.2.1 _ hn] at hg
      omega
    let j := s.h-(i+1)
    apply no_better hs vt equalMass rfl (j:=j) (by dsimp [j]; omega) (by dsimp [t,sparse,j]; omega) (by dsimp [j]; omega)
    · intro k _ hk
      have hk' : k < s.h := by dsimp [j] at hk; omega
      have hix : i+1 < s.h-k := by dsimp [j] at hk; omega
      rw [at_gap t (by exact hk'),at_gap s hk']
      change t.g (s.h-k)=s.g (s.h-k)
      exact (before (s.h-k) (Or.inr (by omega)) (by omega)).trans (above hs.1 (by omega)).symm
    · right
      have hj : j < s.h := by dsimp [j]; omega
      rw [at_gap t (by exact hj),at_gap s hj]
      change j%2=1 ∧ t.g (s.h-j) < s.g (s.h-j)
      rw [show s.h-j=i+1 by dsimp [j]; omega]
      rw [before _ (Or.inr (by omega)) (by omega)]
      exact ⟨by dsimp [j]; omega,hg⟩
  · let j := s.h-i
    apply no_better hs vt equalMass rfl (j:=j) (by dsimp [j]; omega) (by dsimp [t,sparse,j]; omega) (by dsimp [j]; omega)
    · intro k _ hk
      have hk' : k < s.h := by dsimp [j] at hk; omega
      have hix : i < s.h-k := by dsimp [j] at hk; omega
      have hz : s.g (s.h-k)=0 := by
        rcases eq_or_ne (s.h-k) (i+1) with he|he
        · rw [he]; omega
        · apply above hs.1; omega
      rw [at_gap t (by exact hk'),at_gap s hk']
      exact (before _ (Or.inr hix) (by omega)).trans hz.symm
    · left
      have hj : j < s.h := by dsimp [j]; omega
      rw [at_gap t (by exact hj),at_gap s hj]
      change j%2=0 ∧ s.g (s.h-j) < t.g (s.h-j)
      rw [show s.h-j=i by dsimp [j]; omega]
      exact ⟨hp,by simp [t,sparse]; omega⟩


private theorem gap_one {s : Shape} (hs : Least s) {i : ℕ} (hi : 2 ≤ i)
    (hr : deficit s ≤ i+1) (hg : 0 < s.g i) : maxGap s ≤ 1 := by
  apply Finset.sup_le
  intro j _
  by_cases hj : j=0
  · simp [hj,hs.1.2.1]
  by_cases he : j=i
  · subst j
    by_contra! hn
    have H := one_le hs.1 i
    have H' := Nat.mul_le_mul_left i (show 2 ≤ s.g i by omega)
    omega
  · have H := two_le hs.1 (i:=i) (j:=j) (Ne.symm he)
    have H' : i ≤ i*s.g i := Nat.le_mul_of_pos_right _ hg
    have H'' : s.g j ≤ j*s.g j := Nat.le_mul_of_pos_left _ (by omega)
    omega

private theorem fixed {s : Shape} (hs : Least s) :
    maxGap s ≤ 2 ∧ (maxGap s=2 ↔ s.h%2=1 ∧ deficit s=2) := by
  by_cases hr : 2 ≤ deficit s
  · let i := if (s.h-deficit s)%2=0 then deficit s else deficit s-1
    have hd := room_s hs
    have hlo : 1 ≤ i ∧ i ≤ deficit s ∧ deficit s ≤ i+1 ∧ (s.h-i)%2=0 := by dsimp [i]; split <;> omega
    have hg := required hs hlo.1 hlo.2.1 hlo.2.2.1 hlo.2.2.2 hr
    by_cases hi : 2 ≤ i
    · have hh := gap_one hs hi hlo.2.2.1 hg
      have bad : ¬(s.h%2=1 ∧ deficit s=2) := by dsimp [i] at hi; split at hi <;> omega
      omega
    · have h1 : i=1 := by omega
      have h2 : deficit s=2 := by omega
      rw [h1] at hg
      have hzero (k : ℕ) (hk : k≠1) : s.g k=0 := by
        by_cases hz : k=0
        · simpa [hz] using hs.1.2.1
        · have H := two_le hs.1 (i:=1) (j:=k) (Ne.symm hk)
          by_contra hn
          have H' : k ≤ k*s.g k := Nat.le_mul_of_pos_right _ (by omega)
          omega
      have e := sparse_deficit (show 1 < s.h by omega) hzero
      have g1 : s.g 1=2 := by omega
      have hlo' : s.g 1 ≤ maxGap s := le_sup (s := range s.h) (f:=s.g) (by simp; omega)
      have hhi' : maxGap s ≤ 2 := by
        apply Finset.sup_le
        intro j _
        rcases eq_or_ne j 1 with rfl|ne
        · omega
        · rw [hzero j ne]; omega
      omega
  · have hhi : maxGap s ≤ 1 := by
      apply Finset.sup_le
      intro j _
      rcases eq_or_ne j 0 with rfl|ne
      · rw [hs.1.2.1]; omega
      · have H := one_le hs.1 j
        have H' : s.g j ≤ j*s.g j := Nat.le_mul_of_pos_left _ (by omega)
        omega
    omega

private theorem special {s : Shape} (hs : Least s) (hgap : maxGap s=2) :
    s.h%2=1 ∧ deficit s=2 ∧ s.g 1=2 ∧ ∀ i, i≠1 → s.g i=0 := by
  obtain ⟨ho,hr⟩ := (fixed hs).2.mp hgap
  have hd := room_s hs
  have hh := required hs (i:=1) (by decide) (by omega) (by omega) (by omega) (by omega)
  have hh' (k : ℕ) (hk : k≠1) : s.g k=0 := by
    rcases eq_or_ne k 0 with rfl|h0
    · exact hs.1.2.1
    · by_contra hz
      have H := two_le hs.1 (i:=1) (j:=k) (Ne.symm hk)
      have H' : k ≤ k*s.g k := Nat.le_mul_of_pos_right _ (by omega)
      omega
  have e := sparse_deficit (show 1 < s.h by omega) hh'
  exact ⟨ho,hr,by omega,hh'⟩

private def rect (h w : ℕ) : Shape := ⟨h,w,fun _ => 0⟩

private theorem rect_info {h w : ℕ} (hh : 0 < h) (hw : 0 < w) :
    Valid (rect h w) ∧ deficit (rect h w)=0 := by simp [Valid,rect,used,deficit,hh,hw]

private theorem defeat {s : Shape} (hs : Least s) (hgap : maxGap s=2)
    (h w i r : ℕ) (hi : 2 ≤ i) (hir : i ≤ r) (hh : i < h) (hw : 0 < w)
    (hl : h+w=s.h+s.w) (hm : mass s+r=h*w) (hpos : h-i < s.h-1) (heven : (h-i)%2=0) : False := by
  obtain ⟨_,_,_,hz⟩ := special hs hgap
  have vr := room (KartBridge.tight hs) (by omega : 0 < h) hw
    (show h+w=width s+1 by unfold width; omega) hm
  let t := sparse h w i (r-i)
  obtain ⟨hv,hdef⟩ := sparse_info (m:=r-i) (by omega : 0 < i) hh (by omega : 1+(r-i) < w)
  have hm' : mass t=mass s := by
    have H := KartBridge.area hv
    change mass t+deficit (sparse h w i (r-i))=h*w at H
    omega
  apply no_better hs hv hm' (by unfold width; change h+w-1=s.h+s.w-1; omega)
    (j:=h-i) (by omega) (by dsimp [t,sparse]; omega) (by omega)
  · intro k _ hk
    rw [at_gap t (by change k < h; omega),at_gap s (by omega)]
    change (if h-k=i then 1 else 0)+(if h-k=1 then r-i else 0)=s.g (s.h-k)
    simp [show h-k≠i by omega,show h-k≠1 by omega,hz (s.h-k) (by omega)]
  · left
    rw [at_gap t (by change h-i < h; omega),at_gap s (by omega)]
    change (h-i)%2=0 ∧ s.g (s.h-(h-i)) < (if h-(h-i)=i then 1 else 0)+(if h-(h-i)=1 then r-i else 0)
    simp [heven,show h-(h-i)=i by omega,show i≠1 by omega,hz (s.h-(h-i)) (by omega)]

private theorem dims {s : Shape} (hs : Least s) (hgap : maxGap s=2) :
    s.w=s.h ∨ s.w=s.h+2 := by
  obtain ⟨ho,hr,hg,hz⟩ := special hs hgap
  have H := KartBridge.area hs.1
  have hv := room_s hs
  by_contra! hnot
  by_cases small : s.w < s.h
  · have ha : mass s+(s.h-s.w+1)=(s.h-1)*(s.w+1) := by
      rw [Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
      have hh := Nat.le_mul_of_pos_left (s.w+1) (show 0 < s.h by omega)
      omega
    have hd := room (KartBridge.tight hs) (by omega : 0 < s.h-1) (by omega : 0 < s.w+1)
      (show s.h-1+(s.w+1)=width s+1 by unfold width; omega) ha
    exact defeat hs hgap (s.h-1) (s.w+1) 2 (s.h-s.w+1) (by decide) (by omega)
      (by omega) (by omega) (by omega) ha (by omega) (by omega)
  by_cases mid : s.w=s.h+1
  · let t := rect (s.h-1) (s.w+1)
    have vt := (rect_info (by omega : 0 < s.h-1) (by omega : 0 < s.w+1)).1
    have he := KartBridge.area vt
    have hd := (rect_info (by omega : 0 < s.h-1) (by omega : 0 < s.w+1)).2
    have eq : mass t=mass s := by
      change mass t+deficit (rect (s.h-1) (s.w+1))=(s.h-1)*(s.w+1) at he
      rw [hd,Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one] at he
      omega
    apply no_better hs vt eq (by unfold width; change s.h-1+(s.w+1)-1=s.h+s.w-1; omega)
      (j:=s.h-1) (by omega) (by rfl) (by omega)
    · intro j _ hj
      rw [at_gap t (by exact hj),at_gap s (by omega),hz _ (by omega)]
      rfl
    · left
      rw [at_gap s (by omega),show s.h-(s.h-1)=1 by omega,hg]
      have et : extra t (s.h-1)=s.w := by simp [t,rect,extra,used]
      rw [et]; omega
  · have large : s.h+3 ≤ s.w := by omega
    have ha : mass s+(s.w-s.h+1)=(s.h+1)*(s.w-1) := by
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_sub,Nat.mul_one]
      have hh := Nat.le_mul_of_pos_right s.h (show 0 < s.w by omega)
      omega
    have hd := room (KartBridge.tight hs) (by omega : 0 < s.h+1) (by omega : 0 < s.w-1)
      (show s.h+1+(s.w-1)=width s+1 by unfold width; omega) ha
    exact defeat hs hgap (s.h+1) (s.w-1) 4 (s.w-s.h+1) (by decide) (by omega)
      (by omega) (by omega) (by omega) ha (by omega) (by omega)


/-- A shape of balanced height a or a+1 has no competitor of shorter width. -/
private theorem boxed {s : Shape} (hs : Least s) {a w : ℕ} (ha : 3 ≤ a)
    (hw : w=a ∨ w=a+2) (hm : mass s+2=a*w) (htarget : width s ≤ a+w-1) :
    s.h+s.w=a+w ∧ a-1 ≤ s.h ∧ s.h*(s.w-1) ≤ a*(w-1) := by
  have hv := hs.1
  have hh := hv.1
  have hp := hv.2.2.2
  have harea := KartBridge.area hv
  have pp := prod_bound s.h s.w
  have len : s.h+s.w=a+w := by
    unfold width at htarget
    by_contra! hn
    have hi : s.h+s.w ≤ a+w-1 := by omega
    have all := Nat.pow_le_pow_left hi 2
    have hM : 4*(mass s) ≤ (s.h+s.w)^2 := by omega
    rcases hw with eqw|eqw <;> subst w
    · have hsub : a+a-1+1=a+a := by omega
      have b := congrArg (fun t:ℕ => t*t) hsub
      nlinarith
    · have hsub : a+(a+2)-1=a+a+1 := by omega
      rw [hsub] at all
      nlinarith
  have ha' : (3:ℤ) ≤ a := by exact_mod_cast ha
  have hm' : (mass s:ℤ)+2=(a:ℤ)*w := by exact_mod_cast hm
  have he' : (s.h:ℤ)+s.w=(a:ℤ)+w := by exact_mod_cast len
  have ar' : (mass s:ℤ)+(deficit s:ℤ)=(s.h:ℤ)*s.w := by exact_mod_cast harea
  have hr : (0:ℤ) ≤ deficit s := by positivity
  have hd : a-1 ≤ s.h := by
    by_contra! hn
    have hx : (2:ℤ) ≤ (a:ℤ)-s.h := by omega
    have H := mul_nonneg (show (0:ℤ) ≤ (a:ℤ)-s.h-2 by omega) (show (0:ℤ) ≤ (a:ℤ)-s.h+2 by omega)
    have he : (s.w:ℤ)=(a:ℤ)+w-s.h := by omega
    rw [he] at ar'
    rcases hw with eqw|eqw <;> subst w <;> push_cast at * <;> nlinarith
  refine ⟨len,hd,?_⟩
  have bounds := prod_bound s.h (s.w-1)
  rw [show s.h+(s.w-1)=a+w-1 by omega] at bounds
  have he : (a+w-1)^2=4*(a*(w-1))+1 := by
    rcases hw with eqw|eqw <;> subst w
    · have hx : a-1+1=a := by omega
      have hy : a+a-1 = a+(a-1) := by omega
      rw [hy]
      generalize a-1=b at hx ⊢
      rw [← hx]
      ring
    · rw [show a+(a+2)-1=a+a+1 by omega,show a+2-1=a+1 by omega]; ring
  rw [he] at bounds
  omega

private theorem cost_prefix {s : Shape} (hs : Valid s) {j : ℕ} (hj : j ≤ s.h)
    {v : ℕ} (hval : v ≤ extra s j) : (s.h-j)*v ≤ deficit s := by
  rcases eq_or_lt_of_le hj with rfl|hle
  · simp
  · have ht := one_le hs (s.h-j)
    rw [at_gap s hle] at hval
    exact (Nat.mul_le_mul_left _ hval).trans ht

private theorem before_zero {s : Shape} (hs : Least s) {a w : ℕ} (ha : 3 ≤ a) (ho : a%2=1)
    (hw : w=a ∨ w=a+2) (hm : mass s+2=a*w) (q : Shape)
    (qh : q.h=a) (qv : Valid q) (qm : mass q=mass s) (qw : width q=width s)
    (qz : ∀ j, j < a-1 → extra q j=0) (ht : a-1 ≤ s.h) (hb : s.h*(s.w-1) ≤ a*(w-1))
    (j : ℕ) (hj : j < a-1) (hpos : 0 < j) : extra s j=0 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_contra! hplus
    have H := KartBridge.area hs.1
    have vs := hs.1.2.2.2
    by_cases he : j%2=0
    · have hc := cost_prefix hs.1 (by omega : j ≤ s.h) (show 1 ≤ extra s j by omega)
      rw [Nat.mul_one] at hc
      simp only [Nat.mul_sub,Nat.mul_one] at hb
      have hw' : a ≤ a*w := Nat.le_mul_of_pos_right _ (by rcases hw with eqw|eqw <;> subst w <;> omega)
      have hW' : s.h ≤ s.h*s.w := Nat.le_mul_of_pos_right _ (by omega)
      omega
    · apply no_better hs qv qm qw hpos (by omega) (by omega)
      · intro i hp hi
        rw [qz _ (by omega),ih i hi (by omega) hp]
      · right; rw [qz _ hj]; omega

private theorem forces_square {s : Shape} (hs : Least s) {a w : ℕ}
    (ha : 3 ≤ a) (ho : a%2=1) (hw : w=a ∨ w=a+2) (hm : mass s+2=a*w) : maxGap s=2 := by
  have hw' : 2 < w := by rcases hw with eqw|eqw <;> subst w <;> omega
  let q := sparse a w 1 1
  obtain ⟨qv,qr⟩ := sparse_info (m:=1) (by decide : 0 < 1) (by omega : 1 < a) (by omega : 1+1 < w)
  have he := KartBridge.area qv
  change mass q+deficit (sparse a w 1 1)=a*w at he
  have qm : mass q=mass s := by omega
  have len := KartBridge.minwidth hs qv qm
  change width s ≤ a+w-1 at len
  obtain ⟨hwidth,height,bound⟩ := boxed hs ha hw hm len
  have qw : width q=width s := by unfold width; change a+w-1=s.h+s.w-1; omega
  have qz (j : ℕ) (hj : j < a-1) : extra q j=0 := by
    rw [at_gap q (by change j < a; omega)]
    simp [q,sparse,show a-j≠1 by omega]
  have pref := before_zero hs ha ho hw hm q (by rfl) qv qm qw qz height bound
  have qtwo : extra q (a-1)=2 := by
    rw [at_gap q (by change a-1 < a; omega)]
    simp [q,sparse,show a-(a-1)=1 by omega]
  have large : 2 ≤ extra s (a-1) := by
    by_contra! hz
    apply no_better hs qv qm qw (j:=a-1) (by omega) (by change a-1 ≤ a; omega) height
    · intro j hp hj; rw [qz _ hj,pref _ hj hp]
    · left; rw [qtwo]; omega
  have d := cost_prefix hs.1 height large
  have ar := KartBridge.area hs.1
  have Hh : s.h ≤ a := by
    by_contra! hn
    have d' : (2:ℤ)*((s.h:ℤ)-a+1) ≤ deficit s := by omega
    have hA : (mass s:ℤ)+(deficit s:ℤ)=(s.h:ℤ)*s.w := by exact_mod_cast ar
    have hm' : (mass s:ℤ)+2=(a:ℤ)*w := by exact_mod_cast hm
    have he : (s.w:ℤ)=(a:ℤ)+w-s.h := by omega
    rw [he] at hA
    have hp := sq_pos_of_pos (show (0:ℤ) < (s.h:ℤ)-a by omega)
    rcases hw with eqw|eqw <;> subst w <;> push_cast at * <;> nlinarith
  have eq : s.h=a := by
    by_contra! hz
    have zero : deficit s=0 := by
      unfold deficit
      apply sum_eq_zero
      intro i hi
      rcases eq_or_ne i 0 with rfl|hne
      · simp
      · have hn : i < s.h := mem_range.mp hi
        have H := pref (s.h-i) (by omega) (by omega)
        rw [at_gap s (by omega),show s.h-(s.h-i)=i by omega] at H
        simp [H]
    have H : s.w=w+1 := by omega
    rw [zero,H,Nat.add_zero,Nat.mul_add,Nat.mul_one] at ar
    have e : a=s.h+1 := by omega
    rw [e,Nat.add_mul,Nat.one_mul] at hm
    rcases hw with h|h <;> omega
  have ew : s.w=w := by omega
  apply (fixed hs).2.mpr
  rw [eq,ew] at ar
  omega


theorem result : type_of% @OMA.S_oeis_a227786.main := by
  refine ⟨KartBridge.exists_least,?_⟩
  intro s hs
  refine ⟨(fixed hs).1,?_⟩
  constructor
  · intro hg
    obtain ⟨ho,hr,_,_⟩ := special hs hg
    have hh := room_s hs
    have hm := KartBridge.area hs.1
    rcases dims hs hg with h|h
    · refine ⟨s.h,by omega,?_⟩
      rw [h,hr] at hm
      rw [show (s.h+1)%2=0 by omega]
      nlinarith
    · refine ⟨s.h+1,by omega,?_⟩
      rw [h,hr] at hm
      rw [show (s.h+1+1)%2=1 by omega]
      nlinarith
  · rintro ⟨k,hk,hm⟩
    by_cases h : k%2=1
    · apply forces_square hs (a:=k) (w:=k) hk h (Or.inl rfl)
      rw [show (k+1)%2=0 by omega] at hm
      nlinarith
    · have he : k-1+1=k := by omega
      apply forces_square hs (a:=k-1) (w:=k-1+2) (by omega) (by omega) (Or.inr rfl)
      rw [show (k+1)%2=1 by omega,← he] at hm
      nlinarith


end KartGaps

theorem OMA.solution : type_of% @OMA.S_oeis_a227786.main := KartGaps.result
