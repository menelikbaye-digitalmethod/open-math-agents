import OMAStatements.S_oeis_a060432
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.ClearExcept
import Mathlib.Tactic.ByContra
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Preimage
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace OMA.QuotaConstruction


/-- Integer sites in increasing order. The index n gives n+1 sites. -/
structure Sites (n : ℕ) where
  point : Fin (n+1) → ℤ
  increasing : StrictMono point

namespace Sites

def distance {n : ℕ} (s : Sites n) (d : ℕ) : Finset (Fin (n+1) × Fin (n+1)) :=
  Finset.univ.filter fun p => s.point p.2 - s.point p.1 = d

def admissible {n : ℕ} (s : Sites n) : Prop := ∀ d > 0, (s.distance d).card ≤ d

def diameter {n : ℕ} (s : Sites n) := (s.point (Fin.last n) - s.point 0).toNat

end Sites


end OMA.QuotaConstruction
namespace OMA.QuotaConstruction

def low (m : ℕ) := 2*m+1

def lowerGap (H s : ℕ) := if (s-H)%2=1 then s-H else s-H-1

def flatBound (H d lo hi trim : ℕ) :=
  ∑ s ∈ Finset.Icc (H+low lo) (H+low hi+1),
    if s∣d then (H-lowerGap H s+1-d/s-(if s≤H+2 then trim else 0)) else 0

def dropTest (H i D : ℕ) :=
  decide (0 < (D+H)/(H+i) ∧ D+i ≤ (D+H)/(H+i)*(H+i))

def dropBound (H d lo hi : ℕ) :=
  ∑ m ∈ Finset.Icc lo hi, ((Finset.range 2).filter (fun e => dropTest H (low m) (d+e))).card

def edgeBound (H d lo hi : ℕ) :=
  ((Finset.Icc lo hi).filter (fun m => (H+low (m+1))∣(d-H))).card

def regularBound (H d lo hi trim : ℕ) :=
  2*(2*(d/(H+1))+2-((d-1)/H+1)) + flatBound H d lo hi trim +
    dropBound H d lo hi + edgeBound H d lo hi

def triStride (K r : ℕ) := if r=0 then 2*K else 2*K+1

def triOff (K r : ℕ) := if r=0 then 0 else 1+(r-1)*K

def triSize (j r : ℕ) := if r=0 then j+1 else j

def cellCap (K j d r s : ℕ) :=
  if triStride K r=triStride K s then
    if triStride K r ∣ d+triOff K r-triOff K s then
      triSize j s-(d+triOff K r-triOff K s)/triStride K r else 0
  else 1

def prefixBound (K j d : ℕ) :=
  ∑ r ∈ Finset.range 3, ∑ s ∈ Finset.range 3, cellCap K j d r s

def envelope (H j d : ℕ) := if 2*j<H+1 then
  prefixBound (H+1) j d + regularBound H d 0 ((H-1)/2) j + (2*(d/(H+1))+1)
  else regularBound (H+1) d 0 ((j-1)/2) 0 +
    (if j<H then regularBound H d (j/2) ((H-1)/2) 0 + (2*(d/(H+1))+1) else 0)

def sameCap (s v d : ℕ) := if s∣d then v-d/s else 0

def prefixAt (K j d : ℕ) := 4+sameCap (2*K) (j+1) d+2*sameCap (2*K+1) j d+
    sameCap (2*K+1) j (d-K)+sameCap (2*K+1) j (d+K)

def quickWeight (K d : ℕ) : ℕ→ℕ
  | 0 => 0
  | q+1 => quickWeight K d q+(if d%(q+1)=0 then 2*K+2-d/(q+1) else 0)

def bigExtra (K d : ℕ) := let J:=(K+1)/2
  if K+J-1 ≤ d then min (K+3-J) (if d < 2*(K+J-1) then 2*K+2-d else K+3-J) else 0

def columnBudget (K d : ℕ) :=
  let H:=K-1
  let Q:=d/K
  let W:=quickWeight K d Q
  let dr:=min (K+1) ((d+1-H)/2+1)
  let dr':=min (K+2) ((d+1-H)/2+3)
  let sm:=prefixAt K (H/2) d + W + dr + 5*Q+5
  let bg:=W+bigExtra K d+dr'+8*Q+9
  decide (d < K*K/2 ∧ sm ≤ d ∧ bg ≤ d)

def finiteCount (H j : ℕ) := H*(H+1)/2+j

def easyCell (K j d : ℕ) := decide (d ≤ K ∨ (d < K+K-1 ∧ 2*j < K) ∨
    (K < d ∧ d-K+2 ≤ j ∧ K ≤ 2*j) ∨ finiteCount (K-1) j ≤ d)

def positiveSweep (f : ℕ→Bool) : ℕ→Bool
  | 0 => true
  | n+1 => positiveSweep f n && f (n+1)

theorem sweep_sound {f : ℕ→Bool} {n j : ℕ} (e : positiveSweep f n=true) (h : 0 < j) (top : j ≤ n) :
    f j=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [positiveSweep,Bool.and_eq_true] at e
    obtain ⟨a,b⟩ := e
    by_cases h' : j=n+1
    · simpa [h'] using b
    · exact ih a (by omega)

def smoothWeight (K lower : ℕ) : ℕ→ℕ
  | 0 => 0
  | q+1 => smoothWeight K lower q+(2*K+2-lower/(q+1))

def wideTest (K a Q : ℕ) :=
  let w:=smoothWeight K a Q
  decide (2*w+K+8*Q+12≤a ∧ w+5*((K-1)/2)+5+K+1+5*Q+5≤a)

def alternative (K j : ℕ) : Bool := if K≤22 then true else
  match K with
  | 23 => decide ((11≤j ∧ j≤21))
  | 24 => decide ((12≤j ∧ j≤22))
  | 25 => decide ((13≤j ∧ j≤23))
  | 26 => decide ((13≤j ∧ j≤15))
  | 27 => decide ((14≤j ∧ j≤15))
  | 28 => decide ((14≤j ∧ j≤15))
  | 29 => decide (j=15)
  | 30 => decide (j=15)
  | 31 => decide ((16≤j ∧ j≤17))
  | 32 => decide ((16≤j ∧ j≤17))
  | 33 => decide (j=17)
  | 34 => decide (j=17)
  | 35 => decide ((18≤j ∧ j≤19))
  | 36 => decide ((18≤j ∧ j≤19))
  | 37 => decide (j=19)
  | 38 => decide (j=19)
  | 41 => decide (j=21)
  | 42 => decide (j=21)
  | 45 => decide (j=23)
  | 46 => decide (j=23)
  | _ => false

def flatTerm (H d trim s : ℕ) :=
  if s∣d then H-lowerGap H s+1-d/s-(if s≤H+2 then trim else 0) else 0

def rowCost (H d trim m : ℕ) :=
  let s:=H+low m
  flatTerm H d trim s+flatTerm H d trim (s+1)+
    (if dropTest H (low m) d then 1 else 0)+
    (if dropTest H (low m) (d+1) then 1 else 0)+
    (if H+low (m+1)∣d-H then 1 else 0)

def prefixCosts (H d : ℕ) : ℕ→ℕ
  | 0 => 0
  | n+1 => prefixCosts H d n+rowCost H d 0 n

def stepBase (H d : ℕ) := 2*(2*(d/(H+1))+2-((d-1)/H+1))

def costTable (H d : ℕ) : ℕ→ℕ→ℕ→List ℕ
  | 0, _, v => [v]
  | n+1, m, v => v::costTable H d n (m+1) (v+rowCost H d 0 m)

def costAt : List ℕ→ℕ→ℕ
  | [], _ => 0
  | v::_, 0 => v
  | _::vs, n+1 => costAt vs n

def cachedBound (H j d : ℕ) (S T : List ℕ) :=
  let K:=H+1
  let q:=2*(d/K)+1
  let n:=(H-1)/2+1
  if 2*j<K then prefixAt K j d+ (stepBase H d+rowCost H d j 0+
      (costAt S n-costAt S 1))+q
  else stepBase K d+costAt T ((j-1)/2+1)+
    (if j<H then stepBase H d+(costAt S n-costAt S (j/2))+q else 0)

def remainingCell (K j d : ℕ) (s t : List ℕ) := alternative K j || easyCell K j d ||
  decide (cachedBound (K-1) j d s t≤d)

def columnCheck (K d : ℕ) :=
  let H:=K-1
  let s:=costTable H d ((H-1)/2+1) 0 0
  let t:=costTable (H+1) d (H/2+1) 0 0
  columnBudget K d || positiveSweep (fun j => remainingCell K j d s t) K

def intervalCheck (f : ℕ→Bool) (a n : ℕ) := positiveSweep (fun i => f (a+i-1)) n

theorem interval_sound {f : ℕ→Bool} {a n d : ℕ} (ha : a≤d) (hn : d<a+n)
    (h : intervalCheck f a n=true) : f d=true := by
  have e := sweep_sound (f:=fun i => f (a+i-1)) h (j:=d-a+1) (by omega) (by omega)
  simpa only [show a+(d-a+1)-1=d by omega] using e

def finiteRows (H : ℕ) := (List.range ((H+1)/2)).flatMap fun m =>
  let i:=2*m+1
  (List.range (2*(H-i)+1)).map fun u => if u%2=0 then i+u/2 else H-u/2

def finiteCut (H j : ℕ) := (List.range j).foldl (fun acc r => acc+(H-r)) 0

def finiteWord (K j : ℕ) := if 2*j < K then
  ((List.range j).flatMap (fun u => [u+1,K,K-(u+1)]))++(finiteRows (K-1)).drop (2*j)
  else (finiteRows K).take (finiteCut K j)++(finiteRows (K-1)).drop (finiteCut (K-1) j)

def finiteDiameter (H j : ℕ) := H*(H+1)*(2*H+1)/6+j*(H+1)

structure Pack where
  scale : ℕ
  front : ℕ
  back : ℕ
deriving Repr

def emptyPack : Pack := ⟨1,0,0⟩

def joinPack (a b : Pack) : Pack := ⟨a.scale*b.scale,a.front+a.scale*b.front,b.back+b.scale*a.back⟩

def unitPack (B g : ℕ) : Pack := let p:=B^g; ⟨p,p,p⟩

def pairPacks : List Pack→List Pack
  | a::b::xs => joinPack a b::pairPacks xs
  | xs => xs

def multiPack : ℕ→List Pack→Pack
  | 0, xs => xs.foldr joinPack emptyPack
  | fuel+1,xs => multiPack fuel (pairPacks xs)

def fastPack (B : ℕ) (L : List ℕ) : Pack :=
  let v:=multiPack (Nat.log2 L.length+1) (L.map (unitPack B))
  ⟨v.scale,1+v.front,1+v.back⟩

def digitsOK (B : ℕ) : ℕ→ℕ→ℕ→Bool
  | 0, _, _ => true
  | k+1, d, z => decide (z%B ≤ d) && digitsOK B k (d+1) (z/B)

def fastCheck (K j : ℕ) :=
  let L := finiteWord K j
  let N := finiteCount (K-1) j
  let D := finiteDiameter (K-1) j
  let B := 2^(Nat.log2 (N+1)+1)
  let x := fastPack B L
  let z := x.back*x.front/(B*x.scale)
  decide (L.length=N ∧ L.sum=D) && L.all (fun g => decide (0<g)) &&
    digitsOK B N 1 (z%(B^N))

end OMA.QuotaConstruction

namespace OMA.QuotaConstruction

/-- A distance is covered by a direct column bound or by a quotient interval. -/
def series (K a b : ℕ) : Prop := ∀ d, a≤d → d<b →
  columnCheck K d=true ∨ ∃ l Q, l≤d ∧ d/K≤Q ∧ wideTest K l Q=true

theorem merge_series {K a b c : ℕ} (l : series K a b) (r : series K b c) : series K a c := by
  intro d ha hc
  by_cases cut : d<b
  · exact l d ha cut
  · exact r d (Nat.le_of_not_gt cut) hc

theorem checked_series {K a b : ℕ} (_hk : 1<K) (_ha : K<a) (hab : a≤b)
    (certified : intervalCheck (columnCheck K) a (b-a)=true) : series K a b := by
  intro d h₁ h₂
  exact Or.inl (interval_sound h₁ (by omega) certified)

theorem wide_series {K a b Q : ℕ} (hK : 1<K) (_ha : K<a) (hb : b≤(Q+1)*K)
    (data : wideTest K a Q=true) : series K a b := by
  intro d l r
  have q := (Nat.div_lt_iff_lt_mul (show 0<K by omega)).mpr (r.trans_le hb)
  exact Or.inr ⟨a,Q,l,Nat.le_of_lt_succ q,data⟩

theorem wide_stripes {K a b m M : ℕ} (hK : 1<K) (_ha : K<a) (lower : m*K≤a) (upper : b≤M*K)
    (data : intervalCheck (fun q => wideTest K (q*K) q) m (M-m)=true) : series K a b := by
  intro d l r
  let q := d/K
  have hp : 0<K := by omega
  have qlo : m≤q := (Nat.le_div_iff_mul_le hp).mpr (lower.trans l)
  have qhi : q<M := (Nat.div_lt_iff_lt_mul hp).mpr (r.trans_le upper)
  exact Or.inr ⟨q*K,q,Nat.div_mul_le_self _ _,le_refl _,interval_sound
    (f:=fun q => wideTest K (q*K) q) qlo (by omega) data⟩

end OMA.QuotaConstruction

namespace OMA.QuotaConstruction

theorem checkedSpan {K a b : ℕ}
    (cert : (decide (1<K ∧ K<a ∧ a≤b) && intervalCheck (columnCheck K) a (b-a))=true) : series K a b := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at cert
  exact checked_series cert.1.1 cert.1.2.1 cert.1.2.2 cert.2

theorem easySpan {K a b : ℕ} (q : ℕ)
    (cert : (decide (1<K ∧ K<a ∧ b≤(q+1)*K) && wideTest K a q)=true) : series K a b := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at cert
  exact wide_series cert.1.1 cert.1.2.1 cert.1.2.2 cert.2

theorem fullSpan {K a b : ℕ} (m M : ℕ)
    (cert : (decide (1<K ∧ K<a ∧ m*K≤a ∧ b≤M*K) &&
        intervalCheck (fun q => wideTest K (q*K) q) m (M-m))=true) : series K a b := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at cert
  exact wide_stripes cert.1.1 cert.1.2.1 cert.1.2.2.1 cert.1.2.2.2 cert.2

end OMA.QuotaConstruction


namespace OMA.QuotaConstruction

def wordRange (K a b : ℕ) : Prop := ∀ j, a≤j → j<b → alternative K j=true → fastCheck K j=true

theorem merge_words {K a b c : ℕ} (l : wordRange K a b) (r : wordRange K b c) : wordRange K a c := by
  intro j lo hi flag
  by_cases h : j<b
  · exact l j lo h flag
  · exact r j (by omega) hi flag

theorem checked_words {K a b : ℕ} (h : a≤b)
    (test : intervalCheck (fun j => !alternative K j || fastCheck K j) a (b-a)=true) : wordRange K a b := by
  intro j lo hi flag
  have e := interval_sound (f:=fun j => !alternative K j || fastCheck K j) lo (by omega) test
  simpa [flag] using e

theorem alt_off {K j : ℕ} (h : 46<K) : alternative K j=false := by
  unfold alternative
  rw [if_neg (by omega)]
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show 47≤K by omega)
  rw [show K=t+47 by omega]
  rfl


set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_1_1 : wordRange 1 1 2 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_1 : wordRange 1 1 2 :=
  witness_1_1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_2_1 : wordRange 2 1 3 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_2 : wordRange 2 1 3 :=
  witness_2_1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_3_1 : wordRange 3 1 4 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_3 : wordRange 3 1 4 :=
  witness_3_1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_4_1 : wordRange 4 1 5 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_4 : wordRange 4 1 5 :=
  witness_4_1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_5_1 : wordRange 5 1 5 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_5_5 : wordRange 5 5 6 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_5 : wordRange 5 1 6 :=
  (merge_words witness_5_1 witness_5_5)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_6_1 : wordRange 6 1 5 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_6_5 : wordRange 6 5 7 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_6 : wordRange 6 1 7 :=
  (merge_words witness_6_1 witness_6_5)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_7_1 : wordRange 7 1 5 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_7_5 : wordRange 7 5 8 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_7 : wordRange 7 1 8 :=
  (merge_words witness_7_1 witness_7_5)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_8_1 : wordRange 8 1 5 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_8_5 : wordRange 8 5 9 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_8 : wordRange 8 1 9 :=
  (merge_words witness_8_1 witness_8_5)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_9_1 : wordRange 9 1 5 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_9_5 : wordRange 9 5 9 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_9_9 : wordRange 9 9 10 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_9 : wordRange 9 1 10 :=
  (merge_words witness_9_1 (merge_words witness_9_5 witness_9_9))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_10_1 : wordRange 10 1 5 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_10_5 : wordRange 10 5 9 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_10_9 : wordRange 10 9 11 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_10 : wordRange 10 1 11 :=
  (merge_words witness_10_1 (merge_words witness_10_5 witness_10_9))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_11_1 : wordRange 11 1 5 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_11_5 : wordRange 11 5 9 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_11_9 : wordRange 11 9 12 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_11 : wordRange 11 1 12 :=
  (merge_words witness_11_1 (merge_words witness_11_5 witness_11_9))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_12_1 : wordRange 12 1 5 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_12_5 : wordRange 12 5 9 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_12_9 : wordRange 12 9 13 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_12 : wordRange 12 1 13 :=
  (merge_words witness_12_1 (merge_words witness_12_5 witness_12_9))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_13_1 : wordRange 13 1 5 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_13_5 : wordRange 13 5 9 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_13_9 : wordRange 13 9 13 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_13_13 : wordRange 13 13 14 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_13 : wordRange 13 1 14 :=
  (merge_words (merge_words witness_13_1 witness_13_5) (merge_words witness_13_9 witness_13_13))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_14_1 : wordRange 14 1 5 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_14_5 : wordRange 14 5 9 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_14_9 : wordRange 14 9 13 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_14_13 : wordRange 14 13 15 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_14 : wordRange 14 1 15 :=
  (merge_words (merge_words witness_14_1 witness_14_5) (merge_words witness_14_9 witness_14_13))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_15_1 : wordRange 15 1 5 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_15_5 : wordRange 15 5 9 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_15_9 : wordRange 15 9 13 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_15_13 : wordRange 15 13 16 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_15 : wordRange 15 1 16 :=
  (merge_words (merge_words witness_15_1 witness_15_5) (merge_words witness_15_9 witness_15_13))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_16_1 : wordRange 16 1 5 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_16_5 : wordRange 16 5 9 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_16_9 : wordRange 16 9 13 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_16_13 : wordRange 16 13 17 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_16 : wordRange 16 1 17 :=
  (merge_words (merge_words witness_16_1 witness_16_5) (merge_words witness_16_9 witness_16_13))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_17_1 : wordRange 17 1 5 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_17_5 : wordRange 17 5 9 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_17_9 : wordRange 17 9 13 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_17_13 : wordRange 17 13 17 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_17_17 : wordRange 17 17 18 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_17 : wordRange 17 1 18 :=
  (merge_words (merge_words witness_17_1 witness_17_5) (merge_words witness_17_9 (merge_words witness_17_13 witness_17_17)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_18_1 : wordRange 18 1 5 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_18_5 : wordRange 18 5 9 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_18_9 : wordRange 18 9 13 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_18_13 : wordRange 18 13 17 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_18_17 : wordRange 18 17 19 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_18 : wordRange 18 1 19 :=
  (merge_words (merge_words witness_18_1 witness_18_5) (merge_words witness_18_9 (merge_words witness_18_13 witness_18_17)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_19_1 : wordRange 19 1 5 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_19_5 : wordRange 19 5 9 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_19_9 : wordRange 19 9 13 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_19_13 : wordRange 19 13 17 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_19_17 : wordRange 19 17 20 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_19 : wordRange 19 1 20 :=
  (merge_words (merge_words witness_19_1 witness_19_5) (merge_words witness_19_9 (merge_words witness_19_13 witness_19_17)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_20_1 : wordRange 20 1 5 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_20_5 : wordRange 20 5 9 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_20_9 : wordRange 20 9 13 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_20_13 : wordRange 20 13 17 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_20_17 : wordRange 20 17 21 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_20 : wordRange 20 1 21 :=
  (merge_words (merge_words witness_20_1 witness_20_5) (merge_words witness_20_9 (merge_words witness_20_13 witness_20_17)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_21_1 : wordRange 21 1 5 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_21_5 : wordRange 21 5 9 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_21_9 : wordRange 21 9 13 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_21_13 : wordRange 21 13 17 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_21_17 : wordRange 21 17 21 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_21_21 : wordRange 21 21 22 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_21 : wordRange 21 1 22 :=
  (merge_words (merge_words witness_21_1 (merge_words witness_21_5 witness_21_9)) (merge_words witness_21_13 (merge_words witness_21_17 witness_21_21)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_22_1 : wordRange 22 1 5 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_22_5 : wordRange 22 5 9 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_22_9 : wordRange 22 9 13 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_22_13 : wordRange 22 13 17 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_22_17 : wordRange 22 17 21 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_22_21 : wordRange 22 21 23 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_22 : wordRange 22 1 23 :=
  (merge_words (merge_words witness_22_1 (merge_words witness_22_5 witness_22_9)) (merge_words witness_22_13 (merge_words witness_22_17 witness_22_21)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_23_1 : wordRange 23 1 15 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_23_15 : wordRange 23 15 19 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_23_19 : wordRange 23 19 24 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_23 : wordRange 23 1 24 :=
  (merge_words witness_23_1 (merge_words witness_23_15 witness_23_19))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_24_1 : wordRange 24 1 16 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_24_16 : wordRange 24 16 20 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_24_20 : wordRange 24 20 25 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_24 : wordRange 24 1 25 :=
  (merge_words witness_24_1 (merge_words witness_24_16 witness_24_20))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_25_1 : wordRange 25 1 17 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_25_17 : wordRange 25 17 21 :=
  checked_words (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_25_21 : wordRange 25 21 26 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_25 : wordRange 25 1 26 :=
  (merge_words witness_25_1 (merge_words witness_25_17 witness_25_21))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_26_1 : wordRange 26 1 27 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_26 : wordRange 26 1 27 :=
  witness_26_1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_27_1 : wordRange 27 1 28 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_27 : wordRange 27 1 28 :=
  witness_27_1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_28_1 : wordRange 28 1 29 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_28 : wordRange 28 1 29 :=
  witness_28_1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_29_1 : wordRange 29 1 30 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_29 : wordRange 29 1 30 :=
  witness_29_1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_30_1 : wordRange 30 1 31 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_30 : wordRange 30 1 31 :=
  witness_30_1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_31_1 : wordRange 31 1 32 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_31 : wordRange 31 1 32 :=
  witness_31_1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_32_1 : wordRange 32 1 33 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_32 : wordRange 32 1 33 :=
  witness_32_1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_33_1 : wordRange 33 1 34 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_33 : wordRange 33 1 34 :=
  witness_33_1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_34_1 : wordRange 34 1 35 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_34 : wordRange 34 1 35 :=
  witness_34_1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_35_1 : wordRange 35 1 36 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_35 : wordRange 35 1 36 :=
  witness_35_1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_36_1 : wordRange 36 1 37 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_36 : wordRange 36 1 37 :=
  witness_36_1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_37_1 : wordRange 37 1 38 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_37 : wordRange 37 1 38 :=
  witness_37_1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_38_1 : wordRange 38 1 39 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_38 : wordRange 38 1 39 :=
  witness_38_1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_39_1 : wordRange 39 1 40 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_39 : wordRange 39 1 40 :=
  witness_39_1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_40_1 : wordRange 40 1 41 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_40 : wordRange 40 1 41 :=
  witness_40_1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_41_1 : wordRange 41 1 42 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_41 : wordRange 41 1 42 :=
  witness_41_1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_42_1 : wordRange 42 1 43 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_42 : wordRange 42 1 43 :=
  witness_42_1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_43_1 : wordRange 43 1 44 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_43 : wordRange 43 1 44 :=
  witness_43_1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_44_1 : wordRange 44 1 45 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_44 : wordRange 44 1 45 :=
  witness_44_1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_45_1 : wordRange 45 1 46 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_45 : wordRange 45 1 46 :=
  witness_45_1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem witness_46_1 : wordRange 46 1 47 :=
  checked_words (by decide) (by decide +kernel)

private theorem allWords_46 : wordRange 46 1 47 :=
  witness_46_1

theorem alternative_lookup {K j : ℕ} (pos : 0<K) (lo : 0<j) (hi : j≤K) (flag : alternative K j=true) : fastCheck K j=true := by
  by_cases h : 46<K
  · rw [alt_off h] at flag
    contradiction
  have hK : K≤46 := by omega
  interval_cases K
  · exact allWords_1 j lo (by omega) flag
  · exact allWords_2 j lo (by omega) flag
  · exact allWords_3 j lo (by omega) flag
  · exact allWords_4 j lo (by omega) flag
  · exact allWords_5 j lo (by omega) flag
  · exact allWords_6 j lo (by omega) flag
  · exact allWords_7 j lo (by omega) flag
  · exact allWords_8 j lo (by omega) flag
  · exact allWords_9 j lo (by omega) flag
  · exact allWords_10 j lo (by omega) flag
  · exact allWords_11 j lo (by omega) flag
  · exact allWords_12 j lo (by omega) flag
  · exact allWords_13 j lo (by omega) flag
  · exact allWords_14 j lo (by omega) flag
  · exact allWords_15 j lo (by omega) flag
  · exact allWords_16 j lo (by omega) flag
  · exact allWords_17 j lo (by omega) flag
  · exact allWords_18 j lo (by omega) flag
  · exact allWords_19 j lo (by omega) flag
  · exact allWords_20 j lo (by omega) flag
  · exact allWords_21 j lo (by omega) flag
  · exact allWords_22 j lo (by omega) flag
  · exact allWords_23 j lo (by omega) flag
  · exact allWords_24 j lo (by omega) flag
  · exact allWords_25 j lo (by omega) flag
  · exact allWords_26 j lo (by omega) flag
  · exact allWords_27 j lo (by omega) flag
  · exact allWords_28 j lo (by omega) flag
  · exact allWords_29 j lo (by omega) flag
  · exact allWords_30 j lo (by omega) flag
  · exact allWords_31 j lo (by omega) flag
  · exact allWords_32 j lo (by omega) flag
  · exact allWords_33 j lo (by omega) flag
  · exact allWords_34 j lo (by omega) flag
  · exact allWords_35 j lo (by omega) flag
  · exact allWords_36 j lo (by omega) flag
  · exact allWords_37 j lo (by omega) flag
  · exact allWords_38 j lo (by omega) flag
  · exact allWords_39 j lo (by omega) flag
  · exact allWords_40 j lo (by omega) flag
  · exact allWords_41 j lo (by omega) flag
  · exact allWords_42 j lo (by omega) flag
  · exact allWords_43 j lo (by omega) flag
  · exact allWords_44 j lo (by omega) flag
  · exact allWords_45 j lo (by omega) flag
  · exact allWords_46 j lo (by omega) flag

end OMA.QuotaConstruction
namespace OMA.QuotaConstruction

def spanTest (K a b mode : ℕ) : Bool :=
  match mode with
  | 0 => decide (1<K ∧ K<a ∧ a≤b) && intervalCheck (columnCheck K) a (b-a)
  | 1 =>
    let q:=(b-1)/K
    decide (1<K ∧ K<a ∧ b≤(q+1)*K) && wideTest K a q
  | _ =>
    let m:=a/K
    let M:=(b+K-1)/K
    decide (1<K ∧ K<a ∧ m*K≤a ∧ b≤M*K) &&
      intervalCheck (fun q => wideTest K (q*K) q) m (M-m)

theorem tested_span (K a b mode : ℕ) (h : spanTest K a b mode=true) : series K a b := by
  cases mode with
  | zero => exact checkedSpan h
  | succ mode =>
    cases mode with
    | zero => exact easySpan _ h
    | succ mode => exact fullSpan _ _ h

def certifiedPath (K : ℕ) : ℕ→List (ℕ×ℕ)→Bool
  | _, [] => true
  | a, (b,mode)::xs => spanTest K a b mode && certifiedPath K b xs

def pathEnd : ℕ→List (ℕ×ℕ)→ℕ
  | a, [] => a
  | _, (b,_)::xs => pathEnd b xs

theorem path_sound (K a : ℕ) (xs : List (ℕ×ℕ)) (h : certifiedPath K a xs=true) :
    series K a (pathEnd a xs) := by
  induction xs generalizing a with
  | nil => intro d l r; change d<a at r; omega
  | cons z xs ih =>
    rcases z with ⟨b,mode⟩
    simp only [certifiedPath,Bool.and_eq_true] at h
    obtain ⟨l,r⟩ := h
    exact merge_series (tested_span K a b mode l) (ih b r)

end OMA.QuotaConstruction

namespace OMA.QuotaConstruction

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_23 : series 23 24 276 :=
  path_sound 23 24 [(46,0),(54,0),(64,0),(69,0),(75,0),(87,0),(92,0),(115,0),(138,0),(161,0),(184,0),(207,0),(230,0),(253,0),(276,0)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_24 : series 24 25 300 :=
  path_sound 24 25 [(48,0),(56,0),(66,0),(72,0),(78,0),(87,0),(96,0),(120,0),(144,0),(168,0),(192,0),(216,0),(240,0),(264,0),(288,0),(300,0)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_25 : series 25 26 325 :=
  path_sound 25 26 [(50,0),(58,0),(74,0),(75,0),(82,0),(96,0),(100,0),(125,0),(150,0),(175,0),(200,0),(225,0),(250,0),(275,0),(300,0),(325,0)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_26 : series 26 27 351 :=
  path_sound 26 27 [(52,0),(56,0),(62,0),(68,0),(78,0),(82,0),(87,0),(96,0),(104,0),(130,0),(156,0),(182,0),(208,0),(234,0),(260,0),(286,0),(312,0),(338,0),(345,0),(351,0)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_27 : series 27 28 378 :=
  path_sound 27 28 [(54,0),(56,0),(60,0),(64,0),(68,0),(80,0),(81,0),(84,0),(87,0),(90,0),(96,0),(102,0),(108,0),(120,0),(135,0),(162,0),(189,0),(216,0),(243,0),(270,0),(297,0),(324,0),(351,0),(370,0),(378,0)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_28 : series 28 29 406 :=
  path_sound 28 29 [(56,0),(58,0),(62,0),(66,0),(70,0),(82,0),(84,0),(87,0),(90,0),(96,0),(102,0),(112,0),(120,0),(140,0),(168,0),(196,0),(224,0),(252,0),(280,0),(308,0),(336,0),(363,0),(364,1),(392,0),(398,0),(406,0)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_29 : series 29 30 435 :=
  path_sound 29 30 [(58,0),(60,0),(64,0),(68,0),(72,0),(87,0),(90,0),(93,0),(99,0),(105,0),(116,0),(145,0),(174,0),(203,0),(231,0),(232,1),(259,0),(261,1),(288,0),(290,1),(317,0),(319,1),(345,0),(348,1),(374,0),(377,1),(403,0),(406,1),(425,0),(432,0),(435,1)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_30 : series 30 31 465 :=
  path_sound 30 31 [(60,0),(62,0),(66,0),(70,0),(74,0),(90,0),(93,0),(96,0),(102,0),(108,0),(120,0),(150,0),(180,0),(208,0),(210,1),(238,0),(240,1),(266,0),(270,1),(296,0),(300,1),(326,0),(330,1),(356,0),(360,1),(385,0),(390,1),(416,0),(420,1),(444,0),(450,1),(455,0),(465,0)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_31 : series 31 32 496 :=
  path_sound 31 32 [(62,0),(64,0),(68,0),(72,0),(76,0),(93,0),(96,0),(99,0),(105,0),(114,0),(124,0),(155,0),(186,0),(215,0),(217,1),(245,0),(248,1),(275,0),(279,1),(305,0),(310,1),(336,0),(341,1),(366,0),(372,1),(396,0),(403,1),(427,0),(434,1),(456,0),(465,1),(485,0),(488,0),(496,1)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_32 : series 32 33 528 :=
  path_sound 32 33 [(64,0),(66,0),(70,0),(74,0),(78,0),(96,0),(99,0),(102,0),(108,0),(114,0),(128,0),(160,0),(192,0),(220,0),(224,1),(252,0),(256,1),(282,0),(288,1),(314,0),(320,1),(344,0),(352,1),(376,0),(384,1),(407,0),(416,1),(440,0),(448,1),(468,0),(480,1),(502,0),(512,1),(517,0),(528,0)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_33 : series 33 34 561 :=
  path_sound 33 34 [(66,0),(68,0),(72,0),(76,0),(99,0),(102,0),(108,0),(114,0),(132,0),(165,0),(198,0),(225,0),(231,1),(258,0),(264,1),(289,0),(297,1),(322,0),(330,1),(353,0),(363,1),(385,0),(396,1),(418,0),(429,1),(450,0),(462,1),(481,0),(495,1),(515,0),(528,1),(546,0),(561,1)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_34 : series 34 35 595 :=
  path_sound 34 35 [(68,0),(72,0),(76,0),(80,0),(102,0),(105,0),(111,0),(117,0),(136,0),(170,0),(203,0),(204,1),(232,0),(238,1),(264,0),(272,1),(296,0),(306,1),(330,0),(340,1),(362,0),(374,1),(396,0),(408,1),(429,0),(442,1),(462,0),(476,1),(494,0),(510,1),(528,0),(544,1),(560,0),(578,1),(582,0),(589,0),(594,0),(595,1)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_35 : series 35 36 630 :=
  path_sound 35 36 [(70,0),(72,0),(76,0),(80,0),(105,0),(108,0),(114,0),(120,0),(140,0),(175,0),(210,0),(237,0),(245,1),(271,0),(280,1),(305,0),(315,1),(339,0),(350,1),(371,0),(385,1),(407,0),(420,1),(440,0),(455,1),(473,0),(490,1),(506,0),(525,1),(540,0),(560,1),(575,0),(595,1),(610,0),(630,1)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_36 : series 36 37 666 :=
  path_sound 36 37 [(72,0),(76,0),(80,0),(84,0),(108,0),(111,0),(117,0),(123,0),(144,0),(180,0),(213,0),(216,1),(244,0),(252,1),(278,0),(288,1),(312,0),(324,1),(348,0),(360,1),(380,0),(396,1),(416,0),(432,1),(450,0),(468,1),(486,0),(504,1),(520,0),(540,1),(555,0),(576,1),(588,0),(612,1),(624,0),(648,1),(652,0),(658,0),(660,0),(666,1)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_37 : series 37 38 703 :=
  path_sound 37 38 [(74,0),(76,0),(78,0),(80,0),(82,0),(84,0),(111,0),(112,0),(114,0),(117,0),(120,0),(123,0),(126,0),(132,0),(148,0),(185,0),(220,0),(222,1),(249,0),(259,1),(285,0),(296,1),(320,0),(333,1),(355,0),(370,1),(390,0),(407,1),(427,0),(444,1),(461,0),(481,1),(497,0),(518,1),(532,0),(555,1),(569,0),(592,1),(603,0),(629,1),(639,0),(666,1),(675,0),(703,1)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_38 : series 38 39 741 :=
  path_sound 38 39 [(76,0),(78,0),(80,0),(82,0),(84,0),(86,0),(114,0),(117,0),(120,0),(123,0),(126,0),(129,0),(132,0),(152,0),(190,0),(224,0),(228,1),(255,0),(266,1),(292,0),(304,1),(328,0),(342,1),(364,0),(380,1),(400,0),(418,1),(438,0),(456,1),(472,0),(494,1),(510,0),(532,1),(546,0),(570,1),(583,0),(608,1),(616,0),(646,1),(656,0),(684,1),(690,0),(722,1),(726,0),(728,0),(741,1)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_39 : series 39 40 780 :=
  path_sound 39 40 [(78,0),(80,0),(82,0),(84,0),(86,0),(88,0),(117,0),(120,0),(123,0),(126,0),(129,0),(132,0),(138,0),(156,0),(195,0),(231,0),(234,1),(260,0),(273,1),(299,0),(312,1),(335,0),(351,1),(372,0),(390,1),(408,0),(429,1),(448,0),(468,1),(483,0),(507,1),(520,0),(546,1),(559,0),(585,1),(595,0),(624,1),(631,0),(663,1),(671,0),(702,1),(705,0),(741,1),(743,0),(780,1)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_40 : series 40 41 820 :=
  path_sound 40 41 [(80,0),(82,0),(84,0),(86,0),(88,0),(90,0),(120,0),(123,0),(126,0),(129,0),(132,0),(138,0),(160,0),(200,0),(235,0),(240,1),(266,0),(280,1),(305,0),(320,1),(342,0),(360,1),(380,0),(400,1),(418,0),(440,1),(456,0),(480,1),(494,0),(520,1),(532,0),(560,1),(570,0),(600,1),(610,0),(640,1),(648,0),(680,1),(684,0),(720,1),(820,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_41 : series 41 42 861 :=
  path_sound 41 42 [(82,0),(84,0),(86,0),(88,0),(90,0),(123,0),(126,0),(129,0),(132,0),(135,0),(138,0),(144,0),(164,0),(205,0),(241,0),(246,1),(272,0),(287,1),(312,0),(328,1),(350,0),(369,1),(390,0),(410,1),(427,0),(451,1),(468,0),(492,1),(504,0),(533,1),(545,0),(574,1),(583,0),(615,1),(623,0),(656,1),(660,0),(697,1),(700,0),(738,1),(861,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_42 : series 42 43 903 :=
  path_sound 42 43 [(84,0),(86,0),(88,0),(90,0),(92,0),(126,0),(129,0),(132,0),(135,0),(138,0),(144,0),(168,0),(210,0),(245,0),(252,1),(278,0),(294,1),(318,0),(336,1),(357,0),(378,1),(398,0),(420,1),(436,0),(462,1),(477,0),(504,1),(516,0),(546,1),(558,0),(588,1),(595,0),(630,1),(636,0),(672,1),(675,0),(714,1),(715,0),(756,1),(903,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_43 : series 43 44 946 :=
  path_sound 43 44 [(86,0),(88,0),(90,0),(92,0),(94,0),(129,0),(132,0),(135,0),(138,0),(141,0),(144,0),(150,0),(172,0),(215,0),(252,0),(258,1),(284,0),(301,1),(325,0),(344,1),(365,0),(387,1),(406,0),(430,1),(445,0),(473,1),(487,0),(516,1),(528,0),(559,1),(568,0),(602,1),(609,0),(645,1),(649,0),(688,1),(689,0),(731,1),(946,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_44 : series 44 45 990 :=
  path_sound 44 45 [(88,0),(90,0),(92,0),(94,0),(96,0),(132,0),(135,0),(138,0),(141,0),(144,0),(150,0),(176,0),(220,0),(256,0),(264,1),(290,0),(308,1),(332,0),(352,1),(372,0),(396,1),(414,0),(440,1),(455,0),(484,1),(497,0),(528,1),(539,0),(572,1),(580,0),(616,1),(621,0),(660,1),(662,0),(704,1),(990,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_45 : series 45 46 1035 :=
  path_sound 45 46 [(90,0),(92,0),(94,0),(96,0),(135,0),(138,0),(141,0),(144,0),(147,0),(150,0),(156,0),(180,0),(225,0),(263,0),(270,1),(295,0),(315,1),(339,0),(360,1),(379,0),(405,1),(423,0),(450,1),(463,0),(495,1),(507,0),(540,1),(549,0),(585,1),(592,0),(630,1),(633,0),(675,1),(1035,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_46 : series 46 47 1081 :=
  path_sound 46 47 [(92,0),(94,0),(96,0),(98,0),(138,0),(141,0),(144,0),(147,0),(150,0),(156,0),(184,0),(230,0),(267,0),(276,1),(300,0),(322,1),(345,0),(368,1),(386,0),(414,1),(432,0),(460,1),(472,0),(506,1),(518,0),(552,1),(560,0),(598,1),(603,0),(644,1),(648,0),(690,1),(1081,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_47 : series 47 48 1128 :=
  path_sound 47 48 [(94,0),(96,0),(98,0),(100,0),(141,0),(144,0),(147,0),(150,0),(156,0),(162,0),(188,0),(235,0),(273,0),(282,1),(307,0),(329,1),(352,0),(376,1),(395,0),(423,1),(440,0),(470,1),(481,0),(517,1),(528,0),(564,1),(570,0),(611,1),(616,0),(658,1),(659,0),(705,1),(1128,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_48 : series 48 49 1176 :=
  path_sound 48 49 [(96,0),(98,0),(100,0),(102,0),(144,0),(147,0),(150,0),(153,0),(156,0),(162,0),(192,0),(240,0),(277,0),(288,1),(312,0),(336,1),(360,0),(384,1),(402,0),(432,1),(448,0),(480,1),(490,0),(528,1),(539,0),(576,1),(582,0),(624,1),(627,0),(672,1),(1176,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_49 : series 49 50 1225 :=
  path_sound 49 50 [(98,0),(100,0),(102,0),(147,0),(150,0),(153,0),(156,0),(162,0),(168,0),(196,0),(245,0),(284,0),(294,1),(319,0),(343,1),(365,0),(392,1),(409,0),(441,1),(456,0),(490,1),(500,0),(539,1),(549,0),(588,1),(593,0),(637,1),(639,0),(686,1),(1225,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_50 : series 50 51 1275 :=
  path_sound 50 51 [(100,0),(102,0),(104,0),(150,0),(153,0),(156,0),(159,0),(162,0),(168,0),(200,0),(250,0),(288,0),(300,1),(324,0),(350,1),(372,0),(400,1),(416,0),(450,1),(465,0),(500,1),(510,0),(550,1),(558,0),(600,1),(603,0),(650,1),(1275,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_51 : series 51 52 1326 :=
  path_sound 51 52 [(102,0),(104,0),(106,0),(153,0),(156,0),(159,0),(162,0),(168,0),(174,0),(204,0),(255,0),(295,0),(306,1),(330,0),(357,1),(379,0),(408,1),(425,0),(459,1),(474,0),(510,1),(520,0),(561,1),(568,0),(612,1),(615,0),(663,1),(1326,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_52 : series 52 53 1378 :=
  path_sound 52 53 [(104,0),(106,0),(108,0),(156,0),(159,0),(162,0),(165,0),(168,0),(174,0),(208,0),(260,0),(299,0),(312,1),(336,0),(364,1),(385,0),(416,1),(432,0),(468,1),(482,0),(520,1),(528,0),(572,1),(578,0),(624,1),(1378,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_53 : series 53 54 1431 :=
  path_sound 53 54 [(106,0),(108,0),(159,0),(162,0),(165,0),(168,0),(174,0),(180,0),(212,0),(265,0),(305,0),(318,1),(342,0),(371,1),(392,0),(424,1),(440,0),(477,1),(490,0),(530,1),(539,0),(583,1),(588,0),(636,1),(637,0),(689,1),(1431,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_54 : series 54 55 1485 :=
  path_sound 54 55 [(108,0),(110,0),(162,0),(165,0),(168,0),(171,0),(174,0),(180,0),(216,0),(270,0),(309,0),(324,1),(348,0),(378,1),(400,0),(432,1),(448,0),(486,1),(498,0),(540,1),(546,0),(594,1),(600,0),(648,1),(1485,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_55 : series 55 56 1540 :=
  path_sound 55 56 [(110,0),(112,0),(165,0),(168,0),(171,0),(174,0),(180,0),(186,0),(220,0),(275,0),(316,0),(330,1),(354,0),(385,1),(406,0),(440,1),(455,0),(495,1),(507,0),(550,1),(557,0),(605,1),(609,0),(660,1),(1540,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_56 : series 56 57 1596 :=
  path_sound 56 57 [(112,0),(114,0),(168,0),(171,0),(174,0),(180,0),(186,0),(224,0),(280,0),(320,0),(336,1),(360,0),(392,1),(413,0),(448,1),(462,0),(504,1),(516,0),(560,1),(566,0),(616,1),(618,0),(672,1),(1596,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_57 : series 57 58 1653 :=
  path_sound 57 58 [(114,0),(171,0),(174,0),(177,0),(180,0),(186,0),(192,0),(228,0),(285,0),(327,0),(342,1),(365,0),(399,1),(420,0),(456,1),(469,0),(513,1),(525,0),(570,1),(575,0),(627,1),(630,0),(684,1),(1653,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_58 : series 58 59 1711 :=
  path_sound 58 59 [(116,0),(174,0),(177,0),(180,0),(186,0),(192,0),(232,0),(290,0),(330,0),(348,1),(372,0),(406,1),(426,0),(464,1),(476,0),(522,1),(532,0),(580,1),(584,0),(638,1),(639,0),(696,1),(1711,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_59 : series 59 60 1770 :=
  path_sound 59 60 [(118,0),(177,0),(180,0),(183,0),(186,0),(192,0),(198,0),(236,0),(295,0),(337,0),(354,1),(377,0),(413,1),(433,0),(472,1),(485,0),(531,1),(540,0),(590,1),(594,0),(649,1),(1770,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_60 : series 60 61 1830 :=
  path_sound 60 61 [(120,0),(180,0),(183,0),(186,0),(192,0),(198,0),(240,0),(300,0),(341,0),(360,1),(384,0),(420,1),(440,0),(480,1),(492,0),(540,1),(550,0),(600,1),(602,0),(660,1),(1830,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_61 : series 61 62 1891 :=
  path_sound 61 62 [(122,0),(183,0),(186,0),(189,0),(192,0),(198,0),(204,0),(244,0),(305,0),(348,0),(366,1),(389,0),(427,1),(447,0),(488,1),(499,0),(549,1),(558,0),(610,1),(612,0),(671,1),(1891,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_62 : series 62 63 1953 :=
  path_sound 62 63 [(124,0),(186,0),(189,0),(192,0),(198,0),(204,0),(248,0),(310,0),(352,0),(372,1),(395,0),(434,1),(454,0),(496,1),(506,0),(558,1),(567,0),(620,1),(621,0),(682,1),(1953,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_63 : series 63 64 2016 :=
  path_sound 63 64 [(126,0),(189,0),(192,0),(198,0),(204,0),(210,0),(252,0),(315,0),(359,0),(378,1),(400,0),(441,1),(460,0),(504,1),(515,0),(567,1),(575,0),(630,1),(2016,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_64 : series 64 65 2080 :=
  path_sound 64 65 [(128,0),(192,0),(195,0),(198,0),(204,0),(210,0),(256,0),(320,0),(363,0),(384,1),(406,0),(448,1),(468,0),(512,1),(522,0),(576,1),(584,0),(640,1),(2080,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_65 : series 65 66 2145 :=
  path_sound 65 66 [(130,0),(195,0),(198,0),(204,0),(210,0),(216,0),(260,0),(325,0),(369,0),(390,1),(412,0),(455,1),(474,0),(520,1),(529,0),(585,1),(592,0),(650,1),(2145,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_66 : series 66 67 2211 :=
  path_sound 66 67 [(132,0),(198,0),(201,0),(204,0),(210,0),(216,0),(264,0),(330,0),(373,0),(396,1),(418,0),(462,1),(480,0),(528,1),(536,0),(594,1),(600,0),(660,1),(2211,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_67 : series 67 68 2278 :=
  path_sound 67 68 [(134,0),(201,0),(204,0),(210,0),(216,0),(222,0),(268,0),(335,0),(380,0),(402,1),(424,0),(469,1),(487,0),(536,1),(545,0),(603,1),(609,0),(670,1),(2278,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_68 : series 68 69 2346 :=
  path_sound 68 69 [(136,0),(204,0),(207,0),(210,0),(216,0),(222,0),(272,0),(340,0),(384,0),(408,1),(430,0),(476,1),(494,0),(544,1),(552,0),(612,1),(616,0),(680,1),(2346,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_69 : series 69 70 2415 :=
  path_sound 69 70 [(138,0),(207,0),(210,0),(216,0),(222,0),(228,0),(276,0),(345,0),(390,0),(414,1),(435,0),(483,1),(500,0),(552,1),(560,0),(621,1),(625,0),(690,1),(2415,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_70 : series 70 71 2485 :=
  path_sound 70 71 [(140,0),(210,0),(213,0),(216,0),(222,0),(228,0),(280,0),(350,0),(395,0),(420,1),(440,0),(490,1),(508,0),(560,1),(568,0),(630,1),(634,0),(700,1),(2485,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_71 : series 71 72 2556 :=
  path_sound 71 72 [(142,0),(143,0),(213,0),(214,0),(216,0),(217,0),(222,0),(223,0),(228,0),(229,0),(234,0),(235,0),(284,0),(355,0),(401,0),(426,1),(447,0),(497,1),(515,0),(568,1),(575,0),(639,1),(642,0),(710,1),(2556,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_72 : series 72 73 2628 :=
  path_sound 72 73 [(144,0),(145,0),(216,0),(217,0),(222,0),(223,0),(228,0),(229,0),(234,0),(235,0),(288,0),(360,0),(405,0),(432,1),(452,0),(504,1),(520,0),(576,1),(582,0),(648,1),(650,0),(720,1),(2628,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_73 : series 73 74 2701 :=
  path_sound 73 74 [(146,0),(147,0),(219,0),(220,0),(222,0),(223,0),(228,0),(229,0),(234,0),(235,0),(240,0),(241,0),(292,0),(365,0),(412,0),(438,1),(459,0),(511,1),(528,0),(584,1),(590,0),(657,1),(659,0),(730,1),(2701,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_74 : series 74 75 2775 :=
  path_sound 74 75 [(148,0),(149,0),(222,0),(223,0),(228,0),(229,0),(234,0),(235,0),(240,0),(241,0),(296,0),(370,0),(416,0),(444,1),(464,0),(518,1),(534,0),(592,1),(598,0),(666,1),(2775,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_75 : series 75 76 2850 :=
  path_sound 75 76 [(150,0),(151,0),(225,0),(226,0),(228,0),(229,0),(234,0),(235,0),(240,0),(241,0),(246,0),(247,0),(300,0),(375,0),(423,0),(450,1),(470,0),(525,1),(540,0),(600,1),(605,0),(675,1),(2850,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_76 : series 76 77 2926 :=
  path_sound 76 77 [(152,0),(153,0),(228,0),(229,0),(234,0),(235,0),(240,0),(241,0),(246,0),(247,0),(304,0),(380,0),(426,0),(456,1),(476,0),(532,1),(548,0),(608,1),(612,0),(684,1),(2926,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_77 : series 77 78 3003 :=
  path_sound 77 78 [(154,0),(155,0),(231,0),(232,0),(234,0),(235,0),(240,0),(241,0),(246,0),(247,0),(252,0),(253,0),(308,0),(385,0),(433,0),(462,1),(481,0),(539,1),(555,0),(616,1),(620,0),(693,1),(3003,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_78 : series 78 79 3081 :=
  path_sound 78 79 [(156,0),(157,0),(234,0),(235,0),(240,0),(241,0),(246,0),(247,0),(252,0),(253,0),(312,0),(389,0),(390,1),(437,0),(468,1),(488,0),(546,1),(560,0),(624,1),(628,0),(702,1),(3081,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_79 : series 79 80 3160 :=
  path_sound 79 80 [(158,0),(159,0),(237,0),(240,0),(241,0),(246,0),(247,0),(252,0),(253,0),(258,0),(259,0),(316,0),(395,0),(444,0),(474,1),(493,0),(553,1),(568,0),(632,1),(636,0),(711,1),(3160,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_80 : series 80 81 3200 :=
  path_sound 80 81 [(160,0),(161,0),(240,0),(241,0),(246,0),(247,0),(252,0),(253,0),(258,0),(259,0),(320,0),(399,0),(400,1),(448,0),(480,1),(500,0),(560,1),(575,0),(640,1),(644,0),(720,1),(3200,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_81 : series 81 82 3240 :=
  path_sound 81 82 [(162,0),(163,0),(243,0),(246,0),(247,0),(252,0),(253,0),(258,0),(259,0),(264,0),(265,0),(324,0),(405,0),(455,0),(486,1),(505,0),(567,1),(581,0),(648,1),(651,0),(729,1),(3240,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_82 : series 82 83 3280 :=
  path_sound 82 83 [(164,0),(165,0),(246,0),(247,0),(252,0),(253,0),(258,0),(259,0),(264,0),(265,0),(328,0),(408,0),(410,1),(459,0),(492,1),(510,0),(574,1),(588,0),(656,1),(658,0),(738,1),(3280,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_83 : series 83 84 3320 :=
  path_sound 83 84 [(166,0),(167,0),(249,0),(252,0),(253,0),(258,0),(259,0),(264,0),(265,0),(270,0),(271,0),(332,0),(414,0),(415,1),(465,0),(498,1),(516,0),(581,1),(595,0),(664,1),(665,0),(747,1),(3320,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_84 : series 84 85 3360 :=
  path_sound 84 85 [(168,0),(169,0),(252,0),(253,0),(258,0),(259,0),(264,0),(265,0),(270,0),(271,0),(336,0),(417,0),(420,1),(469,0),(504,1),(522,0),(588,1),(602,0),(672,1),(3360,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_85 : series 85 86 3400 :=
  path_sound 85 86 [(170,0),(171,0),(255,0),(258,0),(259,0),(264,0),(265,0),(270,0),(271,0),(276,0),(277,0),(340,0),(424,0),(425,1),(476,0),(510,1),(528,0),(595,1),(609,0),(680,1),(3400,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_86 : series 86 87 3440 :=
  path_sound 86 87 [(172,0),(173,0),(258,0),(259,0),(264,0),(265,0),(270,0),(271,0),(276,0),(277,0),(344,0),(427,0),(430,1),(480,0),(516,1),(534,0),(602,1),(616,0),(688,1),(3440,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_87 : series 87 88 3480 :=
  path_sound 87 88 [(174,0),(175,0),(261,0),(264,0),(265,0),(270,0),(271,0),(276,0),(277,0),(282,0),(283,0),(348,0),(433,0),(435,1),(486,0),(522,1),(540,0),(609,1),(623,0),(696,1),(3480,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_88 : series 88 89 3520 :=
  path_sound 88 89 [(176,0),(177,0),(264,0),(265,0),(270,0),(271,0),(276,0),(277,0),(282,0),(283,0),(352,0),(436,0),(440,1),(490,0),(528,1),(546,0),(616,1),(630,0),(704,1),(3520,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_89 : series 89 90 3560 :=
  path_sound 89 90 [(178,0),(179,0),(267,0),(270,0),(271,0),(276,0),(277,0),(282,0),(283,0),(288,0),(289,0),(356,0),(443,0),(445,1),(497,0),(534,1),(552,0),(623,1),(636,0),(712,1),(3560,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_90 : series 90 91 3600 :=
  path_sound 90 91 [(180,0),(181,0),(270,0),(271,0),(276,0),(277,0),(282,0),(283,0),(288,0),(289,0),(360,0),(446,0),(450,1),(501,0),(540,1),(558,0),(630,1),(642,0),(720,1),(3600,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_91 : series 91 92 3640 :=
  path_sound 91 92 [(182,0),(183,0),(273,0),(276,0),(277,0),(282,0),(283,0),(288,0),(289,0),(294,0),(295,0),(364,0),(452,0),(455,1),(508,0),(546,1),(564,0),(637,1),(649,0),(728,1),(3640,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_92 : series 92 93 3680 :=
  path_sound 92 93 [(184,0),(185,0),(276,0),(277,0),(282,0),(283,0),(288,0),(289,0),(294,0),(295,0),(368,0),(456,0),(460,1),(512,0),(552,1),(570,0),(644,1),(656,0),(736,1),(3680,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_93 : series 93 94 3720 :=
  path_sound 93 94 [(186,0),(187,0),(279,0),(282,0),(283,0),(288,0),(289,0),(294,0),(295,0),(300,0),(301,0),(372,0),(462,0),(465,1),(519,0),(558,1),(575,0),(651,1),(663,0),(744,1),(3720,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_94 : series 94 95 3760 :=
  path_sound 94 95 [(188,0),(189,0),(282,0),(283,0),(288,0),(289,0),(294,0),(295,0),(300,0),(301,0),(376,0),(465,0),(470,1),(522,0),(564,1),(580,0),(658,1),(670,0),(752,1),(3760,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_95 : series 95 96 3800 :=
  path_sound 95 96 [(190,0),(191,0),(285,0),(288,0),(289,0),(294,0),(295,0),(300,0),(301,0),(306,0),(307,0),(380,0),(471,0),(475,1),(529,0),(570,1),(587,0),(665,1),(676,0),(760,1),(3800,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_96 : series 96 97 3840 :=
  path_sound 96 97 [(192,0),(193,0),(288,0),(289,0),(294,0),(295,0),(300,0),(301,0),(306,0),(307,0),(384,0),(474,0),(480,1),(533,0),(576,1),(592,0),(672,1),(684,0),(768,1),(3840,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_97 : series 97 98 3880 :=
  path_sound 97 98 [(194,0),(195,0),(291,0),(294,0),(295,0),(300,0),(301,0),(306,0),(307,0),(312,0),(313,0),(388,0),(480,0),(485,1),(540,0),(582,1),(599,0),(679,1),(690,0),(776,1),(3880,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_98 : series 98 99 3920 :=
  path_sound 98 99 [(195,0),(196,0),(197,0),(293,0),(294,0),(295,0),(300,0),(301,0),(306,0),(307,0),(312,0),(313,0),(392,0),(484,0),(490,1),(544,0),(588,1),(604,0),(686,1),(696,0),(784,1),(3920,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_99 : series 99 100 3960 :=
  path_sound 99 100 [(196,0),(198,0),(199,0),(295,0),(297,0),(300,0),(301,0),(306,0),(307,0),(312,0),(313,0),(318,0),(319,0),(396,0),(490,0),(495,1),(550,0),(594,1),(610,0),(693,1),(703,0),(792,1),(3960,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_100 : series 100 101 4000 :=
  path_sound 100 101 [(197,0),(200,0),(201,0),(297,0),(300,0),(301,0),(306,0),(307,0),(312,0),(313,0),(318,0),(319,0),(400,0),(493,0),(500,1),(555,0),(600,1),(616,0),(700,1),(710,0),(800,1),(4000,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_101 : series 101 102 4040 :=
  path_sound 101 102 [(198,0),(202,0),(203,0),(299,0),(303,0),(306,0),(307,0),(312,0),(313,0),(318,0),(319,0),(324,0),(325,0),(404,0),(500,0),(505,1),(561,0),(606,1),(622,0),(707,1),(716,0),(808,1),(4040,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_102 : series 102 103 4080 :=
  path_sound 102 103 [(199,0),(204,0),(205,0),(301,0),(306,0),(307,0),(312,0),(313,0),(318,0),(319,0),(324,0),(325,0),(408,0),(503,0),(510,1),(565,0),(612,1),(628,0),(714,1),(724,0),(816,1),(4080,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_103 : series 103 104 4120 :=
  path_sound 103 104 [(200,0),(206,0),(207,0),(303,0),(309,0),(312,0),(313,0),(318,0),(319,0),(324,0),(325,0),(330,0),(331,0),(412,0),(508,0),(509,0),(515,1),(572,0),(618,1),(634,0),(721,1),(730,0),(824,1),(4120,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_104 : series 104 105 4160 :=
  path_sound 104 105 [(201,0),(208,0),(209,0),(305,0),(312,0),(313,0),(318,0),(319,0),(324,0),(325,0),(330,0),(331,0),(416,0),(512,0),(520,1),(576,0),(624,1),(640,0),(728,1),(736,0),(832,1),(4160,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_105 : series 105 106 4200 :=
  path_sound 105 106 [(202,0),(210,0),(211,0),(307,0),(315,0),(318,0),(319,0),(324,0),(325,0),(330,0),(331,0),(336,0),(337,0),(420,0),(516,0),(519,0),(525,1),(582,0),(630,1),(645,0),(735,1),(744,0),(840,1),(4200,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_106 : series 106 107 4240 :=
  path_sound 106 107 [(203,0),(212,0),(213,0),(309,0),(318,0),(319,0),(324,0),(325,0),(330,0),(331,0),(336,0),(337,0),(424,0),(520,0),(522,0),(530,1),(586,0),(636,1),(650,0),(742,1),(750,0),(848,1),(4240,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_107 : series 107 108 4280 :=
  path_sound 107 108 [(204,0),(214,0),(215,0),(311,0),(321,0),(324,0),(325,0),(330,0),(331,0),(336,0),(337,0),(342,0),(343,0),(428,0),(524,0),(528,0),(535,1),(593,0),(642,1),(657,0),(749,1),(756,0),(856,1),(4280,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_108 : series 108 109 4320 :=
  path_sound 108 109 [(205,0),(216,0),(217,0),(313,0),(324,0),(325,0),(330,0),(331,0),(336,0),(337,0),(342,0),(343,0),(432,0),(528,0),(531,0),(540,1),(597,0),(648,1),(662,0),(756,1),(764,0),(864,1),(4320,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_109 : series 109 110 4360 :=
  path_sound 109 110 [(206,0),(218,0),(219,0),(315,0),(327,0),(330,0),(331,0),(336,0),(337,0),(342,0),(343,0),(348,0),(349,0),(436,0),(532,0),(537,0),(545,1),(604,0),(654,1),(669,0),(763,1),(770,0),(872,1),(4360,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_110 : series 110 111 4400 :=
  path_sound 110 111 [(207,0),(220,0),(221,0),(317,0),(330,0),(331,0),(336,0),(337,0),(342,0),(343,0),(348,0),(349,0),(440,0),(536,0),(540,0),(550,1),(608,0),(660,1),(674,0),(770,1),(777,0),(880,1),(4400,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_111 : series 111 112 4440 :=
  path_sound 111 112 [(208,0),(222,0),(223,0),(319,0),(333,0),(336,0),(337,0),(342,0),(343,0),(348,0),(349,0),(354,0),(355,0),(444,0),(540,0),(547,0),(555,1),(615,0),(666,1),(680,0),(777,1),(784,0),(888,1),(4440,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_112 : series 112 113 4480 :=
  path_sound 112 113 [(209,0),(224,0),(225,0),(321,0),(336,0),(337,0),(342,0),(343,0),(348,0),(349,0),(354,0),(355,0),(448,0),(544,0),(550,0),(560,1),(618,0),(672,1),(685,0),(784,1),(791,0),(896,1),(4480,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_113 : series 113 114 4520 :=
  path_sound 113 114 [(210,0),(226,0),(227,0),(323,0),(339,0),(342,0),(343,0),(348,0),(349,0),(354,0),(355,0),(360,0),(361,0),(452,0),(548,0),(556,0),(565,1),(625,0),(678,1),(692,0),(791,1),(798,0),(904,1),(4520,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_114 : series 114 115 4560 :=
  path_sound 114 115 [(211,0),(228,0),(229,0),(325,0),(342,0),(343,0),(348,0),(349,0),(354,0),(355,0),(360,0),(361,0),(456,0),(552,0),(560,0),(570,1),(629,0),(684,1),(696,0),(798,1),(804,0),(912,1),(4560,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_115 : series 115 116 4600 :=
  path_sound 115 116 [(212,0),(230,0),(231,0),(327,0),(345,0),(348,0),(349,0),(354,0),(355,0),(360,0),(361,0),(366,0),(367,0),(460,0),(556,0),(566,0),(575,1),(636,0),(690,1),(704,0),(805,1),(811,0),(920,1),(4600,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_116 : series 116 117 4640 :=
  path_sound 116 117 [(213,0),(232,0),(233,0),(329,0),(348,0),(349,0),(354,0),(355,0),(360,0),(361,0),(366,0),(367,0),(463,0),(464,0),(560,0),(569,0),(580,1),(640,0),(696,1),(708,0),(812,1),(818,0),(928,1),(4640,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_117 : series 117 118 4680 :=
  path_sound 117 118 [(214,0),(234,0),(235,0),(331,0),(351,0),(354,0),(355,0),(360,0),(361,0),(366,0),(367,0),(372,0),(373,0),(468,0),(564,0),(576,0),(585,1),(646,0),(702,1),(716,0),(819,1),(825,0),(936,1),(4680,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_118 : series 118 119 4720 :=
  path_sound 118 119 [(215,0),(236,0),(237,0),(333,0),(354,0),(355,0),(360,0),(361,0),(366,0),(367,0),(372,0),(373,0),(469,0),(472,0),(568,0),(579,0),(590,1),(650,0),(708,1),(720,0),(826,1),(832,0),(944,1),(4720,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_119 : series 119 120 4760 :=
  path_sound 119 120 [(216,0),(238,0),(239,0),(335,0),(357,0),(360,0),(361,0),(366,0),(367,0),(372,0),(373,0),(378,0),(379,0),(475,0),(476,0),(572,0),(585,0),(595,1),(657,0),(714,1),(728,0),(833,1),(839,0),(952,1),(4760,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_120 : series 120 121 4800 :=
  path_sound 120 121 [(217,0),(240,0),(241,0),(337,0),(360,0),(361,0),(366,0),(367,0),(372,0),(373,0),(378,0),(379,0),(475,0),(480,0),(576,0),(588,0),(600,1),(660,0),(720,1),(732,0),(840,1),(845,0),(960,1),(4800,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_121 : series 121 122 4840 :=
  path_sound 121 122 [(218,0),(242,0),(243,0),(339,0),(363,0),(366,0),(367,0),(372,0),(373,0),(378,0),(379,0),(384,0),(385,0),(481,0),(484,0),(580,0),(594,0),(605,1),(668,0),(726,1),(740,0),(847,1),(852,0),(968,1),(4840,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_122 : series 122 123 4880 :=
  path_sound 122 123 [(219,0),(244,0),(245,0),(341,0),(366,0),(367,0),(372,0),(373,0),(378,0),(379,0),(384,0),(385,0),(481,0),(488,0),(584,0),(597,0),(610,1),(672,0),(732,1),(744,0),(854,1),(858,0),(976,1),(4880,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_123 : series 123 124 4920 :=
  path_sound 123 124 [(220,0),(246,0),(247,0),(343,0),(369,0),(372,0),(373,0),(378,0),(379,0),(384,0),(385,0),(390,0),(391,0),(487,0),(492,0),(588,0),(604,0),(615,1),(678,0),(738,1),(751,0),(861,1),(865,0),(984,1),(4920,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_124 : series 124 125 4960 :=
  path_sound 124 125 [(221,0),(248,0),(249,0),(345,0),(372,0),(373,0),(378,0),(379,0),(384,0),(385,0),(390,0),(391,0),(487,0),(496,0),(592,0),(607,0),(620,1),(682,0),(744,1),(756,0),(868,1),(872,0),(992,1),(4960,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_125 : series 125 126 5000 :=
  path_sound 125 126 [(222,0),(250,0),(251,0),(347,0),(375,0),(378,0),(379,0),(384,0),(385,0),(390,0),(391,0),(396,0),(397,0),(493,0),(500,0),(596,0),(613,0),(625,1),(689,0),(750,1),(763,0),(875,1),(879,0),(1000,1),(5000,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_126 : series 126 127 5040 :=
  path_sound 126 127 [(223,0),(252,0),(253,0),(349,0),(378,0),(379,0),(384,0),(385,0),(390,0),(391,0),(396,0),(397,0),(493,0),(504,0),(600,0),(616,0),(630,1),(693,0),(756,1),(768,0),(882,1),(885,0),(1008,1),(5040,2)] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem fullRow_127 : series 127 128 5080 :=
  path_sound 127 128 [(224,0),(254,0),(255,0),(351,0),(381,0),(384,0),(385,0),(390,0),(391,0),(396,0),(397,0),(402,0),(403,0),(499,0),(508,0),(604,0),(623,0),(635,1),(700,0),(762,1),(775,0),(889,1),(892,0),(1016,1),(5080,2)] (by decide +kernel)

theorem finite_series {K : ℕ} (lo : 23≤K) (hi : K<128) : series K (K+1) (min (40*K) (finiteCount (K-1) K)) := by
  interval_cases K
  · exact fullRow_23
  · exact fullRow_24
  · exact fullRow_25
  · exact fullRow_26
  · exact fullRow_27
  · exact fullRow_28
  · exact fullRow_29
  · exact fullRow_30
  · exact fullRow_31
  · exact fullRow_32
  · exact fullRow_33
  · exact fullRow_34
  · exact fullRow_35
  · exact fullRow_36
  · exact fullRow_37
  · exact fullRow_38
  · exact fullRow_39
  · exact fullRow_40
  · exact fullRow_41
  · exact fullRow_42
  · exact fullRow_43
  · exact fullRow_44
  · exact fullRow_45
  · exact fullRow_46
  · exact fullRow_47
  · exact fullRow_48
  · exact fullRow_49
  · exact fullRow_50
  · exact fullRow_51
  · exact fullRow_52
  · exact fullRow_53
  · exact fullRow_54
  · exact fullRow_55
  · exact fullRow_56
  · exact fullRow_57
  · exact fullRow_58
  · exact fullRow_59
  · exact fullRow_60
  · exact fullRow_61
  · exact fullRow_62
  · exact fullRow_63
  · exact fullRow_64
  · exact fullRow_65
  · exact fullRow_66
  · exact fullRow_67
  · exact fullRow_68
  · exact fullRow_69
  · exact fullRow_70
  · exact fullRow_71
  · exact fullRow_72
  · exact fullRow_73
  · exact fullRow_74
  · exact fullRow_75
  · exact fullRow_76
  · exact fullRow_77
  · exact fullRow_78
  · exact fullRow_79
  · exact fullRow_80
  · exact fullRow_81
  · exact fullRow_82
  · exact fullRow_83
  · exact fullRow_84
  · exact fullRow_85
  · exact fullRow_86
  · exact fullRow_87
  · exact fullRow_88
  · exact fullRow_89
  · exact fullRow_90
  · exact fullRow_91
  · exact fullRow_92
  · exact fullRow_93
  · exact fullRow_94
  · exact fullRow_95
  · exact fullRow_96
  · exact fullRow_97
  · exact fullRow_98
  · exact fullRow_99
  · exact fullRow_100
  · exact fullRow_101
  · exact fullRow_102
  · exact fullRow_103
  · exact fullRow_104
  · exact fullRow_105
  · exact fullRow_106
  · exact fullRow_107
  · exact fullRow_108
  · exact fullRow_109
  · exact fullRow_110
  · exact fullRow_111
  · exact fullRow_112
  · exact fullRow_113
  · exact fullRow_114
  · exact fullRow_115
  · exact fullRow_116
  · exact fullRow_117
  · exact fullRow_118
  · exact fullRow_119
  · exact fullRow_120
  · exact fullRow_121
  · exact fullRow_122
  · exact fullRow_123
  · exact fullRow_124
  · exact fullRow_125
  · exact fullRow_126
  · exact fullRow_127

end OMA.QuotaConstruction


namespace OMA.QuotaConstruction

namespace Sites

def gap {n : ℕ} (s : Sites n) (i : Fin n) : ℕ :=
  (s.point i.succ - s.point i.castSucc).toNat

theorem gap_pos {n : ℕ} (s : Sites n) (i : Fin n) : 0 < s.gap i := by
  have hi := s.increasing (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
  simp [gap]
  omega

theorem gap_cast {n : ℕ} (s : Sites n) (i : Fin n) :
    (s.gap i : ℤ) = s.point i.succ - s.point i.castSucc := by
  have hi := s.increasing (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
  simp [gap, Int.toNat_of_nonneg (by omega : 0 ≤ s.point i.succ - s.point i.castSucc)]

theorem sum_gap {n : ℕ} (s : Sites n) : ∑ i, s.gap i = s.diameter := by
  have h : ∑ i, (s.gap i : ℤ) = s.point (Fin.last n) - s.point 0 := by
    simp_rw [gap_cast]
    rw [Finset.sum_sub_distrib]
    have h1 := Fin.sum_univ_succ s.point
    have h2 := Fin.sum_univ_castSucc s.point
    omega
  rw [←Nat.cast_sum] at h
  unfold diameter
  omega

theorem gap_count {n : ℕ} (s : Sites n) (ha : s.admissible) (d : ℕ) (hd : 0 < d) :
    (Finset.univ.filter (fun i : Fin n => s.gap i = d)).card ≤ d := by
  apply le_trans _ (ha d hd)
  apply Finset.card_le_card_of_injOn (fun i : Fin n => (i.castSucc, i.succ))
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [distance, ← s.gap_cast, hi]
  · intro i _ j _ he
    exact Fin.castSucc_injective _ (congrArg Prod.fst he)

end Sites

/-- The lower bound with complete layers 1 through k−1 and j occurrences of k. -/
theorem lower_bound {n k j : ℕ} (s : Sites n) (ha : s.admissible)
    (hn : n = (∑ d ∈ Finset.range k, d) + j) :
    (∑ d ∈ Finset.range k, d*d) + j*k ≤ s.diameter := by
  let I := Finset.univ (α := Fin n)
  have cut (i : Fin n) :
      k ≤ s.gap i + ∑ d ∈ Finset.range k, (if s.gap i = d then k-d else 0) := by
    by_cases h : s.gap i < k
    · simp [Finset.sum_ite_eq, h, Nat.le_of_lt h]
    · omega
  have bound := Finset.sum_le_sum (s := I) (fun i _ => cut i)
  rw [Finset.sum_add_distrib, Finset.sum_comm] at bound
  have term (d : ℕ) (hd : d ∈ Finset.range k) :
      ∑ i ∈ I, (if s.gap i = d then k-d else 0) ≤ d*(k-d) := by
    by_cases hz : d=0
    · subst d
      simp [I, (s.gap_pos _).ne']
    · simp only [I, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (s.gap_count ha _ (by omega))
  have hb := Finset.sum_le_sum term
  have ident : (∑ d ∈ Finset.range k, d*d) + (∑ d ∈ Finset.range k, d*(k-d))
      = (∑ d ∈ Finset.range k, d) * k := by
    rw [← Finset.sum_add_distrib,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d hd
    have h : d ≤ k := (Finset.mem_range.mp hd).le
    rw [← Nat.mul_add, Nat.add_sub_of_le h]
  simp only [I, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    s.sum_gap] at bound
  have he : n*k = (∑ d ∈ Finset.range k, d)*k + j*k := by rw [hn, Nat.add_mul]
  simp only [Nat.cast_id] at bound
  rw [he] at bound
  dsimp [I] at hb
  omega

end OMA.QuotaConstruction



namespace OMA.QuotaConstruction

/-- For a walk of integers, each repeated visit to a level requires a weak
downward crossing of that level. This form retains the endpoint indicators. -/
theorem count_visits (f : ℕ → ℕ) (d n : ℕ) :
    ((Finset.range n).filter (fun t => f t = d)).card + (if d < f 0 then 1 else 0)
      ≤ ((Finset.range n).filter (fun t => f (t+1) ≤ d ∧ d ≤ f t)).card
        + (if d < f n then 1 else 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
    have h₁ : n ∉ (Finset.range n).filter (fun t => f t = d) := by simp
    have h₂ : n ∉ (Finset.range n).filter (fun t => f (t+1) ≤ d ∧ d ≤ f t) := by simp
    split_ifs at * <;> (try simp only [Finset.card_insert_of_notMem h₁, Finset.card_insert_of_notMem h₂]) <;> omega

theorem visit_bound (f : ℕ → ℕ) (d n : ℕ) :
    ((Finset.range n).filter (fun t => f t = d)).card ≤
      ((Finset.range (n-1)).filter (fun t => f (t+1) ≤ d ∧ d ≤ f t)).card + 1 := by
  cases n with
  | zero => simp
  | succ n =>
    have h := count_visits f d n
    rw [Finset.range_add_one,Finset.filter_insert]
    simp only [Nat.add_sub_cancel]
    have hn : n ∉ (Finset.range n).filter (fun t => f t = d) := by simp
    split_ifs at * <;> (try simp only [Finset.card_insert_of_notMem hn]) <;> omega

end OMA.QuotaConstruction



namespace OMA.QuotaConstruction

/-- Every second site advances by at least K. -/
theorem two_step_lower {p : ℕ → ℕ} {N K : ℕ} (hp : Monotone p)
    (step : ∀ t, t+2 ≤ N → K ≤ p (t+2) - p t)
    (a h : ℕ) (he : a+2*h ≤ N) : p a + h*K ≤ p (a+2*h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have e : a+2*h+2 = a+2*(h+1) := by omega
    have hh := ih (by omega)
    have hs := step (a+2*h) (by omega)
    have hm := hp (show a+2*h ≤ a+2*h+2 by omega)
    rw [←e,Nat.succ_mul]
    omega

theorem length_bound {p : ℕ → ℕ} {N K : ℕ} (hp : Monotone p) (hK : 0<K)
    (step : ∀ t, t+2 ≤ N → K ≤ p (t+2)-p t)
    (a b d : ℕ) (ha : a ≤ b) (hb : b ≤ N) (hd : p b - p a = d) :
    b-a ≤ 2*(d/K) + 1 := by
  have he : a+2*((b-a)/2) ≤ b := by omega
  have h := two_step_lower hp step a ((b-a)/2) (he.trans hb)
  have hx := hp he
  have hq : (b-a)/2 ≤ d/K := (Nat.le_div_iff_mul_le hK).2 (by omega)
  omega

/-- Encoding an ordered site pair by its length, parity and half of its
starting index. -/
theorem representation_bound {p : ℕ → ℕ} {N lo L d : ℕ} (hmono : StrictMono p) (hd : 0<d)
    (lengths : ∀ a b, a ≤ N → b ≤ N → p b-p a=d → lo≤b-a ∧ b-a≤L) :
    (((Finset.range (N+1)) ×ˢ (Finset.range (N+1))).filter
      (fun z => p z.2 - p z.1 = d)).card ≤
    ∑ l ∈ Finset.Icc lo L, ∑ r ∈ Finset.range 2,
      ((Finset.range ((N+2-l-r)/2)).filter (fun t => p (2*t+r+l)-p (2*t+r) = d)).card := by
  classical
  let starts (l r : ℕ) := (Finset.range ((N+2-l-r)/2)).filter
      (fun t => p (2*t+r+l)-p (2*t+r) = d)
  let byParity (l : ℕ) := (Finset.range 2).sigma (starts l)
  let targets := (Finset.Icc lo L).sigma byParity
  have ht : targets.card = ∑ l ∈ Finset.Icc lo L, ∑ r ∈ Finset.range 2, (starts l r).card := by
    simp [targets,byParity,Finset.card_sigma]
  change _ ≤ ∑ l ∈ Finset.Icc lo L, ∑ r ∈ Finset.range 2, (starts l r).card
  rw [←ht]
  let code (z : ℕ×ℕ) : Σ _ : ℕ, Σ _ : ℕ, ℕ := ⟨z.2-z.1,z.1%2,z.1/2⟩
  apply Finset.card_le_card_of_injOn code
  · rintro ⟨a,b⟩ hz
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hz
    obtain ⟨⟨ha,hb⟩,he⟩ := hz
    have hba : a < b := by
      by_contra! h
      have hm := hmono.monotone h
      omega
    have hl := lengths a b (by omega) (by omega) he
    have hrep : 2*(a/2)+a%2=a := by omega
    simp only [code, targets, Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc,
      byParity, Finset.mem_range, starts, Finset.mem_filter, hrep]
    have hrec : a+(b-a)=b := by omega
    simp only [hrec,he,and_true]
    omega
  · rintro ⟨a,b⟩ h₁ ⟨c,e⟩ h₂ eq
    have order {a b : ℕ} (h : p b - p a = d) : a ≤ b := by
      by_contra! h'
      have := hmono.monotone h'.le
      omega
    have ha := order (Finset.mem_filter.mp h₁).2
    have hc := order (Finset.mem_filter.mp h₂).2
    have h := congrArg (fun z => (z.1,z.2.1,z.2.2)) eq
    change (b-a,a%2,a/2) = (e-c,c%2,c/2) at h
    simp only [Prod.mk.injEq] at h
    congr 1 <;> omega

end OMA.QuotaConstruction

namespace OMA.QuotaConstruction

def representations (p : ℕ→ℕ) (N d : ℕ) :=
  (((Finset.range (N+1)) ×ˢ (Finset.range (N+1))).filter (fun z => p z.2-p z.1=d)).card

def weakCrossings (p : ℕ→ℕ) (N d : ℕ) :=
  (((Finset.range (N-1)) ×ˢ (Finset.range (N-1))).filter (fun z =>
    z.1<z.2 ∧ d ≤ p z.2-p z.1 ∧ p (z.2+2)-p (z.1+2) ≤ d)).card

theorem comparison_range {p : ℕ→ℕ} {N lo L d : ℕ} (hp : StrictMono p)
    (hd : 0<d) (hlow : 0<lo)
    (lengths : ∀ a b, a≤N → b≤N → p b-p a=d → lo≤b-a ∧ b-a≤L) :
    representations p N d ≤ 2*(L+1-lo) + weakCrossings p N d := by
  classical
  let len (l r : ℕ) := (N+2-l-r)/2
  let f (l r t : ℕ) := p (2*t+r+l)-p (2*t+r)
  let bad (l r : ℕ) := (Finset.range (len l r-1)).filter (fun t =>
    f l r (t+1) ≤ d ∧ d ≤ f l r t)
  have hrep := representation_bound hp hd lengths
  have hl : representations p N d ≤
      ∑ l ∈ Finset.Icc lo L, ∑ r ∈ Finset.range 2, ((bad l r).card+1) := by
    apply le_trans hrep
    gcongr with l hl r hr
    exact visit_bound (f l r) d (len l r)
  let bands (l : ℕ) := (Finset.range 2).sigma (bad l)
  let allBad := (Finset.Icc lo L).sigma bands
  have hcard : allBad.card = ∑ l ∈ Finset.Icc lo L, ∑ r ∈ Finset.range 2, (bad l r).card := by
    simp [allBad,bands,Finset.card_sigma]
  have hbound : allBad.card ≤ weakCrossings p N d := by
    let addr (z : Σ _ : ℕ, Σ _ : ℕ, ℕ) := (2*z.2.2+z.2.1,2*z.2.2+z.2.1+z.1)
    apply Finset.card_le_card_of_injOn addr
    · rintro ⟨l,r,t⟩ h
      simp only [allBad,Finset.mem_coe,Finset.mem_sigma,Finset.mem_Icc,bands,Finset.mem_range,
        bad, Finset.mem_filter,len] at h
      obtain ⟨⟨hl,_⟩,hr,ht,hd₁,hd₂⟩ := h
      have e : 2*(t+1)+r=2*t+r+2 := by omega
      simp only [f,e] at hd₁ hd₂
      rw [show 2*t+r+2+l=2*t+r+l+2 by omega] at hd₁
      simp only [addr, Finset.mem_coe,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
      omega
    · rintro ⟨l,r,t⟩ h ⟨l',r',t'⟩ h' eq
      have h1 : r < 2 := Finset.mem_range.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp h).2).1
      have h2 : r' < 2 := Finset.mem_range.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp h').2).1
      change (2*t+r,2*t+r+l) = (2*t'+r',2*t'+r'+l') at eq
      simp only [Prod.mk.injEq] at eq
      obtain rfl : t=t' := by omega
      obtain rfl : r=r' := by omega
      obtain rfl : l=l' := by omega
      rfl
  simp_rw [Finset.sum_add_distrib] at hl
  simp only [Finset.sum_const,Finset.card_range,Nat.card_Icc,nsmul_eq_mul,Nat.mul_one,Nat.cast_id] at hl
  rw [←hcard] at hl
  omega

end OMA.QuotaConstruction



namespace OMA.QuotaConstruction

/-- Local site at time a in B(i,H), including the final endpoint. -/
def site (H i a : ℕ) : ℕ :=
  (a/2)*(H+i) + (a%2)*(i+a/2)

@[simp] theorem site_even (H i t : ℕ) : site H i (2*t) = t*(H+i) := by
  simp [site]

@[simp] theorem site_odd (H i t : ℕ) : site H i (2*t+1) = i+t*(H+i+1) := by
  have hq : (2*t+1)/2=t := by omega
  have hr : (2*t+1)%2=1 := by omega
  simp [site,hq,hr]
  ring

theorem site_two (H i a : ℕ) : site H i (a+2) = site H i a + (H+i+a%2) := by
  have hq : (a+2)/2=a/2+1 := by omega
  have hr : (a+2)%2=a%2 := by omega
  simp only [site,hq,hr]
  ring

theorem rising_gap (H i t : ℕ) :
    site H i (2*t+1) = site H i (2*t) + (i+t) := by
  simp
  ring

theorem falling_gap (H i t : ℕ) (h : t ≤ H) :
    site H i (2*t+2) = site H i (2*t+1) + (H-t) := by
  rw [show 2*t+2=2*(t+1) by omega]
  simp
  have e : H = H-t+t := by omega
  nlinarith

theorem block_end (H i : ℕ) :
    site H i (2*(H-i)+1) = i+(H-i)*(H+i+1) := site_odd _ _ _

/-- Source indices in a negative two-step comparison lie in the progression
of step H+i+1, and targets in that of step H+i. For a fixed difference the
source t is unique. -/
theorem negative_unique {H i t v t' v' d : ℕ}
    (hi : 0 < i) (hlo : i≤H)
    (ht : t≤H-i) (ht' : t'≤H-i)
    (hd : d+site H i (2*t+1) = site H i (2*v))
    (hd' : d+site H i (2*t'+1) = site H i (2*v')) : t=t' ∧ v=v' := by
  simp only [site_even,site_odd] at hd hd'
  have he : d+i+t+t*(H+i) = v*(H+i) := by nlinarith
  have he' : d+i+t'+t'*(H+i) = v'*(H+i) := by nlinarith
  have hc : (H+i) ∣ (d+i+t) := by
    have hm := congrArg (fun z : ℕ => z%(H+i)) he
    simpa using Nat.dvd_of_mod_eq_zero (show (d+i+t)%(H+i)=0 by simpa using hm)
  have hc' : (H+i) ∣ (d+i+t') := by
    have hm := congrArg (fun z : ℕ => z%(H+i)) he'
    exact Nat.dvd_of_mod_eq_zero (by simpa using hm)
  have hmod : t % (H+i) = t' % (H+i) := by
    have h1 : d+i+t ≡ d+i+t' [MOD H+i] := by
      change (d+i+t)%(H+i) = (d+i+t')%(H+i)
      rw [Nat.mod_eq_zero_of_dvd hc,Nat.mod_eq_zero_of_dvd hc']
    exact Nat.ModEq.add_left_cancel' (d+i) h1
  have htt : t=t' := by
    rwa [Nat.mod_eq_of_lt (by omega : t < H+i), Nat.mod_eq_of_lt (by omega : t' < H+i)] at hmod
  subst t'
  have hvr : v*(H+i) = v'*(H+i) := hd.symm.trans hd'
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right (by omega) hvr⟩

end OMA.QuotaConstruction

namespace OMA.QuotaConstruction



def span (H m : ℕ) := 2*(H-low m)+1

def startTime (H : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => startTime H m + span H m

def startPoint (H : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => startPoint H m + site H (low m) (span H m)

theorem time_strict (H : ℕ) : StrictMono (startTime H) := by
  apply strictMono_nat_of_lt_succ
  intro m
  simp [startTime,span]

theorem has_block (H t : ℕ) : ∃ m, t < startTime H (m+1) := by
  refine ⟨t,?_⟩
  have h : t+1 ≤ startTime H (t+1) := (time_strict H).id_le _
  omega

def blockAt (H t : ℕ) : ℕ := Nat.find (has_block H t)

theorem blockAt_of {H t m : ℕ} (hlo : startTime H m ≤ t) (hhi : t < startTime H (m+1)) :
    blockAt H t = m := by
  apply Nat.le_antisymm (Nat.find_min' (has_block H t) hhi)
  change m ≤ blockAt H t
  by_contra! hh
  have h : startTime H (blockAt H t+1) ≤ startTime H m := (time_strict H).monotone (show blockAt H t + 1 ≤ m by omega)
  have h' : t < startTime H (blockAt H t+1) := Nat.find_spec (has_block H t)
  omega

theorem time_le {H t : ℕ} : startTime H (blockAt H t) ≤ t := by
  generalize e : blockAt H t = m
  cases m with
  | zero => simp [startTime]
  | succ m =>
    by_contra! h
    have hmin : blockAt H t ≤ m := Nat.find_min' (has_block H t) h
    omega

def regularPoint (H t : ℕ) : ℕ :=
  let m := blockAt H t
  startPoint H m + site H (low m) (t-startTime H m)

theorem coord_at (H m u : ℕ) (hu : u ≤ span H m) :
    regularPoint H (startTime H m+u) = startPoint H m+site H (low m) u := by
  by_cases he : u=span H m
  · subst u
    rw [← show startTime H (m+1) = startTime H m + span H m from rfl]
    have h := blockAt_of (H:=H) (m:=m+1) (le_refl _) ((time_strict H) (Nat.lt_succ_self _))
    simp [regularPoint,h,startPoint,site]
  · have h := blockAt_of (H:=H) (m:=m) (Nat.le_add_right _ u)
      (show startTime H m+u < startTime H (m+1) by rw [startTime]; omega)
    simp [regularPoint,h]

theorem local_address (H t : ℕ) :
    let m := blockAt H t
    let u := t-startTime H m
    t=startTime H m+u ∧ u<span H m := by
  dsimp
  have h₁ := time_le (H:=H) (t:=t)
  have h₂ : t < startTime H (blockAt H t+1) := Nat.find_spec (has_block H t)
  rw [startTime] at h₂
  omega

theorem regular_strict (H : ℕ) : StrictMono (regularPoint H) := by
  apply strictMono_nat_of_lt_succ
  intro t
  obtain ⟨ht,hu⟩ := local_address H t
  let m := blockAt H t
  let u := t-startTime H m
  change t = startTime H m+u at ht
  change u<span H m at hu
  conv_lhs => rw [ht]
  conv_rhs => rw [ht, Nat.add_assoc]
  rw [coord_at H m u hu.le,coord_at H m (u+1) hu]
  apply Nat.add_lt_add_left
  have eh : u=2*(u/2)+u%2 := by omega
  rcases (show u%2=0 ∨ u%2=1 by omega) with h|h
  · have e : u=2*(u/2) := by omega
    conv_lhs => rw [e]
    conv_rhs => rw [e,rising_gap]
    have hp : 0 < low m := by simp [low]
    omega
  · have e : u=2*(u/2)+1 := by omega
    have hf : u/2 < H := by dsimp [span,low] at hu; omega
    conv_lhs => rw [e]
    conv_rhs => rw [e,falling_gap H (low m) _ hf.le]
    omega

end OMA.QuotaConstruction

namespace OMA.QuotaConstruction

def localIndex (H t : ℕ) := t-startTime H (blockAt H t)

def jump (H t : ℕ) := regularPoint H (t+2)-regularPoint H t

theorem blockAt_mono (H : ℕ) : Monotone (blockAt H) := by
  intro a b hab
  by_contra! hm
  have h₁ := time_le (H:=H) (t:=a)
  have h₂ : b<startTime H (blockAt H b+1) := Nat.find_spec (has_block H b)
  have h₃ := (time_strict H).monotone (show blockAt H b+1 ≤ blockAt H a by omega)
  omega

theorem last_gap (H m : ℕ) (hi : low m ≤ H) :
    site H (low m) (span H m-1)+H=site H (low m) (span H m) := by
  dsimp [span]
  rw [rising_gap]
  have he : low m+(H-low m)=H := by omega
  rw [he]

theorem jump_formula {H m u : ℕ} (hi : low m ≤ H) (hu : u < span H m) :
    jump H (startTime H m+u) =
      H+low m+(if u+1=span H m then 2 else u%2) := by
  unfold jump
  by_cases he : u+1 = span H m
  · rw [if_pos he,coord_at H m u hu.le]
    have et : startTime H m+u+2=startTime H (m+1)+1 := by rw [startTime]; omega
    have h1 : 1 ≤ span H (m+1) := by simp [span]
    rw [et,coord_at H (m+1) 1 h1,startPoint]
    have hlast := last_gap H m hi
    have eu : span H m-1=u := by omega
    rw [eu] at hlast
    have hone : site H (low (m+1)) 1 = low (m+1) := by simp [site]
    rw [hone]
    dsimp [low] at *
    omega
  · rw [if_neg he,coord_at H m u hu.le]
    have hu₂ : u+2 ≤ span H m := by omega
    rw [Nat.add_assoc, coord_at H m (u+2) hu₂,site_two]
    omega

theorem jump_bounds {H t : ℕ} (hvalid : low (blockAt H t)≤H) :
    H+low (blockAt H t) ≤ jump H t ∧ jump H t ≤ H+low (blockAt H t)+2 := by
  obtain ⟨he,hu⟩ := local_address H t
  conv => enter [1,2]; rw [he]
  conv => enter [2,1]; rw [he]
  rw [jump_formula hvalid hu]
  split <;> omega

theorem jump_backwards {H a b d : ℕ} (hab : a < b)
    (hd : d ≤ regularPoint H b-regularPoint H a)
    (hd' : regularPoint H (b+2)-regularPoint H (a+2) ≤ d) :
    jump H b ≤ jump H a := by
  have hp := regular_strict H
  have hs := hp.monotone hab.le
  have hs₂ := hp.monotone (show a+2 ≤ b+2 by omega)
  have ha := hp.monotone (show a ≤ a+2 by omega)
  have hb := hp.monotone (show b ≤ b+2 by omega)
  dsimp [jump]
  omega

end OMA.QuotaConstruction

namespace OMA.QuotaConstruction

def phase (H m u : ℕ) := if u+1=span H m then 2 else u%2

/-- Every downward comparison either stays on one step, drops by one within a
block, or uses the single two-gap comparison spanning a block boundary. -/
theorem classify {H a b d : ℕ} (hab : a<b) (hv : low (blockAt H b)≤H)
    (d₁ : d ≤ regularPoint H b-regularPoint H a)
    (d₂ : regularPoint H (b+2)-regularPoint H (a+2) ≤ d) :
    let m := blockAt H a
    let n := blockAt H b
    let u := localIndex H a
    let v := localIndex H b
    (m=n ∧ u%2=v%2 ∧ regularPoint H b-regularPoint H a=d) ∨
    (m=n ∧ u%2=1 ∧ v%2=0 ∧
      (regularPoint H b-regularPoint H a=d ∨ regularPoint H b-regularPoint H a=d+1)) ∨
    (n=m+1 ∧ u+1=span H m ∧ v%2=0 ∧ regularPoint H b-regularPoint H a=d) := by
  let m := blockAt H a
  let n := blockAt H b
  let u := localIndex H a
  let v := localIndex H b
  change (m=n ∧ u%2=v%2 ∧ _) ∨ (m=n ∧ u%2=1 ∧ v%2=0 ∧ _) ∨
    (n=m+1 ∧ u+1=span H m ∧ v%2=0 ∧ _)
  obtain ⟨ea,hu⟩ := local_address H a
  obtain ⟨eb,hv'⟩ := local_address H b
  change a=startTime H m+u at ea
  change b=startTime H n+v at eb
  change u < span H m at hu
  change v < span H n at hv'
  change low n≤H at hv
  have hmn : m≤n := blockAt_mono H hab.le
  have hlm : low m≤H := by dsimp [low] at *; omega
  have ha : jump H a = H+low m+phase H m u := by
    conv_lhs => rw [ea]
    exact jump_formula hlm hu
  have hb : jump H b = H+low n+phase H n v := by
    conv_lhs => rw [eb]
    exact jump_formula hv hv'
  have cmp := jump_backwards hab d₁ d₂
  have epa : regularPoint H (a+2) = regularPoint H a + jump H a := by
    have := (regular_strict H).monotone (show a ≤ a+2 by omega)
    dsimp [jump]
    omega
  have epb : regularPoint H (b+2) = regularPoint H b + jump H b := by
    have := (regular_strict H).monotone (show b ≤ b+2 by omega)
    dsimp [jump]
    omega
  rw [epa,epb,ha,hb] at d₂
  rw [ha,hb] at cmp
  have ap := (regular_strict H).monotone hab.le
  by_cases he : m=n
  · rw [←he] at eb hv' cmp d₂
    have huv : u<v := by omega
    have au : u+1≠span H m := by omega
    have bv : v+1≠span H m := by
      intro e
      simp only [phase,if_neg au,if_pos e] at cmp
      omega
    simp only [phase,if_neg au,if_neg bv] at cmp d₂
    rcases (show u%2=v%2 ∨ (u%2=1 ∧ v%2=0) by omega) with h|⟨h₁,h₂⟩
    · exact Or.inl ⟨he,h,by omega⟩
    · exact Or.inr (Or.inl ⟨he,h₁,h₂,by omega⟩)
  · right; right
    dsimp [low] at cmp d₂
    unfold phase at cmp d₂
    split_ifs at cmp d₂ <;> omega

end OMA.QuotaConstruction

namespace OMA.QuotaConstruction

def stride (H a : ℕ) := H+low (blockAt H a)+(localIndex H a)%2
def rank (H a : ℕ) := (localIndex H a)/2

theorem index_bounds (H a : ℕ) : localIndex H a < span H (blockAt H a) :=
  (local_address H a).2

theorem rank_bound {H a : ℕ} (h : low (blockAt H a)≤H) :
    rank H a ≤ 2*H-stride H a+1 := by
  have hu := index_bounds H a
  dsimp [rank,stride,span] at *
  omega

theorem index_loc (H a : ℕ) : a = startTime H (blockAt H a) + localIndex H a :=
  (local_address H a).1

theorem flat_code_unique {H a b : ℕ} (hs : stride H a=stride H b)
    (ht : rank H a=rank H b) : a=b := by
  have ea := index_loc H a
  have eb := index_loc H b
  simp only [stride,low] at hs
  unfold rank at ht
  have hm : blockAt H a=blockAt H b := by omega
  rw [hm] at ea
  omega

theorem expanded_site (H a : ℕ) :
    regularPoint H a = startPoint H (blockAt H a) +
    (rank H a * stride H a + (localIndex H a%2) * low (blockAt H a)) := by
  dsimp [regularPoint,site,rank,stride,localIndex]
  ring

theorem flat_dvd {H a b d : ℕ} (hab : a<b) (hm : blockAt H a=blockAt H b)
    (hp : localIndex H a%2=localIndex H b%2) (hd : regularPoint H b-regularPoint H a=d) :
    stride H a ∣ d := by
  have h₁ := expanded_site H a
  have h₂ := expanded_site H b
  have h := (regular_strict H).monotone hab.le
  have hs : stride H a=stride H b := by simp only [stride,hm,hp]
  have ha := index_loc H a
  have hb := index_loc H b
  rw [hm] at ha
  have hr : rank H a ≤ rank H b := by unfold rank; omega
  rw [hm,hp,hs] at h₁
  refine ⟨rank H b-rank H a,?_⟩
  have hRank : rank H b = rank H b-rank H a+rank H a := by omega
  have hdiff : (rank H b-rank H a) * stride H b + rank H a * stride H b =
      rank H b * stride H b := by rw [←Nat.add_mul,←hRank]
  rw [hs,Nat.mul_comm]
  omega

theorem interval_unique {H a b b' d : ℕ} (hab : a≤b) (hab' : a≤b')
    (hd : regularPoint H b-regularPoint H a=d) (hd' : regularPoint H b'-regularPoint H a=d) :
    b=b' := by
  apply (regular_strict H).injective
  have h := (regular_strict H).monotone hab
  have h' := (regular_strict H).monotone hab'
  omega

theorem drop_code_unique {H a b a' b' D : ℕ} (ha : a<b) (ha' : a'<b')
    (h₁ : blockAt H a=blockAt H b) (h₂ : blockAt H a'=blockAt H b')
    (hm : blockAt H a=blockAt H a') (hv : low (blockAt H a)≤H)
    (o₁ : localIndex H a%2=1) (e₁ : localIndex H b%2=0)
    (o₂ : localIndex H a'%2=1) (e₂ : localIndex H b'%2=0)
    (hd : regularPoint H b-regularPoint H a=D) (hd' : regularPoint H b'-regularPoint H a'=D) :
    a=a' ∧ b=b' := by
  let m := blockAt H a
  have localEq (x y : ℕ) (hxy : x<y) (hx : blockAt H x=m) (hy : blockAt H y=m)
      (ox : localIndex H x%2=1) (ey : localIndex H y%2=0)
      (hD : regularPoint H y-regularPoint H x=D) :
      D + site H (low m) (2*rank H x+1) = site H (low m) (2*rank H y) := by
    have hmono := (regular_strict H).monotone hxy.le
    have e : D+regularPoint H x = regularPoint H y := by omega
    change D+(startPoint H (blockAt H x)+site H (low (blockAt H x)) (localIndex H x)) =
      startPoint H (blockAt H y)+site H (low (blockAt H y)) (localIndex H y) at e
    rw [hx,hy] at e
    have hi : 2*rank H x+1=localIndex H x := by unfold rank; omega
    have hj : 2*rank H y=localIndex H y := by unfold rank; omega
    rw [hi,hj]
    omega
  have r₁ := localEq a b ha rfl h₁.symm o₁ e₁ hd
  have r₂ := localEq a' b' ha' hm.symm (h₂.symm.trans hm.symm) o₂ e₂ hd'
  have hr (x : ℕ) (em : blockAt H x=m) : rank H x ≤ H-low m := by
    have he := index_bounds H x
    rw [em] at he
    dsimp [span,rank] at *
    omega
  have hlow : 0<low m := by simp [low]
  obtain ⟨hr₁,hr₂⟩ := negative_unique hlow hv (hr a rfl) (hr a' hm.symm) r₁ r₂
  have hs : stride H a=stride H a' := by simp only [stride,hm,o₁,o₂]
  obtain rfl := flat_code_unique hs hr₁
  exact ⟨rfl,interval_unique ha.le ha'.le hd hd'⟩

end OMA.QuotaConstruction

namespace OMA.QuotaConstruction

theorem boundary_dvd {H a b d : ℕ} (hv : low (blockAt H a)≤H)
    (hm : blockAt H b=blockAt H a+1) (hu : localIndex H a+1=span H (blockAt H a))
    (hp : localIndex H b%2=0) (hd : regularPoint H b-regularPoint H a=d) :
    (H+low (blockAt H b)) ∣ d-H := by
  let m := blockAt H a
  have ha : regularPoint H a+H=startPoint H (m+1) := by
    change startPoint H m + site H (low m) (localIndex H a)+H =
      startPoint H m + site H (low m) (span H m)
    have he : localIndex H a=span H m-1 := by change localIndex H a+1=span H m at hu; omega
    rw [he,Nat.add_assoc,last_gap H m hv]
  have hb := expanded_site H b
  simp only [stride,hp,Nat.add_zero,Nat.zero_mul] at hb
  change blockAt H b=m+1 at hm
  rw [←hm] at ha
  refine ⟨rank H b,?_⟩
  rw [Nat.mul_comm]
  omega

theorem boundary_code_unique {H a a' : ℕ} (hm : blockAt H a=blockAt H a')
    (hu : localIndex H a+1=span H (blockAt H a))
    (hu' : localIndex H a'+1=span H (blockAt H a')) : a=a' := by
  have ea := index_loc H a
  have ea' := index_loc H a'
  rw [hm] at ea hu
  omega

def allowedDrop (H i D : ℕ) : Prop :=
  ∃ h : ℕ, 0<h ∧ D+i ≤ h*(H+i) ∧ h*(H+i) ≤ D+H

theorem drop_band {H a b D : ℕ} (hab : a<b) (hv : low (blockAt H a)≤H)
    (hm : blockAt H a=blockAt H b)
    (ho : localIndex H a%2=1) (he : localIndex H b%2=0)
    (hd : regularPoint H b-regularPoint H a=D) :
    allowedDrop H (low (blockAt H a)) D := by
  let m := blockAt H a
  have e₁ := expanded_site H a
  have e₂ := expanded_site H b
  simp only [stride,ho,one_mul] at e₁
  simp only [stride,he,Nat.add_zero,zero_mul] at e₂
  rw [←hm] at e₂
  have ha := index_loc H a
  have hb := index_loc H b
  rw [←hm] at hb
  have hr : rank H a < rank H b := by unfold rank; omega
  have eq' : rank H b = rank H a + (rank H b-rank H a) := by omega
  have eq : rank H b*(H+low m) = rank H a*(H+low m) + (rank H b-rank H a)*(H+low m) := by
    rw [←Nat.add_mul,←eq']
  have hpos := (regular_strict H).monotone hab.le
  have e : D+regularPoint H a = regularPoint H b := by omega
  change regularPoint H a=startPoint H m+(rank H a*((H+low m)+1)+low m) at e₁
  change regularPoint H b=startPoint H m+rank H b*(H+low m) at e₂
  rw [e₁,e₂,eq,Nat.mul_add (rank H a) (H+low m) 1,Nat.mul_one] at e
  have hu := index_bounds H a
  change localIndex H a < 2*(H-low m)+1 at hu
  have hh : rank H a + low m ≤ H := by
    change low m ≤ H at hv
    unfold rank
    omega
  change allowedDrop H (low m) D
  exact ⟨rank H b-rank H a,by omega,by omega,by omega⟩

end OMA.QuotaConstruction

namespace OMA.QuotaConstruction

private theorem count_tags {α β : Type*} {A : Finset α} {T : Finset β}
    (R : α → β → Prop)
    (cover : ∀ x∈A, ∃ y∈T, R x y)
    (unique : ∀ x∈A, ∀ x'∈A, ∀ y, R x y → R x' y → x=x') : A.card ≤ T.card := by
  classical
  let f (x : A) : T := ⟨(cover x x.2).choose,(cover x x.2).choose_spec.1⟩
  have hf : Function.Injective f := by
    intro x x' h
    have h' := congrArg Subtype.val h
    apply Subtype.ext
    have e := (cover x x.2).choose_spec.2
    change (cover x x.2).choose=(cover x' x'.2).choose at h'
    rw [h'] at e
    exact unique _ x.2 _ x'.2 _ e (cover x' x'.2).choose_spec.2
  simpa using Fintype.card_le_of_injective f hf

def flatTag (H d : ℕ) (x z : ℕ×ℕ) : Prop :=
  stride H x.1=z.1 ∧ rank H x.1=z.2 ∧ regularPoint H x.2-regularPoint H x.1=d

def negTag (H d : ℕ) (x z : ℕ×ℕ) : Prop :=
  blockAt H x.1=z.1 ∧ blockAt H x.1=blockAt H x.2 ∧
  localIndex H x.1%2=1 ∧ localIndex H x.2%2=0 ∧ regularPoint H x.2-regularPoint H x.1=d+z.2

def edgeTag (H d : ℕ) (x : ℕ×ℕ) (m : ℕ) : Prop :=
  blockAt H x.1=m ∧ localIndex H x.1+1=span H (blockAt H x.1) ∧
  regularPoint H x.2-regularPoint H x.1=d

def tokensRelation (H d : ℕ) (x : ℕ×ℕ) : (ℕ×ℕ) ⊕ ((ℕ×ℕ) ⊕ ℕ) → Prop
  | .inl z => flatTag H d x z
  | .inr (.inl z) => negTag H d x z
  | .inr (.inr m) => edgeTag H d x m

theorem tags_unique {H d : ℕ} {x y : ℕ×ℕ} (hx : x.1<x.2) (hy : y.1<y.2)
    (v : low (blockAt H x.1)≤H) (z)
    (h : tokensRelation H d x z) (h' : tokensRelation H d y z) : x=y := by
  obtain ⟨a,b⟩ := x
  obtain ⟨a',b'⟩ := y
  cases z with
  | inl z =>
    obtain ⟨hs,ht,hd⟩ := h
    obtain ⟨hs',ht',hd'⟩ := h'
    obtain rfl : a=a' := flat_code_unique (hs.trans hs'.symm) (ht.trans ht'.symm)
    exact Prod.ext rfl (interval_unique hx.le hy.le hd hd')
  | inr rest =>
    cases rest with
    | inl z =>
      obtain ⟨hm,hb,ho,he,hd⟩ := h
      obtain ⟨hm',hb',ho',he',hd'⟩ := h'
      obtain ⟨ep,eq⟩ := drop_code_unique hx hy hb hb' (hm.trans hm'.symm) v ho he ho' he' hd hd'
      exact Prod.ext ep eq
    | inr i =>
      obtain ⟨hm,hb,hd⟩ := h
      obtain ⟨hm',hb',hd'⟩ := h'
      obtain rfl : a=a' := boundary_code_unique (hm.trans hm'.symm) hb hb'
      exact Prod.ext rfl (interval_unique hx.le hy.le hd hd')

noncomputable def flatTokens (H d lo hi trim : ℕ) : Finset (ℕ×ℕ) := by
  classical
  exact ((Finset.Icc (H+low lo) (H+low hi+1)) ×ˢ Finset.range (H+1)).filter fun z =>
    z.1∣d ∧ (z.1≤H+2 → trim≤z.2) ∧ z.2 + d/z.1 ≤ H-(if (z.1-H)%2=1 then z.1-H else z.1-H-1)

noncomputable def dropTokens (H d lo hi : ℕ) : Finset (ℕ×ℕ) := by
  classical
  exact ((Finset.Icc lo hi) ×ˢ Finset.range 2).filter fun z => allowedDrop H (low z.1) (d+z.2)

def boundaryTokens (H d lo hi : ℕ) : Finset ℕ :=
  (Finset.Icc lo hi).filter fun m => (H+low (m+1))∣(d-H)

end OMA.QuotaConstruction

namespace OMA.QuotaConstruction

private theorem rank_eq_div {H a b d : ℕ} (hab : a<b) (hm : blockAt H a=blockAt H b)
    (hp : localIndex H a%2=localIndex H b%2) (hd : regularPoint H b-regularPoint H a=d) :
    rank H a + d/stride H a = rank H b := by
  have h₁ := expanded_site H a
  have h₂ := expanded_site H b
  have hmono := (regular_strict H).monotone hab.le
  have hs : stride H a=stride H b := by simp only [stride,hm,hp]
  have ha := index_loc H a
  have hb := index_loc H b
  rw [hm] at ha
  have hr : rank H a ≤ rank H b := by unfold rank; omega
  rw [hm,hp,hs] at h₁
  have eq : (rank H b-rank H a) * stride H b + rank H a * stride H b =
      rank H b * stride H b := by rw [←Nat.add_mul,Nat.sub_add_cancel hr]
  have hv : 0 < stride H b := by dsimp [stride,low]; omega
  have he : d = (rank H b-rank H a)*stride H b := by omega
  rw [hs,he,Nat.mul_div_cancel _ hv]
  omega

private theorem decode_low (H a : ℕ) :
    (if (stride H a-H)%2=1 then stride H a-H else stride H a-H-1) = low (blockAt H a) := by
  rcases (show localIndex H a%2=0 ∨ localIndex H a%2=1 by omega) with h|h
  · have e : stride H a-H=low (blockAt H a) := by dsimp [stride]; omega
    have p : low (blockAt H a)%2=1 := by dsimp [low]; omega
    rw [e,if_pos p]
  · have e : stride H a-H=low (blockAt H a)+1 := by dsimp [stride]; omega
    have p : (low (blockAt H a)+1)%2≠1 := by dsimp [low]; omega
    rw [e,if_neg p,Nat.add_sub_cancel]

theorem regular_tally {H d lo hi trim : ℕ} (B : Finset (ℕ×ℕ))
    (valid : ∀ z∈B, z.1<z.2 ∧ lo≤blockAt H z.1 ∧ blockAt H z.2≤hi ∧
      low (blockAt H z.2)≤H ∧ (blockAt H z.1=0 → trim≤rank H z.1) ∧
      d≤regularPoint H z.2-regularPoint H z.1 ∧
      regularPoint H (z.2+2)-regularPoint H (z.1+2)≤d) :
    B.card ≤ (flatTokens H d lo hi trim).card + (dropTokens H d lo hi).card +
      (boundaryTokens H d lo hi).card := by
  classical
  let T := (flatTokens H d lo hi trim).disjSum
      ((dropTokens H d lo hi).disjSum (boundaryTokens H d lo hi))
  have ht : T.card = (flatTokens H d lo hi trim).card + (dropTokens H d lo hi).card +
      (boundaryTokens H d lo hi).card := by simp [T,Nat.add_assoc]
  rw [←ht]
  apply count_tags (tokensRelation H d)
  · rintro ⟨a,b⟩ hz
    obtain ⟨hab,hlo,hhi,hv,htr,h₁,h₂⟩ := valid _ hz
    dsimp only at hab hlo hhi hv htr h₁ h₂
    change a<b at hab
    have hmn := blockAt_mono H hab.le
    have hv₁ : low (blockAt H a)≤H := by dsimp [low] at *; omega
    have hhi₁ : blockAt H a≤hi := hmn.trans hhi
    rcases classify hab hv h₁ h₂ with ⟨hm,hp,hd⟩ | ⟨hm,ho,he,hD⟩ | ⟨hm,hu,he,hd⟩
    · refine ⟨.inl (stride H a,rank H a),?_,rfl,rfl,hd⟩
      simp only [T,Finset.inl_mem_disjSum,flatTokens,Finset.mem_filter,
        Finset.mem_product,Finset.mem_Icc,Finset.mem_range]
      have hdv := flat_dvd hab hm hp hd
      have hr := rank_eq_div hab hm hp hd
      have hu := index_bounds H b
      have rankhi : rank H b ≤ H-low (blockAt H b) := by
        dsimp [rank,span] at *
        omega
      rw [decode_low,hr,hm]
      refine ⟨⟨⟨?_,?_⟩,?_⟩,hdv,?_,rankhi⟩
      · dsimp [stride,low] at *; omega
      · dsimp [stride,low] at *; omega
      · have hsource : rank H a ≤ H := by
          calc rank H a ≤ rank H a + d/stride H a := Nat.le_add_right _ _
               _ = rank H b := hr
               _ ≤ H-low (blockAt H b) := rankhi
               _ ≤ H := Nat.sub_le _ _
        exact Nat.lt_succ_of_le hsource
      · intro hs
        apply htr
        dsimp [stride,low] at hs
        omega
    · have hm' : blockAt H a≤hi := hmn.trans hhi
      have tag (e : ℕ) (hE : e<2) (hd : regularPoint H b-regularPoint H a=d+e) :
          ∃ z∈T, tokensRelation H d (a,b) z := by
        refine ⟨.inr (.inl (blockAt H a,e)),?_,rfl,hm,ho,he,hd⟩
        simp only [T,Finset.inr_mem_disjSum,Finset.inl_mem_disjSum,dropTokens,
          Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,Finset.mem_range]
        exact ⟨⟨⟨hlo,hm'⟩,hE⟩,drop_band hab hv₁ hm ho he hd⟩
      rcases hD with h|h
      · exact tag 0 (by decide) (by simpa using h)
      · exact tag 1 (by decide) h
    · refine ⟨.inr (.inr (blockAt H a)),?_,rfl,hu,hd⟩
      simp only [T,Finset.inr_mem_disjSum,boundaryTokens,Finset.mem_filter,Finset.mem_Icc]
      refine ⟨⟨hlo,hhi₁⟩,?_⟩
      rw [←hm]
      exact boundary_dvd hv₁ hm hu he hd
  · intro x hx y hy z h h'
    obtain ⟨ha,_,_,hv,_⟩ := valid x hx
    have hm := blockAt_mono H ha.le
    have hv' : low (blockAt H x.1)≤H := by dsimp [low] at *; omega
    exact tags_unique ha (valid y hy).1 hv' z h h'

end OMA.QuotaConstruction

namespace OMA.QuotaConstruction

theorem gap_at_most {H t : ℕ} (hv : low (blockAt H t)≤H) :
    regularPoint H (t+1) ≤ regularPoint H t + H := by
  obtain ⟨he,hu⟩ := local_address H t
  let m := blockAt H t
  let u := localIndex H t
  change t=startTime H m+u at he
  change u < span H m at hu
  conv_lhs => rw [he,Nat.add_assoc]
  conv_rhs => rw [he]
  rw [coord_at H m (u+1) hu, coord_at H m u hu.le]
  have hr : u/2 ≤ H-low m := by dsimp [span] at hu; omega
  rcases (show u%2=0 ∨ u%2=1 by omega) with h|h
  · have x : u=2*(u/2) := by omega
    conv_lhs => rw [x,rising_gap]
    conv_rhs => rw [x]
    change low m≤H at hv
    omega
  · have x : u=2*(u/2)+1 := by omega
    have hq : u/2 ≤ H := hr.trans (Nat.sub_le _ _)
    conv_lhs => rw [x,falling_gap _ _ _ hq]
    conv_rhs => rw [x]
    omega

theorem upper_windows {p : ℕ→ℕ} {N H : ℕ} (h : ∀ q<N, p (q+1) ≤ p q+H)
    (a l : ℕ) (hb : a+l≤N) : p (a+l) ≤ p a + l*H := by
  induction l with
  | zero => simp
  | succ l ih =>
    have he := h (a+l) (by omega)
    have h' := ih (by omega)
    rw [Nat.succ_mul,←Nat.add_assoc]
    omega

theorem piece_bound {H base N d lo hi trim : ℕ} (hH : 0<H) (hd : 0<d)
    (band : ∀ t<N, lo≤blockAt H (base+t) ∧ blockAt H (base+t)≤hi ∧
      low (blockAt H (base+t))≤H ∧ (blockAt H (base+t)=0 → trim≤rank H (base+t))) :
    representations (fun t => regularPoint H (base+t)) N d ≤
      2*(2*(d/(H+1))+2-((d-1)/H+1)) +
      ((flatTokens H d lo hi trim).card + (dropTokens H d lo hi).card +
       (boundaryTokens H d lo hi).card) := by
  classical
  let p := fun t => regularPoint H (base+t)
  have hp : StrictMono p := fun a b h => (regular_strict H) (Nat.add_lt_add_left h base)
  have hstep (q : ℕ) (hq : q+2≤N) : H+1 ≤ p (q+2)-p q := by
    have hv := (band q (by omega)).2.2.1
    have hn := (jump_bounds hv).1
    dsimp [jump,low] at hn
    change H+1 ≤ regularPoint H (base+(q+2))-regularPoint H (base+q)
    rw [←Nat.add_assoc]
    omega
  have hgap (q : ℕ) (hq : q<N) : p (q+1)≤p q+H := by
    have hh := gap_at_most (band q hq).2.2.1
    simpa only [p,Nat.add_assoc] using hh
  have hin (a b : ℕ) (_ : a≤N) (hb : b≤N) (h : p b-p a=d) :
      (d-1)/H+1 ≤ b-a ∧ b-a≤2*(d/(H+1))+1 := by
    have hab : a ≤ b := by
      by_contra! hh
      have := hp.monotone hh.le
      omega
    have he : a+(b-a)=b := by omega
    have hmax := upper_windows hgap a (b-a) (by omega)
    rw [he] at hmax
    have hq : (d-1)/H < b-a := (Nat.div_lt_iff_lt_mul hH).mpr (by omega)
    exact ⟨by omega,length_bound hp.monotone (by omega) hstep _ _ _ hab hb h⟩
  have comp := comparison_range hp hd (Nat.zero_lt_succ _) hin
  let A := (((Finset.range (N-1)) ×ˢ (Finset.range (N-1))).filter (fun z =>
    z.1<z.2 ∧ d≤p z.2-p z.1 ∧ p (z.2+2)-p (z.1+2) ≤ d))
  let emb : (ℕ×ℕ) ↪ (ℕ×ℕ) := ⟨fun z => (base+z.1,base+z.2), by
    rintro ⟨a,b⟩ ⟨x,y⟩ e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (by omega) (by omega)⟩
  have tally := regular_tally (H:=H) (d:=d) (lo:=lo) (hi:=hi) (trim:=trim) (A.map emb) (by
    intro y hy
    obtain ⟨⟨a,b⟩,hx,rfl⟩ := Finset.mem_map.mp hy
    simp only [A,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hx
    obtain ⟨⟨ha,hb⟩,hab,x₁,x₂⟩ := hx
    change base+a < base+b ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    have ea := band a (by omega)
    have eb := band b (by omega)
    refine ⟨by omega,ea.1,eb.2.1,eb.2.2.1,ea.2.2.2,x₁,?_⟩
    change regularPoint H (base+b+2)-regularPoint H (base+a+2)≤d
    simpa only [p,Nat.add_assoc] using x₂)
  rw [Finset.card_map] at tally
  change weakCrossings p N d ≤ _ at tally
  exact comp.trans (Nat.add_le_add_left tally _)

end OMA.QuotaConstruction

namespace OMA.QuotaConstruction













private theorem filtered_product {α β : Type*} (S : Finset α) (T : Finset β)
    (P : α×β → Prop) [DecidablePred P] :
    ((S×ˢT).filter P).card = ∑ s ∈ S, (T.filter (fun t => P (s,t))).card := by
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter,Finset.sum_product]

theorem flat_num (H d lo hi trim : ℕ) :
    (flatTokens H d lo hi trim).card=flatBound H d lo hi trim := by
  classical
  unfold flatTokens flatBound
  rw [filtered_product]
  apply Finset.sum_congr rfl
  intro s hs
  by_cases h : s∣d
  · rw [if_pos h]
    let a := if s≤H+2 then trim else 0
    let b := H-lowerGap H s+1-d/s
    have e : (Finset.range (H+1)).filter (fun t =>
      s∣d ∧ (s≤H+2 → trim≤t) ∧ t+d/s ≤ H-lowerGap H s) = Finset.Ico a b := by
      ext t
      simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico,h,true_and]
      dsimp [a,b]
      generalize d/s=q
      have hw := Nat.sub_le H (lowerGap H s)
      split_ifs <;> omega
    change ((Finset.range (H+1)).filter (fun t =>
      s∣d ∧ (s≤H+2 → trim≤t) ∧ t+d/s ≤ H-lowerGap H s)).card = _
    rw [e,Nat.card_Ico]
  · simp [h]

theorem drop_test (H i D : ℕ) (hs : 0<H+i) : allowedDrop H i D ↔ dropTest H i D := by
  simp only [allowedDrop,dropTest,decide_eq_true_eq]
  constructor
  · rintro ⟨h,hp,h₁,h₂⟩
    have hb := (Nat.le_div_iff_mul_le hs).mpr h₂
    exact ⟨hp.trans_le hb,h₁.trans (Nat.mul_le_mul_right _ hb)⟩
  · rintro ⟨hp,h₁⟩
    exact ⟨_,hp,h₁,Nat.div_mul_le_self _ _⟩

theorem drop_num (H d lo hi : ℕ) :
    (dropTokens H d lo hi).card=dropBound H d lo hi := by
  classical
  unfold dropTokens dropBound
  rw [filtered_product]
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  ext e
  simp only [Finset.mem_filter,Finset.mem_range]
  rw [drop_test H (low m) (d+e) (by dsimp [low]; omega)]

theorem piece_envelope {H base N d lo hi trim : ℕ} (hH : 0<H) (hd : 0<d)
    (band : ∀ t<N, lo≤blockAt H (base+t) ∧ blockAt H (base+t)≤hi ∧
      low (blockAt H (base+t))≤H ∧ (blockAt H (base+t)=0 → trim≤rank H (base+t))) :
    representations (fun t => regularPoint H (base+t)) N d ≤ regularBound H d lo hi trim := by
  have h := piece_bound hH hd band
  rw [flat_num,drop_num] at h
  simpa only [regularBound,boundaryTokens,edgeBound,Nat.add_assoc] using h

end OMA.QuotaConstruction

namespace OMA.QuotaConstruction

def join (p : ℕ→ℕ) (N : ℕ) (q : ℕ→ℕ) (t : ℕ) :=
  if t≤N then p t else p N+(q (t-N)-q 0)

theorem join_left {p q : ℕ→ℕ} {N t : ℕ} (h : t≤N) : join p N q t=p t := by
  simp [join,h]

theorem join_right {p q : ℕ→ℕ} (N t : ℕ) :
    join p N q (N+t) = p N+(q t-q 0) := by
  cases t <;> simp [join]

theorem join_mono {p q : ℕ→ℕ} (hp : StrictMono p) (hq : StrictMono q) (N : ℕ) :
    StrictMono (join p N q) := by
  apply strictMono_nat_of_lt_succ
  intro t
  by_cases h : t<N
  · rw [join_left h.le,join_left h]
    exact hp (Nat.lt_succ_self _)
  · have e : t=N+(t-N) := by omega
    have e' : t+1=N+(t-N+1) := by omega
    conv_lhs => rw [e,join_right]
    conv_rhs => rw [e',join_right]
    have h1 := hq.monotone (Nat.zero_le (t-N))
    have h2 : q (t-N)<q (t-N+1) := hq (Nat.lt_succ_self (t-N))
    omega

def rawPairs (p : ℕ→ℕ) (N d : ℕ) :=
  (((Finset.range (N+1)) ×ˢ (Finset.range (N+1))).filter (fun z => p z.2-p z.1=d))

theorem join_count {p q : ℕ→ℕ} {N M K d : ℕ} (hp : StrictMono p) (hq : StrictMono q)
    (hd : 0<d) (hK : 0<K) (hs : ∀ t, t+2≤N → K≤p (t+2)-p t) :
    representations (join p N q) (N+M) d ≤
      representations p N d + representations q M d + (2*(d/K)+1) := by
  classical
  let f := join p N q
  let A := rawPairs f (N+M) d
  let B := rawPairs p N d
  let C := rawPairs q M d
  let T := B.disjSum (C.disjSum (Finset.range (2*(d/K)+1)))
  have ht : T.card = representations p N d + representations q M d + (2*(d/K)+1) := by
    simp [T,B,C,representations,rawPairs,Nat.add_assoc]
  rw [←ht]
  change A.card ≤ T.card
  let label : ℕ×ℕ → ((ℕ×ℕ) ⊕ ((ℕ×ℕ) ⊕ ℕ)) := fun x =>
    if x.2≤N then .inl x else if N≤x.1 then .inr (.inl (x.1-N,x.2-N))
    else .inr (.inr (N-x.1-1))
  have mf := join_mono hp hq N
  have facts {a b : ℕ} (hz : (a,b) ∈ A) : a<b ∧ b≤N+M ∧ f b-f a=d := by
    obtain ⟨hc,he⟩ := Finset.mem_filter.mp hz
    obtain ⟨_,hb⟩ := Finset.mem_product.mp hc
    have hb' := Finset.mem_range.mp hb
    have e : f b-f a=d := he
    refine ⟨?_,by simpa using hb',e⟩
    by_contra! h
    have h' : f b≤f a := mf.monotone h
    omega
  apply Finset.card_le_card_of_injOn label
  · rintro ⟨a,b⟩ hz
    obtain ⟨hab,hb,he⟩ := facts hz
    change label (a,b) ∈ T
    dsimp [label]
    by_cases h : b≤N
    · have ha := hab.le.trans h
      simp only [if_pos h,T,Finset.inl_mem_disjSum,B,rawPairs,Finset.mem_filter,
        Finset.mem_product,Finset.mem_range]
      change join p N q b-join p N q a=d at he
      rw [join_left h,join_left ha] at he
      exact ⟨⟨by omega,by omega⟩,he⟩
    · simp only [if_neg h,T]
      by_cases hm : N≤a
      · simp only [if_pos hm,Finset.inr_mem_disjSum,Finset.inl_mem_disjSum,C,rawPairs,Finset.mem_filter,
          Finset.mem_product,Finset.mem_range]
        have ea : N+(a-N)=a := by omega
        have eb : N+(b-N)=b := by omega
        have x := join_right (p:=p) (q:=q) N (a-N)
        have y := join_right (p:=p) (q:=q) N (b-N)
        rw [ea] at x
        rw [eb] at y
        have h₁ := hq.monotone (Nat.zero_le (a-N))
        have h₂ := hq.monotone (Nat.zero_le (b-N))
        change join p N q b-join p N q a=d at he
        exact ⟨⟨by omega,by omega⟩,by omega⟩
      · simp only [if_neg hm,Finset.inr_mem_disjSum,Finset.mem_range]
        have ha : a≤N := by omega
        have e₁ : f a=p a := join_left ha
        have e₂ : f N=p N := join_left (le_refl _)
        have h₁ : f N≤f b := mf.monotone (by omega)
        have h₂ := length_bound hp.monotone hK hs a N (p N-p a) ha (le_refl _) rfl
        have h₃ : (p N-p a)/K ≤ d/K := Nat.div_le_div_right (by omega)
        omega
  · rintro ⟨a,b⟩ hx ⟨a',b'⟩ hy eq
    obtain ⟨ha,hb,he⟩ := facts hx
    obtain ⟨ha',hb',he'⟩ := facts hy
    have ea : a=a' := by
      dsimp only [label,Prod.fst,Prod.snd] at eq
      split_ifs at eq <;> simp_all <;> omega
    subst a'
    have h₁ : f a ≤ f b := mf.monotone ha.le
    have h₂ : f a ≤ f b' := mf.monotone ha'.le
    have eb : b=b' := mf.injective (by change f b=f b'; omega)
    exact Prod.ext rfl eb

end OMA.QuotaConstruction

namespace OMA.QuotaConstruction




def triSite (K t : ℕ) := triOff K (t%3)+(t/3)*triStride K (t%3)
def triplePrefix (K j t : ℕ) := if t≤3*j then triSite K t else triSite K (3*j)+(t-3*j)

theorem tri_site0 (K u : ℕ) : triSite K (3*u)=u*(2*K) := by simp [triSite,triOff,triStride]
theorem tri_site1 (K u : ℕ) : triSite K (3*u+1)=1+u*(2*K+1) := by
  have q : (3*u+1)/3=u := by omega
  have r : (3*u+1)%3=1 := by omega
  simp [triSite,triOff,triStride,q,r]
theorem tri_site2 (K u : ℕ) : triSite K (3*u+2)=1+K+u*(2*K+1) := by
  have q : (3*u+2)/3=u := by omega
  have r : (3*u+2)%3=2 := by omega
  simp [triSite,triOff,triStride,q,r]

theorem tri_inc {K j t : ℕ} (hj : j<K) (ht : t<3*j) : triSite K t<triSite K (t+1) := by
  have q : t/3<j := by omega
  let u := t/3
  have hq : u<j := q
  rcases (show t=3*u ∨ t=3*u+1 ∨ t=3*u+2 by dsimp [u]; omega) with h|h|h
  · rw [h,tri_site0,tri_site1]
    nlinarith
  · rw [h,tri_site1,tri_site2]
    omega
  · rw [h,tri_site2,show 3*u+2+1=3*(u+1) by omega,tri_site0]
    nlinarith

theorem prefix_strict {K j : ℕ} (hj : j<K) : StrictMono (triplePrefix K j) := by
  apply strictMono_nat_of_lt_succ
  intro t
  by_cases h : t<3*j
  · simpa only [triplePrefix,if_pos h.le,if_pos (show t+1≤3*j by omega)] using tri_inc hj h
  · by_cases e : t=3*j
    · subst t; simp [triplePrefix]
    · have h₁ : ¬t≤3*j := by omega
      have h₂ : ¬t+1≤3*j := by omega
      simp only [triplePrefix,if_neg h₁,if_neg h₂]
      omega

theorem tri_pairgap {K j t : ℕ} (hj : j<K) (ht : t+2≤3*j) :
    K ≤ triplePrefix K j (t+2)-triplePrefix K j t := by
  simp only [triplePrefix,if_pos ht,if_pos (show t≤3*j by omega)]
  let u := t/3
  have hr : u<j := by dsimp [u]; omega
  rcases (show t=3*u ∨ t=3*u+1 ∨ t=3*u+2 by dsimp [u]; omega) with h|h|h
  · rw [h,tri_site0,tri_site2]
    have e : u*(2*K+1)=u*(2*K)+u := by ring
    omega
  · rw [h,tri_site1,show 3*u+1+2=3*(u+1) by omega,tri_site0]
    have e : (u+1)*(2*K)=2*K+u*(2*K) := by ring
    have e' : u*(2*K+1)=u*(2*K)+u := by ring
    omega
  · rw [h,tri_site2,show 3*u+2+2=3*(u+1)+1 by omega,tri_site1]
    have e : (u+1)*(2*K+1)=(2*K+1)+u*(2*K+1) := by ring
    omega

private theorem neighboring_ap {S a b a' b' U V : ℕ} (hS : 0<S)
    (hb : b<S) (hb' : b'<S) (h : U+a*S=V+b*(S+1))
    (h' : U+a'*S=V+b'*(S+1)) : a=a' ∧ b=b' := by
  have p : U%S=(V+b)%S := by
    have e : U+a*S=(V+b)+b*S := by nlinarith
    simpa using congrArg (fun t : ℕ => t%S) e
  have p' : U%S=(V+b')%S := by
    have e : U+a'*S=(V+b')+b'*S := by nlinarith
    simpa using congrArg (fun t : ℕ => t%S) e
  have he := Nat.ModEq.add_left_cancel' V (show V+b ≡ V+b' [MOD S] from p.symm.trans p')
  have he' : b=b' := by
    change b%S=b'%S at he
    simpa [Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hb'] using he
  subst b'
  have he' : a*S=a'*S := by omega
  exact ⟨Nat.eq_of_mul_eq_mul_right hS he',rfl⟩





end OMA.QuotaConstruction

namespace OMA.QuotaConstruction

private theorem index_size {j t : ℕ} (h : t≤3*j) : t/3 < triSize j (t%3) := by
  unfold triSize
  split_ifs <;> omega

private theorem cell_cover {K j a b d : ℕ} (hK : 0<K) (hD : K+1≤d) (hb : b≤3*j)
    (he : d+triSite K a=triSite K b) :
    (if triStride K (a%3)=triStride K (b%3) then a/3 else 0) <
      cellCap K j d (a%3) (b%3) := by
  unfold cellCap
  by_cases hs : triStride K (a%3)=triStride K (b%3)
  · simp only [if_pos hs]
    let S := triStride K (a%3)
    let U := triOff K (a%3)
    let V := triOff K (b%3)
    have hv : V≤K+1 := by
      dsimp [V,triOff]
      rcases (show b%3=0 ∨ b%3=1 ∨ b%3=2 by omega) with h|h|h <;> simp [h,Nat.add_comm]
    have hS : 0<S := by dsimp [S,triStride]; split <;> omega
    have eq : (d+U-V)+(a/3)*S=(b/3)*S := by
      change d+(U+(a/3)*S)=V+(b/3)*triStride K (b%3) at he
      rw [←hs] at he
      change d+(U+(a/3)*S)=V+(b/3)*S at he
      omega
    have hdv : S∣d+U-V := Nat.dvd_of_mod_eq_zero (by
      have e := congrArg (fun z : ℕ => z%S) eq
      simpa using e)
    change a/3 < if S∣d+U-V then triSize j (b%3)-(d+U-V)/S else 0
    rw [if_pos hdv]
    have hq := congrArg (fun z : ℕ => z/S) eq
    simp only [Nat.add_mul_div_right _ _ hS, Nat.mul_div_cancel _ hS] at hq
    have hb' := index_size hb
    omega
  · simp [hs]

private theorem cell_unique {K j d a b a' b' : ℕ} (hj : j<K)
    (ha : a≤3*j) (hb : b≤3*j) (ha' : a'≤3*j) (hb' : b'≤3*j)
    (e : d+triSite K a=triSite K b) (e' : d+triSite K a'=triSite K b')
    (hr : a%3=a'%3) (hs : b%3=b'%3)
    (hrank : (if triStride K (a%3)=triStride K (b%3) then a/3 else 0) =
      (if triStride K (a'%3)=triStride K (b'%3) then a'/3 else 0)) :
    a=a' ∧ b=b' := by
  rw [←hr,←hs] at hrank
  simp only [triSite,←hr,←hs] at e e'
  have pos (r : ℕ) : 0 < triStride K r := by dsimp [triStride]; split <;> omega
  by_cases h : triStride K (a%3)=triStride K (b%3)
  · simp only [if_pos h] at hrank
    have ea : a=a' := by omega
    subst a'
    have he : (b/3)*triStride K (b%3)=(b'/3)*triStride K (b%3) := by omega
    have hq := Nat.eq_of_mul_eq_mul_right (pos _) he
    exact ⟨rfl,by omega⟩
  · have s : 0<2*K := by omega
    have eqA : (d+triOff K (a%3))+(a/3)*triStride K (a%3) =
        triOff K (b%3)+(b/3)*triStride K (b%3) := by omega
    have eqB : (d+triOff K (a%3))+(a'/3)*triStride K (a%3) =
        triOff K (b%3)+(b'/3)*triStride K (b%3) := by omega
    by_cases hz : a%3=0
    · have hp : b%3≠0 := by intro ht; exact h (by simp [hz,ht])
      simp only [triStride,if_pos hz,if_neg hp] at eqA eqB
      have h₁ : b/3<2*K := by omega
      have h₂ : b'/3<2*K := by omega
      obtain ⟨ea,eb⟩ := neighboring_ap s h₁ h₂ eqA eqB
      exact ⟨by omega,by omega⟩
    · have hp : b%3=0 := by by_contra h'; exact h (by simp [triStride,hz,h'])
      simp only [triStride,if_neg hz,if_pos hp] at eqA eqB
      have h₁ : a/3<2*K := by omega
      have h₂ : a'/3<2*K := by omega
      obtain ⟨eb,ea⟩ := neighboring_ap s h₁ h₂ eqA.symm eqB.symm
      exact ⟨by omega,by omega⟩

theorem prefix_count {K j d : ℕ} (hj : j<K) (hD : K+1≤d) :
    representations (triplePrefix K j) (3*j) d ≤ prefixBound K j d := by
  classical
  let byLast (r : ℕ) := (Finset.range 3).sigma (fun s => Finset.range (cellCap K j d r s))
  let T := (Finset.range 3).sigma byLast
  have ht : T.card = prefixBound K j d := by simp [T,byLast,prefixBound,Finset.card_sigma]
  rw [←ht]
  let f : (ℕ×ℕ) → Σ _ : ℕ, Σ _ : ℕ, ℕ := fun x =>
    ⟨x.1%3,x.2%3,if triStride K (x.1%3)=triStride K (x.2%3) then x.1/3 else 0⟩
  change (rawPairs (triplePrefix K j) (3*j) d).card ≤ _
  have facts {a b : ℕ} (hx : (a,b)∈rawPairs (triplePrefix K j) (3*j) d) :
      a≤3*j ∧ b≤3*j ∧ d+triSite K a=triSite K b := by
    obtain ⟨⟨ha,hb⟩,he⟩ := (show (a<3*j+1 ∧ b<3*j+1) ∧
      triplePrefix K j b-triplePrefix K j a=d by simpa [rawPairs] using hx)
    have ap : a ≤ 3*j := by omega
    have bp : b ≤ 3*j := by omega
    rw [triplePrefix,if_pos bp,triplePrefix,if_pos ap] at he
    exact ⟨ap,bp,by omega⟩
  apply Finset.card_le_card_of_injOn f
  · rintro ⟨a,b⟩ hx
    obtain ⟨_,hb,he⟩ := facts hx
    change f (a,b) ∈ T
    simp only [f,T,Finset.mem_sigma,byLast,Finset.mem_range]
    exact ⟨by omega,by omega,cell_cover (by omega) hD hb he⟩
  · rintro ⟨a,b⟩ hx ⟨a',b'⟩ hy eq
    obtain ⟨ha,hb,he⟩ := facts hx
    obtain ⟨ha',hb',he'⟩ := facts hy
    have hh := congrArg (fun z => (z.1,z.2.1,z.2.2)) eq
    simp only [f,Prod.mk.injEq] at hh
    obtain ⟨ep,eq'⟩ := cell_unique hj ha hb ha' hb' he he' hh.1 hh.2.1 hh.2.2
    exact Prod.ext ep eq'

end OMA.QuotaConstruction

namespace OMA.QuotaConstruction

def rowTime (H r : ℕ) := ∑ t ∈ Finset.range r, (H-t)
def rowMass (H r : ℕ) := ∑ t ∈ Finset.range r, ∑ g ∈ Finset.Icc (t+1) H, g

theorem even_time {H m : ℕ} (h : 2*m≤H+1) : rowTime H (2*m)=startTime H m := by
  induction m with
  | zero => simp [rowTime,startTime]
  | succ m ih =>
    have ih' := ih (by omega)
    rw [show 2*(m+1)=2*m+1+1 by omega]
    simp only [rowTime,Finset.sum_range_succ] at ih' ⊢
    rw [ih',startTime]
    dsimp [span,low]
    omega

theorem odd_time {H m : ℕ} (h : 2*m+1≤H+1) :
    rowTime H (2*m+1)=startTime H m+(H-2*m) := by
  have e := even_time (H:=H) (m:=m) (by omega)
  simpa only [rowTime,Finset.sum_range_succ,e] using congrArg (fun x => x+(H-2*m)) e

theorem double_range_sum (i H : ℕ) (hi : i≤H+1) :
    2*(∑ g ∈ Finset.Icc i H, g) = (H+1-i)*(H+i) := by
  induction H with
  | zero =>
    interval_cases i <;> decide
  | succ H ih =>
    by_cases inc : i≤H+1
    · rw [Finset.sum_Icc_succ_top inc]
      have e := ih inc
      have q : H+1+1-i=(H+1-i)+1 := by omega
      have e' : H+1=i+(H+1-i) := by omega
      rw [q]
      nlinarith
    · have h : H+2=i := by omega
      have he : Finset.Icc i (H+1)=∅ := Finset.Icc_eq_empty_of_lt (by omega)
      rw [he,Finset.sum_empty]
      simp [←h]

theorem mid_mass {H m : ℕ} (hv : low m≤H) :
    site H (low m) (H-2*m) = ∑ g ∈ Finset.Icc (low m) H, g := by
  let T := H-2*m
  have et : H=2*m+T := by dsimp [T,low] at *; omega
  have sum := double_range_sum (low m) H (by omega)
  have hh : H+1-low m=T := by dsimp [low,T]; omega
  rw [hh] at sum
  change site H (low m) T = _
  have eh : T=2*(T/2)+T%2 := by omega
  rcases (show T%2=0 ∨ T%2=1 by omega) with hp|hp
  · have e : T=2*(T/2) := by omega
    conv_lhs => rw [e,site_even]
    nlinarith [congrArg (fun z => z*(H+low m)) e]
  · have e : T=2*(T/2)+1 := by omega
    conv_lhs => rw [e,site_odd]
    dsimp [low] at *
    nlinarith [congrArg (fun z => z*(H+(2*m+1))) e]

theorem full_mass {H m : ℕ} (hv : low m≤H) :
    site H (low m) (span H m) =
      (∑ g ∈ Finset.Icc (low m) H, g) + ∑ g ∈ Finset.Icc (low m+1) H, g := by
  have a := double_range_sum (low m) H (by omega)
  have b := double_range_sum (low m+1) H (by omega)
  have c : H+1-low m = (H-low m)+1 := by omega
  have e : H+1-(low m+1)=H-low m := by omega
  rw [c] at a
  rw [e] at b
  change site H (low m) (2*(H-low m)+1)=_
  rw [site_odd]
  have h : H=H-low m+low m := by omega
  nlinarith

theorem even_mass {H m : ℕ} (h : 2*m≤H+1) : rowMass H (2*m)=startPoint H m := by
  induction m with
  | zero => simp [rowMass,startPoint]
  | succ m ih =>
    have ih' := ih (by omega)
    have hv : low m≤H := by dsimp [low]; omega
    rw [show 2*(m+1)=2*m+1+1 by omega]
    simp only [rowMass,Finset.sum_range_succ] at ih' ⊢
    rw [ih', startPoint, full_mass hv]
    simp [low,Nat.add_assoc]

theorem point_row {H r : ℕ} (hr : r≤H) :
    regularPoint H (rowTime H r) = rowMass H r := by
  obtain he|ho := (show r=2*(r/2) ∨ r=2*(r/2)+1 by omega)
  · conv_lhs => rw [he,even_time (by omega)]
    conv_rhs => rw [he,even_mass (by omega)]
    have e := coord_at H (r/2) 0 (Nat.zero_le _)
    simpa [site] using e
  · let m := r/2
    change r=2*m+1 at ho
    have hv : low m≤H := by dsimp [low]; omega
    have ht := odd_time (H:=H) (m:=m) (by omega)
    have hm := even_mass (H:=H) (m:=m) (by omega)
    have hx : H-2*m ≤ span H m := by dsimp [span,low]; dsimp [low] at hv; omega
    rw [ho,ht,coord_at H m _ hx,mid_mass hv,←hm]
    simp [rowMass,Finset.sum_range_succ,low]

end OMA.QuotaConstruction

namespace OMA.QuotaConstruction

theorem rowTime_mono (H : ℕ) : Monotone (rowTime H) := by
  apply monotone_nat_of_le_succ
  intro r
  simp [rowTime,Finset.sum_range_succ]

theorem rowTime_next {H r : ℕ} (hr : r≤H+1) :
    rowTime (H+1) r=rowTime H r + r := by
  induction r with
  | zero => simp [rowTime]
  | succ r ih =>
    have e := ih (by omega)
    simp only [rowTime,Finset.sum_range_succ] at e ⊢
    omega

theorem rowMass_next {H r : ℕ} (hr : r≤H+1) :
    rowMass (H+1) r=rowMass H r + r*(H+1) := by
  induction r with
  | zero => simp [rowMass]
  | succ r ih =>
    have e := ih (by omega)
    simp only [rowMass,Finset.sum_range_succ] at e ⊢
    rw [Finset.sum_Icc_succ_top (show r+1≤H+1 by omega),e,Nat.succ_mul]
    omega

theorem time_total (H : ℕ) : rowTime H H=∑ d ∈ Finset.range (H+1), d := by
  induction H with
  | zero => simp [rowTime]
  | succ H ih =>
    have hx := rowTime_next (H:=H) (r:=H) (by omega)
    have e : rowTime (H+1) (H+1)=rowTime (H+1) H+1 := by
      simp [rowTime,Finset.sum_range_succ]
    rw [e]
    rw [hx,ih,Finset.sum_range_succ (f:=fun d : ℕ => d) (n:=H+1)]
    omega

theorem mass_total (H : ℕ) : rowMass H H=∑ d ∈ Finset.range (H+1), d*d := by
  induction H with
  | zero => simp [rowMass]
  | succ H ih =>
    have hx := rowMass_next (H:=H) (r:=H) (by omega)
    have e : rowMass (H+1) (H+1)=rowMass (H+1) H + (H+1) := by
      simp [rowMass,Finset.sum_range_succ]
    rw [e,hx,ih,Finset.sum_range_succ (f:=fun d : ℕ =>d*d) (n:=H+1)]
    ring

theorem row_band {H a b t : ℕ} (ha : a≤b) (hb : b≤H)
    (ht : rowTime H a ≤ t) (ht' : t<rowTime H b) :
    a/2≤blockAt H t ∧ blockAt H t≤(b-1)/2 ∧ low (blockAt H t)≤H := by
  have hz : 0<b := by
    by_contra! he
    have he' : b=0 := by omega
    simp [he',rowTime] at ht'
  have hl : startTime H (a/2) ≤ t := by
    rw [←even_time (by omega)]
    exact ((rowTime_mono H) (by omega)).trans ht
  have hu : t < startTime H ((b-1)/2+1) := by
    rw [←even_time (by omega)]
    exact ht'.trans_le ((rowTime_mono H) (by omega))
  have e := time_le (H:=H) (t:=t)
  have f : t < startTime H (blockAt H t+1) := Nat.find_spec (has_block H t)
  have l : a/2≤blockAt H t := by
    by_contra! hm
    have := (time_strict H).monotone (show blockAt H t+1≤a/2 by omega)
    omega
  have u : blockAt H t≤(b-1)/2 := by
    by_contra! hm
    have := (time_strict H).monotone (show (b-1)/2+1≤blockAt H t by omega)
    omega
  refine ⟨l,u,?_⟩
  dsimp [low]
  omega

end OMA.QuotaConstruction

namespace OMA.QuotaConstruction

def shift (p : ℕ→ℕ) (base t : ℕ) := p (base+t)

def construction (H j : ℕ) : ℕ→ℕ :=
  if 2*j<H+1 then
    join (triplePrefix (H+1) j) (3*j) (shift (regularPoint H) (2*j))
  else
    join (regularPoint (H+1)) (rowTime (H+1) j) (shift (regularPoint H) (rowTime H j))

def totalGaps (H j : ℕ) := rowTime H H+j
def totalDiameter (H j : ℕ) := rowMass H H+j*(H+1)

theorem shift_strict {p : ℕ→ℕ} (h : StrictMono p) (a : ℕ) : StrictMono (shift p a) :=
  fun _ _ hh => h (Nat.add_lt_add_left hh a)

theorem construction_strict (H j : ℕ) : StrictMono (construction H j) := by
  unfold construction
  split
  · exact join_mono (prefix_strict (by omega)) (shift_strict (regular_strict H) _) _
  · exact join_mono (regular_strict _) (shift_strict (regular_strict H) _) _

theorem regular_zero (H : ℕ) : regularPoint H 0=0 := by
  have e := coord_at H 0 0 (Nat.zero_le _)
  simpa [site,startTime,startPoint] using e

theorem construction_zero (H j : ℕ) : construction H j 0=0 := by
  unfold construction
  split <;> rw [join_left (Nat.zero_le _)]
  · simp [triplePrefix,triSite,triOff]
  · exact regular_zero _

theorem time_extend (H : ℕ) : rowTime H (H+1)=rowTime H H := by
  simp [rowTime,Finset.sum_range_succ]

theorem mass_extend (H : ℕ) : rowMass H (H+1)=rowMass H H := by
  simp [rowMass,Finset.sum_range_succ]

theorem point_row' {H r : ℕ} (hr : r≤H+1) : regularPoint H (rowTime H r)=rowMass H r := by
  by_cases hl : r≤H
  · exact point_row hl
  · have he : r=H+1 := by omega
    rw [he,time_extend,mass_extend,point_row (le_refl H)]

theorem small_cut {H j : ℕ} (h : 2*j<H+1) (hH : 0<H) :
    2*j≤rowTime H H ∧ regularPoint H (2*j)=j*(H+1) := by
  have hrow : H≤rowTime H H := by
    have hr := (rowTime_mono H) (show 1≤H by omega)
    simpa [rowTime] using hr
  have hu : 2*j ≤ span H 0 := by dsimp [span,low]; omega
  have hpos := coord_at H 0 (2*j) hu
  exact ⟨by omega, by simpa [startTime,startPoint,low] using hpos⟩

theorem construction_end {H j : ℕ} (hH : 0<H) (hj : j≤H+1) :
    construction H j (totalGaps H j)=totalDiameter H j := by
  unfold construction totalGaps totalDiameter
  split
  next small =>
    obtain ⟨hc,he⟩ := small_cut small hH
    have total : rowTime H H+j=3*j+(rowTime H H-2*j) := by omega
    rw [total,join_right]
    have hz : triplePrefix (H+1) j (3*j)=j*(2*(H+1)) := by simp [triplePrefix,tri_site0]
    have ein : 2*j+(rowTime H H-2*j)=rowTime H H := by omega
    have hle := (regular_strict H).monotone hc
    rw [he, point_row (le_refl H)] at hle
    simp only [hz,shift,ein,Nat.add_zero,he,point_row (le_refl H)]
    have e : j*(2*(H+1))=2*(j*(H+1)) := by ring
    omega
  next =>
    have e₁ := rowTime_next (H:=H) (r:=j) hj
    have e₂ := rowMass_next (H:=H) (r:=j) hj
    have hc : rowTime H j≤rowTime H H := by
      rw [←time_extend H]
      exact rowTime_mono H hj
    have hsum : rowTime H H+j=rowTime (H+1) j+(rowTime H H-rowTime H j) := by omega
    have he : rowTime H j+(rowTime H H-rowTime H j)=rowTime H H := by omega
    have hle := (regular_strict H).monotone hc
    rw [point_row' hj,point_row (le_refl H)] at hle
    rw [hsum,join_right]
    simp only [shift,he,Nat.add_zero,point_row hj,point_row (le_refl H),point_row' hj,e₂]
    omega

end OMA.QuotaConstruction

namespace OMA.QuotaConstruction



theorem rep_congr {p q : ℕ→ℕ} {N d : ℕ} (he : ∀ t≤N, p t=q t) :
    representations p N d=representations q N d := by
  unfold representations
  congr 1
  ext z
  simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  by_cases h : z.1≤N ∧ z.2≤N
  · rw [he _ h.1, he _ h.2]
  · omega

theorem construction_envelope {H j d : ℕ} (hH : 0<H) (hj : j≤H+1) (hD : H+2≤d) :
    representations (construction H j) (totalGaps H j) d ≤ envelope H j d := by
  have hd : 0<d := by omega
  unfold construction totalGaps envelope
  by_cases small : 2*j<H+1
  · simp only [if_pos small]
    obtain ⟨hc,_⟩ := small_cut small hH
    let M := rowTime H H-2*j
    have he : rowTime H H+j=3*j+M := by dsimp [M]; omega
    rw [he]
    have hjoin := join_count (N:=3*j) (M:=M) (d:=d)
      (prefix_strict (show j<H+1 by omega)) (shift_strict (regular_strict H) (2*j))
      hd (by omega : 0<H+1) (fun t ht => tri_pairgap (by omega : j<H+1) ht)
    have hpre := prefix_count (K:=H+1) (j:=j) (d:=d) (by omega) hD
    have hpost := piece_envelope (H:=H) (base:=2*j) (N:=M) (d:=d) (lo:=0) (hi:=(H-1)/2)
      (trim:=j) hH hd (by
      intro t ht
      have hhi : 2*j+t < rowTime H H := by dsimp [M] at ht; omega
      have hband := row_band (H:=H) (a:=0) (b:=H) (t:=2*j+t)
        (Nat.zero_le _) (le_refl _) (by simp [rowTime]) hhi
      refine ⟨Nat.zero_le _,hband.2.1,hband.2.2,?_⟩
      intro e
      simp only [rank,localIndex,e,startTime,Nat.sub_zero]
      omega)
    change representations (shift (regularPoint H) (2*j)) M d ≤ _ at hpost
    exact hjoin.trans (by omega)
  · simp only [if_neg small]
    let N := rowTime (H+1) j
    have e₁ : N=rowTime H j+j := rowTime_next hj
    have hp := piece_envelope (H:=H+1) (base:=0) (N:=N) (d:=d) (lo:=0) (hi:=(j-1)/2)
      (trim:=0) (by omega) hd (by
      intro t ht
      simp only [Nat.zero_add]
      have band := row_band (H:=H+1) (a:=0) (b:=j) (t:=t) (Nat.zero_le _) hj
        (by simp [rowTime]) ht
      exact ⟨Nat.zero_le _,band.2.1,band.2.2,fun _ => Nat.zero_le _⟩)
    simp only [Nat.zero_add] at hp
    change representations (regularPoint (H+1)) N d ≤ _ at hp
    by_cases hr : j<H
    · rw [if_pos hr]
      let M := rowTime H H-rowTime H j
      have hc := rowTime_mono H hr.le
      have et : rowTime H H+j=N+M := by dsimp [M]; omega
      rw [et]
      have hnext (t : ℕ) (ht : t+2≤N) :
          H+1≤regularPoint (H+1) (t+2)-regularPoint (H+1) t := by
        have hb := row_band (H:=H+1) (a:=0) (b:=j) (t:=t) (Nat.zero_le _) hj
          (by simp [rowTime]) (by change t<N; omega)
        exact (Nat.le_add_right _ _).trans (jump_bounds hb.2.2).1
      have hjoin := join_count (N:=N) (M:=M) (d:=d) (regular_strict (H+1))
        (shift_strict (regular_strict H) (rowTime H j)) hd (by omega : 0<H+1) hnext
      have hpost := piece_envelope (H:=H) (base:=rowTime H j) (N:=M) (d:=d)
        (lo:=j/2) (hi:=(H-1)/2) (trim:=0) hH hd (by
        intro t ht
        have hhi : rowTime H j+t<rowTime H H := by dsimp [M] at ht; omega
        have band := row_band hr.le (le_refl _) (Nat.le_add_right _ t) hhi
        exact ⟨band.1,band.2.1,band.2.2,fun _ => Nat.zero_le _⟩)
      change representations (shift (regularPoint H) (rowTime H j)) M d ≤ _ at hpost
      exact hjoin.trans (by omega)
    · rw [if_neg hr,Nat.add_zero]
      have he : rowTime H j=rowTime H H := by
        rcases (show j=H ∨ j=H+1 by omega) with e|e
        · rw [e]
        · rw [e,time_extend]
      have et : rowTime H H+j=N := by omega
      rw [et]
      apply le_trans (le_of_eq (rep_congr (q:=regularPoint (H+1)) (fun t ht => join_left ht)))
      exact hp

end OMA.QuotaConstruction


namespace OMA.QuotaConstruction

def gapValue (p : ℕ→ℕ) (t : ℕ) := p (t+1)-p t

def rowLabel (H t : ℕ) :=
  low (blockAt H t) + if localIndex H t≤H-low (blockAt H t) then 0 else 1

theorem gap_formula {H t : ℕ} (_hv : low (blockAt H t)≤H) :
    gapValue (regularPoint H) t = if localIndex H t%2=0 then low (blockAt H t)+rank H t
      else H-rank H t := by
  let m := blockAt H t
  let u := localIndex H t
  have ea := index_loc H t
  change t=startTime H m+u at ea
  have hu : u < span H m := index_bounds H t
  change _ = if u%2=0 then low m+u/2 else H-u/2
  unfold gapValue
  conv_lhs => rw [ea,Nat.add_assoc,coord_at H m (u+1) hu,coord_at H m u hu.le]
  rcases (show u%2=0 ∨ u%2=1 by omega) with h|h
  · have e : u=2*(u/2) := by omega
    conv_lhs => rw [e,rising_gap]
    rw [if_pos h]
    omega
  · have e : u=2*(u/2)+1 := by omega
    have ht : u/2≤H := by dsimp [span,low] at hu; omega
    conv_lhs => rw [e,falling_gap H (low m) (u/2) ht]
    rw [if_neg (by omega : u%2≠0)]
    omega

theorem label_bounds {H t : ℕ} (hv : low (blockAt H t)≤H) :
    0 < rowLabel H t ∧ rowLabel H t ≤ gapValue (regularPoint H) t ∧
      gapValue (regularPoint H) t≤H := by
  rw [gap_formula hv]
  have hu := index_bounds H t
  dsimp [span] at hu
  have hp : 0<low (blockAt H t) := by simp [low]
  unfold rowLabel rank
  split_ifs <;> omega

theorem label_time {H t : ℕ} (hv : low (blockAt H t)≤H) :
    rowTime H (rowLabel H t-1) ≤ t ∧ t < rowTime H (rowLabel H t) := by
  let m := blockAt H t
  let u := localIndex H t
  have eu : t=startTime H m+u := index_loc H t
  have hu : u < span H m := index_bounds H t
  change low m≤H at hv
  have even₀ := even_time (H:=H) (m:=m) (by dsimp [low] at hv; omega)
  have middle := odd_time (H:=H) (m:=m) (by dsimp [low] at hv; omega)
  have even₁ := even_time (H:=H) (m:=m+1) (by dsimp [low] at hv; omega)
  change rowTime H ((low m + (if u≤H-low m then 0 else 1))-1) ≤ t ∧
    t<rowTime H (low m+(if u≤H-low m then 0 else 1))
  by_cases h : u≤H-low m
  · simp only [if_pos h,Nat.add_zero]
    have e : low m-1=2*m := by simp [low]
    rw [e,even₀]
    change _ ∧ t<rowTime H (2*m+1)
    rw [middle]
    dsimp [low] at hv h
    omega
  · simp only [if_neg h,Nat.add_sub_cancel]
    have e : low m+1=2*(m+1) := by dsimp [low]; omega
    rw [e,even₁,startTime]
    change rowTime H (2*m+1)≤t ∧ _
    rw [middle]
    dsimp [low] at hv h
    omega

theorem label_in_band {H a b t : ℕ} (ha : rowTime H a≤t) (hb : t<rowTime H b)
    (hv : low (blockAt H t)≤H) : a<rowLabel H t ∧ rowLabel H t≤b := by
  obtain ⟨h₁,h₂⟩ := label_time hv
  constructor
  · by_contra! h
    have h' := rowTime_mono H h
    omega
  · by_contra! h
    have h' := rowTime_mono H (show b≤rowLabel H t-1 by omega)
    omega

theorem label_unique {H a b : ℕ} (v₁ : low (blockAt H a)≤H) (v₂ : low (blockAt H b)≤H)
    (he : rowLabel H a=rowLabel H b)
    (hg : gapValue (regularPoint H) a=gapValue (regularPoint H) b) : a=b := by
  rw [gap_formula v₁,gap_formula v₂] at hg
  have ea := index_loc H a
  have eb := index_loc H b
  have ua := index_bounds H a
  have ub := index_bounds H b
  dsimp [span] at ua ub
  have limits (x : ℕ) : 2*blockAt H x+1 ≤ rowLabel H x ∧ rowLabel H x ≤ 2*blockAt H x+2 := by
    unfold rowLabel
    split_ifs <;> dsimp [low] <;> omega
  have hm : blockAt H a=blockAt H b := by
    have h₁ := limits a
    have h₂ := limits b
    omega
  unfold rowLabel at he
  rw [hm] at ea ua v₁ he hg
  unfold rank at hg
  split_ifs at he hg <;> omega

end OMA.QuotaConstruction

namespace OMA.QuotaConstruction

def adjacent (p : ℕ→ℕ) (N d : ℕ) :=
  (Finset.range N).filter (fun t => gapValue p t=d)

theorem adjacent_only {p : ℕ→ℕ} {N d K : ℕ} (hp : StrictMono p) (hd : 0<d) (hdK : d<K)
    (h₂ : ∀ t, t+2≤N → K≤p (t+2)-p t) : representations p N d ≤ (adjacent p N d).card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · rintro ⟨a,b⟩ hx
    obtain ⟨h,e⟩ := Finset.mem_filter.mp hx
    have hb := Finset.mem_range.mp (Finset.mem_product.mp h).2
    change p b-p a=d at e
    have h₁ : a<b := by by_contra! hn; have := hp.monotone hn; omega
    have e' : b=a+1 := by
      by_contra! hn
      have hs := h₂ a (by omega)
      have := hp.monotone (show a+2≤b by omega)
      omega
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (by omega),by simpa [gapValue,←e'] using e⟩
  · rintro ⟨a,b⟩ hx ⟨a',b'⟩ hy h
    change a=a' at h
    subst a'
    have e : p b-p a=d := (Finset.mem_filter.mp hx).2
    have e' : p b'-p a=d := (Finset.mem_filter.mp hy).2
    have eb : b=b' := hp.injective (by omega)
    exact Prod.ext rfl eb

theorem regular_adjacent {H a b d : ℕ} (hab : a≤b) (hb : b≤H) :
    (adjacent (shift (regularPoint H) (rowTime H a)) (rowTime H b-rowTime H a) d).card ≤
      (Finset.Icc (a+1) (min b d)).card := by
  let x (t : ℕ) := rowTime H a+t
  have prop {t : ℕ} (ht : t∈adjacent (shift (regularPoint H) (rowTime H a))
      (rowTime H b-rowTime H a) d) :
      a < rowLabel H (x t) ∧ rowLabel H (x t) ≤ min b d ∧
      low (blockAt H (x t))≤H ∧ gapValue (regularPoint H) (x t)=d := by
    have h := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
    have eg := (Finset.mem_filter.mp ht).2
    have hvalid : x t<rowTime H b := by dsimp [x]; omega
    have hl := row_band hab hb (Nat.le_add_right _ _) hvalid
    have hh := label_in_band (Nat.le_add_right _ _) hvalid hl.2.2
    have e : gapValue (regularPoint H) (x t)=d := by
      simpa only [gapValue,shift,x,Nat.add_assoc] using eg
    have hd := (label_bounds hl.2.2).2.1
    rw [e] at hd
    exact ⟨hh.1,le_min hh.2 hd,hl.2.2,e⟩
  apply Finset.card_le_card_of_injOn (fun t => rowLabel H (x t))
  · intro t ht
    exact Finset.mem_Icc.mpr ⟨(prop ht).1,(prop ht).2.1⟩
  · intro t ht y hy h
    have eq := label_unique (prop ht).2.2.1 (prop hy).2.2.1 h
      ((prop ht).2.2.2.trans (prop hy).2.2.2.symm)
    exact Nat.add_left_cancel eq

theorem join_gap_left {p q : ℕ→ℕ} {N a : ℕ} (h : a<N) :
    gapValue (join p N q) a=gapValue p a := by
  unfold gapValue
  rw [join_left h,join_left h.le]

theorem join_gap_right {p q : ℕ→ℕ} (hq : StrictMono q) (N a : ℕ) :
    gapValue (join p N q) (N+a)=gapValue q a := by
  unfold gapValue
  rw [Nat.add_assoc, join_right,join_right]
  have e₁ := hq.monotone (Nat.zero_le a)
  have e₂ := hq (show a<a+1 by omega)
  omega

theorem join_adjacent {p q : ℕ→ℕ} (hq : StrictMono q) (N M d : ℕ) :
    (adjacent (join p N q) (N+M) d).card ≤ (adjacent p N d).card+(adjacent q M d).card := by
  let t := (adjacent p N d).disjSum (adjacent q M d)
  rw [←Finset.card_disjSum]
  let enc (a : ℕ) : ℕ ⊕ ℕ := if a<N then .inl a else .inr (a-N)
  apply Finset.card_le_card_of_injOn enc
  · intro a ha
    have hn := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have he := (Finset.mem_filter.mp ha).2
    change enc a ∈ (adjacent p N d).disjSum (adjacent q M d)
    by_cases h : a<N
    · simpa only [enc,if_pos h,Finset.inl_mem_disjSum,adjacent,Finset.mem_filter,Finset.mem_range,
        join_gap_left h] using (show a<N ∧ gapValue p a=d from ⟨h,(join_gap_left h).symm.trans he⟩)
    · simp only [enc,if_neg h,Finset.inr_mem_disjSum,adjacent,Finset.mem_filter,Finset.mem_range]
      have e : N+(a-N)=a := by omega
      have hg := join_gap_right (p:=p) hq N (a-N)
      rw [e] at hg
      exact ⟨by omega,hg.symm.trans he⟩
  · intro a _ b _ e
    dsimp only [enc] at e
    split_ifs at e <;> simp_all <;> omega

theorem shift_gap (p : ℕ→ℕ) (s t : ℕ) : gapValue (shift p s) t=gapValue p (s+t) := by
  simp [gapValue,shift,Nat.add_assoc]

theorem gap_local {H m u : ℕ} (hv : low m≤H) (hu : u < span H m) :
    gapValue (regularPoint H) (startTime H m+u) =
    if u%2=0 then low m+u/2 else H-u/2 := by
  have hm := blockAt_of (H:=H) (m:=m) (Nat.le_add_right _ u)
    (show startTime H m+u<startTime H (m+1) by rw [startTime]; omega)
  have h := gap_formula (t:=startTime H m+u) (hm.symm ▸ hv)
  simpa [hm,rank,localIndex] using h

theorem gap_sum {p : ℕ→ℕ} (hp : StrictMono p) (t : ℕ) :
    p (t+2)-p t=gapValue p t+gapValue p (t+1) := by
  have h₁ := hp.monotone (show t≤t+1 by omega)
  have h₂ := hp.monotone (show t+1≤t+1+1 by omega)
  change p (t+1+1) - p t = (p (t+1) - p t) + (p (t+1+1) - p (t+1))
  omega

end OMA.QuotaConstruction

namespace OMA.QuotaConstruction

theorem join_twostep {p q : ℕ→ℕ} {N M K : ℕ} (hp : StrictMono p) (hq : StrictMono q)
    (left : ∀ t, t+2≤N → K≤p (t+2)-p t) (right : ∀ t,t+2≤M → K≤q (t+2)-q t)
    (cross : ∀ t, t+1=N → 0<M → K≤gapValue p t+gapValue q 0) :
    ∀ t, t+2≤N+M → K≤join p N q (t+2)-join p N q t := by
  intro t ht
  by_cases e : t+2≤N
  · rw [join_left e,join_left (by omega : t≤N)]
    exact left t e
  by_cases f : N≤t
  · let u := t-N
    have he : t=N+u := by dsimp [u]; omega
    have re : u+2≤M := by omega
    have H₁ := hq.monotone (Nat.zero_le u)
    have H₂ := hq.monotone (show u≤u+2 by omega)
    rw [he,Nat.add_assoc,join_right,join_right]
    have hr := right u re
    omega
  · have en : t+1=N := by omega
    rw [gap_sum (join_mono hp hq N),join_gap_left (by omega : t<N),en]
    have er := join_gap_right (p:=p) hq N 0
    rw [Nat.add_zero] at er
    rw [er]
    exact cross _ en (by omega)

theorem regular_advance {H t last : ℕ} (ht : t+2≤rowTime H last) (hi : last≤H) :
    H+1≤regularPoint H (t+2)-regularPoint H t := by
  have hv := row_band (H:=H) (a:=0) (b:=last) (t:=t) (Nat.zero_le _) hi
    (by simp [rowTime]) (by omega)
  have e := (jump_bounds hv.2.2).1
  dsimp [jump,low] at e
  omega

theorem regular_shift_advance {H first last t : ℕ} (ht : t+2≤rowTime H last-rowTime H first)
    (hi : last≤H) :
    H+1 ≤ shift (regularPoint H) (rowTime H first) (t+2)-shift (regularPoint H) (rowTime H first) t := by
  have h := regular_advance (t:=rowTime H first+t) (last:=last) (by omega) hi
  simpa only [shift,Nat.add_assoc] using h

theorem middle_seam {H j t : ℕ} (hj : 0<j) (hr : j<H)
    (he : t+1=rowTime (H+1) j) :
    H+1+j ≤ gapValue (regularPoint (H+1)) t +
      gapValue (shift (regularPoint H) (rowTime H j)) 0 := by
  simp only [shift_gap,Nat.add_zero]
  rcases (show j=2*(j/2) ∨ j=2*(j/2)+1 by omega) with ep|op
  · let m := (j-1)/2
    have ej : j=2*(m+1) := by dsimp [m]; omega
    have vl : low m≤H+1 := by dsimp [low]; omega
    have vr : low (m+1)≤H := by dsimp [low]; omega
    have et := even_time (H:=H+1) (m:=m+1) (by omega)
    have et' := even_time (H:=H) (m:=m+1) (by omega)
    rw [ej,et,startTime] at he
    let u := 2*(H+1-low m)
    have h1 : u < span (H+1) m := by dsimp [u,span]; omega
    have e : t=startTime (H+1) m+u := by dsimp [span] at he; dsimp [u]; omega
    rw [e,gap_local vl h1,ej,et']
    have er := gap_local (H:=H) (m:=m+1) (u:=0) vr (by simp [span])
    simp only [Nat.add_zero,Nat.zero_mod,if_true,Nat.zero_div] at er
    simp only [Nat.add_zero,er]
    simp only [u,Nat.mul_mod_right,Nat.mul_div_cancel_left _ (by decide : 0<2),if_true]
    dsimp [low] at *
    omega
  · let m := j/2
    change j=2*m+1 at op
    have v₁ : low m≤H := by dsimp [low]; omega
    have et := odd_time (H:=H+1) (m:=m) (by omega)
    have et' := odd_time (H:=H) (m:=m) (by omega)
    rw [op,et] at he
    let u := H-2*m
    have ea : t=startTime (H+1) m+u := by dsimp [u]; omega
    have h₁ : u < span (H+1) m := by dsimp [u,span,low]; omega
    have h₂ : u < span H m := by dsimp [u,span,low]; omega
    rw [ea,gap_local (v₁.trans (Nat.le_succ _)) h₁,op,et',gap_local v₁ h₂]
    change _ ≤ (if u%2=0 then _ else _) + (if u%2=0 then _ else _)
    dsimp [u,low] at *
    split_ifs <;> omega

theorem little_seam {H j t : ℕ} (hj : 2*j<H+1) (he : t+1=3*j) :
    H+1 ≤ gapValue (triplePrefix (H+1) j) t +
      gapValue (shift (regularPoint H) (2*j)) 0 := by
  have hp : 0<j := by omega
  have hi : t=3*(j-1)+2 := by omega
  have hbound : t≤3*j := by omega
  change _≤ (triplePrefix (H+1) j (t+1)-triplePrefix (H+1) j t)+_
  rw [he]
  simp only [triplePrefix,le_refl,if_true,if_pos hbound]
  rw [tri_site0,hi,tri_site2,shift_gap,Nat.add_zero]
  have hv : low 0≤H := by dsimp [low]; omega
  have hs : 2*j < span H 0 := by dsimp [span,low]; omega
  have eg := gap_local (H:=H) (m:=0) hv hs
  simp only [startTime,Nat.zero_add,Nat.mul_mod_right,Nat.mul_div_cancel_left _ (by decide : 0<2),
    if_true,low,Nat.mul_zero] at eg
  simp only [Nat.add_zero,eg]
  have e : j*(2*(H+1)) = (j-1)*(2*(H+1))+2*(H+1) := by
    rw [←Nat.succ_mul]; congr 1; omega
  have e' : (j-1)*(2*(H+1)+1)=(j-1)*(2*(H+1))+(j-1) := by ring
  omega

end OMA.QuotaConstruction

namespace OMA.QuotaConstruction

theorem regular_adj_zero {H b d : ℕ} (hb : b≤H) :
    (adjacent (regularPoint H) (rowTime H b) d).card ≤ min b d := by
  have h := regular_adjacent (d:=d) (Nat.zero_le b) hb
  have e : shift (regularPoint H) 0=regularPoint H := by funext t; simp [shift]
  simpa [rowTime,e] using h

theorem middle_quota {H j d : ℕ} (hj : j≤H+1) (hj0 : 0<j) (big : H+1≤2*j)
    (hd : 0<d) (hl : d≤H+1) :
    representations (construction H j) (totalGaps H j) d≤d := by
  have e₁ := rowTime_next (H:=H) hj
  let N := rowTime (H+1) j
  let M := rowTime H H-rowTime H j
  have hc : rowTime H j ≤ rowTime H H := by
    rw [←time_extend H]
    exact rowTime_mono H hj
  have tot : totalGaps H j=N+M := by dsimp [totalGaps,N,M]; omega
  have hsuf := shift_strict (regular_strict H) (rowTime H j)
  unfold construction
  rw [if_neg (by omega : ¬2*j<H+1),tot]
  by_cases hr : j<H
  · have tw := join_twostep (N:=N) (M:=M) (K:=H+2) (regular_strict (H+1)) hsuf
        (fun _ h => regular_advance h hj) (fun t ht => ?_) (fun t ht _ => ?_)
    · apply (adjacent_only (join_mono (regular_strict _) hsuf _) hd (by omega : d<H+2) tw).trans
      have h := join_adjacent (p:=regularPoint (H+1)) hsuf N M d
      have l := regular_adj_zero (d:=d) hj
      have r := regular_adjacent (d:=d) hr.le (le_refl H)
      rw [Nat.card_Icc] at r
      change (adjacent (regularPoint (H+1)) N d).card≤_ at l
      change (adjacent _ M d).card≤_ at r
      omega
    · let v := rowTime H j+t
      have bound : v<rowTime H H := by dsimp [M] at ht; dsimp [v]; omega
      have band := row_band hr.le (le_refl H) (Nat.le_add_right _ t) bound
      have jumpLo := (jump_bounds band.2.2).1
      change H+low (blockAt H v)≤regularPoint H (v+2)-regularPoint H v at jumpLo
      change j/2≤blockAt H v ∧ _ at band
      have large : 1≤j/2 := by
        by_contra! h
        omega
      have gap : 2≤low (blockAt H v) := by dsimp [low]; omega
      simpa only [shift,Nat.add_assoc,v] using
        (show H+2 ≤ regularPoint H (v+2)-regularPoint H v by omega)
    · exact (show H+2≤H+1+j by omega).trans (middle_seam hj0 hr ht)
  · have e : M=0 := by
      dsimp [M]
      have h := rowTime_mono H (show H≤j by omega)
      omega
    simp only [e,Nat.add_zero]
    rw [rep_congr (p:=join (regularPoint (H+1)) N (shift (regularPoint H) (rowTime H j))) (q:=regularPoint (H+1)) (N:=N) (fun t ht => join_left ht)]
    have h := adjacent_only (N:=N) (regular_strict (H+1)) hd (by omega : d<H+2)
      (fun _ ht => regular_advance ht hj)
    exact h.trans ((regular_adj_zero hj).trans (min_le_right _ _))

theorem prefix_gap {H j t : ℕ} (small : 2*j<H+1) (ht : t<3*j) :
    gapValue (triplePrefix (H+1) j) t =
      if t%3=0 then 1+t/3 else if t%3=1 then H+1 else H-t/3 := by
  let u := t/3
  have hu : u<j := by dsimp [u]; omega
  have e : u*(2*(H+1)+1)=u*(2*(H+1))+u := by ring
  have e' : (u+1)*(2*(H+1))=u*(2*(H+1))+2*(H+1) := by ring
  simp only [gapValue,triplePrefix,if_pos ht.le,if_pos (show t+1≤3*j by omega)]
  rcases (show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega) with hr|hr|hr
  · have h : t=3*u := by dsimp [u]; omega
    simp only [hr,if_true]
    rw [h,tri_site1,tri_site0]
    change _=1+3*u/3
    omega
  · have h : t=3*u+1 := by dsimp [u]; omega
    simp [hr]
    rw [h,tri_site1,tri_site2]
    omega
  · have h : t=3*u+2 := by dsimp [u]; omega
    simp [hr]
    rw [h,tri_site2,show 3*u+2+1=3*(u+1) by omega,tri_site0]
    omega

theorem small_low {H j d : ℕ} (sml : 2*j<H+1) (hj : 0<j) (hd : 0<d) (hl : d<H+1) :
    representations (construction H j) (totalGaps H j) d≤d := by
  obtain ⟨cut,_⟩ := small_cut sml (by omega)
  let M := rowTime H H-2*j
  have tot : totalGaps H j=3*j+M := by dsimp [totalGaps,M]; omega
  let P := triplePrefix (H+1) j
  let Q := shift (regularPoint H) (2*j)
  have hp : StrictMono P := prefix_strict (by omega)
  have hq : StrictMono Q := shift_strict (regular_strict _) _
  unfold construction
  rw [if_pos sml,tot]
  have tw := join_twostep (N:=3*j) (M:=M) (K:=H+1) hp hq
    (fun _ h => tri_pairgap (by omega) h) (fun t ht => ?_) (fun _ h _ => little_seam sml h)
  · apply (adjacent_only (join_mono hp hq _) hd hl tw).trans
    let f (t : ℕ) := if t<3*j then 2*(t/3)+(if t%3=2 then 1 else 0) else t-j
    have facts {t : ℕ} (ht : t∈adjacent (join P (3*j) Q) (3*j+M) d) :
        f t ∈ adjacent (regularPoint H) (rowTime H H) d ∧ (t<3*j → t%3≠1) := by
      obtain ⟨hn,he⟩ := Finset.mem_filter.mp ht
      have lim := Finset.mem_range.mp hn
      by_cases h : t<3*j
      · rw [join_gap_left h] at he
        change gapValue (triplePrefix (H+1) j) t=d at he
        rw [prefix_gap sml h] at he
        have hv : low 0 ≤ H := by simp [low]; omega
        have fq : f t<2*j := by dsimp [f]; split_ifs <;> omega
        have hu : f t < span H 0 := by dsimp [span,low]; omega
        have eg := gap_local hv hu
        simp only [startTime,Nat.zero_add,low,Nat.mul_zero] at eg
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩,?_⟩
        · rw [eg]
          dsimp [f]
          split_ifs at * <;> omega
        · intro _ h'
          simp [h'] at he
          omega
      · let u := t-3*j
        have e : t=3*j+u := by dsimp [u]; omega
        rw [e,join_gap_right hq] at he
        change gapValue (shift (regularPoint H) (2*j)) u=d at he
        rw [shift_gap] at he
        have ex : f t=2*j+u := by dsimp [f,u]; split_ifs <;> omega
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [M] at lim; omega),?_⟩,by omega⟩
        rw [ex]
        exact he
    have hc : (adjacent (join P (3*j) Q) (3*j+M) d).card ≤
        (adjacent (regularPoint H) (rowTime H H) d).card := by
      apply Finset.card_le_card_of_injOn f (fun _ ht => (facts ht).1)
      intro a ha b hb e
      have x := (facts ha).2
      have y := (facts hb).2
      dsimp only [f] at e
      split_ifs at e <;> omega
    exact hc.trans ((regular_adj_zero (b:=H) (le_refl H)).trans (min_le_right _ _))
  · have hh := regular_advance (H:=H) (t:=2*j+t) (last:=H)
      (show 2*j+t+2≤rowTime H H by dsimp [M] at ht; omega) (le_refl H)
    simpa only [Q,shift,Nat.add_assoc] using hh

end OMA.QuotaConstruction


namespace OMA.QuotaConstruction

theorem jump_min_address {H a : ℕ} (hv : low (blockAt H a)≤H) (hg : jump H a=H+1) :
    a%2=0 ∧ a/2<H := by
  let m := blockAt H a
  let u := localIndex H a
  have et : a=startTime H m+u := index_loc H a
  have hu : u < span H m := index_bounds H a
  have ex : jump H a = H+low m+(if u+1=span H m then 2 else u%2) := by
    conv_lhs => rw [et,jump_formula hv hu]
  have hm : m=0 := by
    dsimp only [low] at ex
    omega
  rw [hm] at et hu ex
  simp only [startTime,Nat.zero_add] at et
  simp only [low,Nat.mul_zero,Nat.zero_add,span] at hu ex
  split_ifs at ex <;> omega

theorem triple_twostrict {K j t : ℕ} (hj : j<K) (ht : t+2≤3*j) :
    K+1 ≤ triplePrefix K j (t+2)-triplePrefix K j t := by
  simp only [triplePrefix,if_pos ht,if_pos (show t≤3*j by omega)]
  let u := t/3
  have hr : u<j := by dsimp [u]; omega
  rcases (show t=3*u ∨ t=3*u+1 ∨ t=3*u+2 by dsimp [u]; omega) with h|h|h
  · rw [h,tri_site0,tri_site2]
    have e : u*(2*K+1)=u*(2*K)+u := by ring
    omega
  · rw [h,tri_site1,show 3*u+1+2=3*(u+1) by omega,tri_site0]
    have e : (u+1)*(2*K)=2*K+u*(2*K) := by ring
    have e' : u*(2*K+1)=u*(2*K)+u := by ring
    omega
  · rw [h,tri_site2,show 3*u+2+2=3*(u+1)+1 by omega,tri_site1]
    have e : (u+1)*(2*K+1)=(2*K+1)+u*(2*K+1) := by ring
    omega

theorem little_seam_strict {H j t : ℕ} (hj : 2*j<H+1) (he : t+1=3*j) :
    H+2 ≤ gapValue (triplePrefix (H+1) j) t + gapValue (shift (regularPoint H) (2*j)) 0 := by
  have hr : t%3=2 := by omega
  have hv : low 0≤H := by simp [low]; omega
  have hu : 2*j < span H 0 := by dsimp [span,low]; omega
  have eg := gap_local hv hu
  simp only [startTime,Nat.zero_add,low,Nat.mul_zero,Nat.mul_mod_right,if_true,
    Nat.mul_div_cancel_left _ (by decide : 0<2)] at eg
  simp [prefix_gap hj (by omega : t<3*j),hr,shift_gap,eg]
  omega

theorem small_max {H j : ℕ} (sml : 2*j<H+1) (hj : 0<j) :
    representations (construction H j) (totalGaps H j) (H+1)≤H+1 := by
  let P := triplePrefix (H+1) j
  let Q := shift (regularPoint H) (2*j)
  let N := 3*j
  let M := rowTime H H-2*j
  let G := join P N Q
  have hp : StrictMono P := prefix_strict (by omega)
  have hq : StrictMono Q := shift_strict (regular_strict _) _
  have hG : StrictMono G := join_mono hp hq _
  obtain ⟨cut,_⟩ := small_cut sml (by omega)
  have total : totalGaps H j=N+M := by dsimp [totalGaps,N,M]; omega
  have regbound {a : ℕ} (ht : a+2≤M) : H+1≤Q (a+2)-Q a := by
    have h := regular_advance (H:=H) (t:=2*j+a) (last:=H)
      (show 2*j+a+2≤rowTime H H by dsimp [M] at ht; omega) (le_refl H)
    simpa only [Q,shift,Nat.add_assoc] using h
  have tw := join_twostep (N:=N) (M:=M) hp hq (fun _ h => tri_pairgap (by omega) h)
    (fun _ ht => regbound ht) (fun _ h _ => little_seam sml h)
  let f (a : ℕ) := if a<N then a/3 else (a-j)/2
  have facts {a b : ℕ} (hx : (a,b) ∈ rawPairs G (N+M) (H+1)) :
      f a<H+1 ∧ (a<N → a%3=1) ∧ (N≤a → (a-j)%2=0) := by
    obtain ⟨hn,he⟩ := Finset.mem_filter.mp hx
    have hb := Finset.mem_range.mp (Finset.mem_product.mp hn).2
    change G b-G a=H+1 at he
    have hab : a<b := by by_contra! hn'; have := hG.monotone hn'; omega
    have length : b≤a+2 := by
      by_contra! hn'
      have w := tw a (by omega)
      change H+1≤G (a+2)-G a at w
      have lt := hG hn'
      omega
    by_cases h : a<N
    · have es : b=a+1 := by
        by_contra! h'
        have e : b=a+2 := by omega
        rw [e] at he
        by_cases h2 : a+2≤N
        · change join P N Q (a+2)-join P N Q a=H+1 at he
          rw [join_left h2,join_left h.le] at he
          have n := triple_twostrict (K:=H+1) (by omega : j<H+1) h2
          change H+1+1 ≤ P (a+2)-P a at n
          omega
        · have en : a+1=N := by omega
          have eq := gap_sum hG a
          rw [eq] at he
          have hl := join_gap_left (p:=P) (q:=Q) h
          have hr := join_gap_right (p:=P) hq N 0
          simp only [Nat.add_zero] at hr
          have cr := little_seam_strict sml en
          change H+2≤gapValue P a+gapValue Q 0 at cr
          rw [←hl,←hr] at cr
          change H+2≤gapValue G a+gapValue G N at cr
          rw [←en] at cr
          omega
      rw [es] at he
      change gapValue G a=H+1 at he
      rw [show gapValue G a=gapValue P a from join_gap_left h] at he
      change gapValue (triplePrefix (H+1) j) a=H+1 at he
      rw [prefix_gap sml h] at he
      change a<3*j at h
      have aa : a%3=1 := by split_ifs at he <;> omega
      simp only [f,N,if_pos h]
      omega
    · let u := a-N
      have e : a=N+u := by dsimp [u]; omega
      have pos : 2*j+u<rowTime H H := by dsimp [M,N] at *; omega
      have valid := (row_band (H:=H) (a:=0) (b:=H) (t:=2*j+u) (Nat.zero_le _) (le_refl _)
        (by simp [rowTime]) pos).2.2
      have e2 : b=a+2 := by
        by_contra! hh
        have eb : b=a+1 := by omega
        rw [eb] at he
        change gapValue (join P N Q) a=H+1 at he
        rw [e,join_gap_right hq] at he
        change gapValue (shift (regularPoint H) (2*j)) u=H+1 at he
        rw [shift_gap] at he
        have lim := (label_bounds valid).2.2
        omega
      have base : 2*j+u=a-j := by dsimp [N] at e; omega
      rw [e2,e] at he
      change join P N Q (N+u+2)-join P N Q (N+u)=H+1 at he
      rw [Nat.add_assoc,join_right,join_right] at he
      have q0 := hq.monotone (Nat.zero_le u)
      have q1 := hq.monotone (Nat.zero_le (u+2))
      have jmp : jump H (2*j+u)=H+1 := by
        have w : Q (u+2)-Q u=H+1 := by omega
        simpa only [jump,Q,shift,Nat.add_assoc] using w
      obtain ⟨par,lim⟩ := jump_min_address valid jmp
      rw [base] at par lim
      simp only [f,if_neg h]
      omega
  unfold construction
  rw [if_pos sml,total]
  change (rawPairs G (N+M) (H+1)).card≤H+1
  conv_rhs => rw [←Finset.card_range (H+1)]
  apply Finset.card_le_card_of_injOn (fun z : ℕ×ℕ => f z.1)
  · rintro ⟨a,b⟩ h
    exact Finset.mem_range.mpr (facts h).1
  · rintro ⟨a,b⟩ h ⟨c,d⟩ h' e
    obtain ⟨_,ax,ay⟩ := facts h
    obtain ⟨_,cx,cy⟩ := facts h'
    change f a=f c at e
    dsimp only [f,N] at ax ay cx cy e
    have ac : a=c := by split_ifs at e <;> omega
    have v : G b-G a=H+1 := (Finset.mem_filter.mp h).2
    have w : G d-G c=H+1 := (Finset.mem_filter.mp h').2
    rw [←ac] at w
    have ebd : G b=G d := by omega
    exact Prod.ext ac (hG.injective ebd)

end OMA.QuotaConstruction


namespace OMA.QuotaConstruction

private theorem div_invert {s d : ℕ} (_hs : 0<s) (hd : 0<d) (hv : s∣d) :
    0<d/s ∧ d/(d/s)=s ∧ (d/s)∣d := by
  have he := Nat.div_mul_cancel hv
  have hp : 0<d/s := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,Nat.zero_mul] at he
    omega
  have hx : s*(d/s)=d := (Nat.mul_comm _ _).trans he
  have hi := congrArg (fun t : ℕ => t/(d/s)) hx
  simp only [Nat.mul_div_cancel _ hp] at hi
  exact ⟨hp,hi.symm,⟨s,he.symm⟩⟩

theorem quotient_sum {d Q : ℕ} (hd : 0<d) (A : Finset ℕ) (f : ℕ→ℕ)
    (size : ∀ s∈A, 0<s ∧ d/s≤Q) :
    (∑ s ∈ A.filter (fun s => s∣d), f s) =
    ∑ h ∈ (Finset.Icc 1 Q).filter (fun h => h∣d ∧ d/h∈A), f (d/h) := by
  classical
  apply Finset.sum_bij (fun s _ => d/s)
  · intro s hs
    obtain ⟨hm,hv⟩ := Finset.mem_filter.mp hs
    obtain ⟨hp,hq⟩ := size s hm
    obtain ⟨hc,hi,hv'⟩ := div_invert hp hd hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc,hq⟩,hv',hi.symm ▸ hm⟩
  · intro s hs t ht he
    obtain ⟨hm,hv⟩ := Finset.mem_filter.mp hs
    obtain ⟨hm',hv'⟩ := Finset.mem_filter.mp ht
    have e := (div_invert (size _ hm).1 hd hv).2.1
    have e' := (div_invert (size _ hm').1 hd hv').2.1
    change d/s=d/t at he
    rw [he,e'] at e
    exact e.symm
  · intro h hh
    obtain ⟨h₁,hv,hm⟩ := Finset.mem_filter.mp hh
    have hp : 0<h := (Finset.mem_Icc.mp h₁).1
    obtain ⟨_,e,hv'⟩ := div_invert hp hd hv
    exact ⟨d/h,Finset.mem_filter.mpr ⟨hm,hv'⟩,e⟩
  · intro s hs
    obtain ⟨hm,hv⟩ := Finset.mem_filter.mp hs
    rw [(div_invert (size _ hm).1 hd hv).2.1]

def qFlat (H d lo hi trim Q : ℕ) :=
  ∑ h ∈ Finset.Icc 1 Q, if h∣d ∧ H+low lo≤d/h ∧ d/h≤H+low hi+1 then
    (H-lowerGap H (d/h)+1-h-(if d/h≤H+2 then trim else 0)) else 0

theorem flat_short {H d lo hi trim Q : ℕ} (hd : 0<d) (hq : d/(H+1)≤Q) :
    flatBound H d lo hi trim = qFlat H d lo hi trim Q := by
  unfold flatBound qFlat
  rw [←Finset.sum_filter,←Finset.sum_filter]
  let A := Finset.Icc (H+low lo) (H+low hi+1)
  let f (s : ℕ) := H-lowerGap H s+1-d/s-(if s≤H+2 then trim else 0)
  have h := quotient_sum hd A f (by
    intro s hs
    have hs' := (Finset.mem_Icc.mp hs).1
    have hh : H+1 ≤ s := by dsimp [low] at hs'; omega
    exact ⟨by omega,(Nat.div_le_div_left hh (by omega)).trans hq⟩)
  rw [h]
  apply Finset.sum_congr (by simp [A])
  intro v hv
  obtain ⟨hm,hh,_⟩ := Finset.mem_filter.mp hv
  have hp : 0<v := (Finset.mem_Icc.mp hm).1
  have e := (div_invert hp hd hh).2.1
  simp only [f,e]

end OMA.QuotaConstruction

namespace OMA.QuotaConstruction

def active (H d lo hi : ℕ) := (Finset.Icc (H+low lo) (H+low hi+1)).filter (fun s => s∣d)

theorem flat_coarse (H d lo hi trim : ℕ) :
    flatBound H d lo hi trim ≤ (active H d lo hi).card*(H+1) := by
  unfold flatBound active
  rw [←Finset.sum_filter]
  apply le_trans (Finset.sum_le_sum (g:=fun _ => H+1) (fun x _ => ?_)) (by simp)
  exact (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans (Nat.add_le_add_right (Nat.sub_le _ _) 1))

theorem drop_coarse (H d lo hi : ℕ) : dropBound H d lo hi ≤ 2*(hi+1-lo) := by
  unfold dropBound
  have h := Finset.sum_le_sum (s:=Finset.Icc lo hi) (g:=fun _ =>2) (fun m _ =>
    (Finset.card_filter_le (Finset.range 2) (fun e => dropTest H (low m) (d+e))).trans
      (le_of_eq (Finset.card_range 2)))
  simpa [Nat.mul_comm] using h

theorem edge_coarse (H d lo hi : ℕ) : edgeBound H d lo hi ≤ hi+1-lo := by
  unfold edgeBound
  simpa using Finset.card_filter_le (Finset.Icc lo hi) (fun m => (H+low (m+1))∣(d-H))

theorem base_coarse (H d : ℕ) :
    2*(2*(d/(H+1))+2-((d-1)/H+1)) ≤ 4*(d/(H+1))+4 := by
  have h := Nat.sub_le (2*(d/(H+1))+2) ((d-1)/H+1)
  omega

theorem prefix_coarse (K j d : ℕ) : prefixBound K j d ≤ 5*j+5 := by
  have size (r s : ℕ) (eq : triStride K r=triStride K s) : cellCap K j d r s ≤ triSize j s := by
    unfold cellCap
    rw [if_pos eq]
    split_ifs
    · exact Nat.sub_le _ _
    · exact Nat.zero_le _
  have cell00 : cellCap K j d 0 0 ≤ j+1 := by simpa [triSize] using size 0 0 (by simp [triStride])
  have cell11 : cellCap K j d 1 1 ≤ j := by simpa [triSize] using size 1 1 (by simp [triStride])
  have cell12 : cellCap K j d 1 2 ≤ j := by simpa [triSize] using size 1 2 (by simp [triStride])
  have cell21 : cellCap K j d 2 1 ≤ j := by simpa [triSize] using size 2 1 (by simp [triStride])
  have cell22 : cellCap K j d 2 2 ≤ j := by simpa [triSize] using size 2 2 (by simp [triStride])
  have diff {r s : ℕ} (h : triStride K r≠triStride K s) : cellCap K j d r s=1 := by simp [cellCap,h]
  have c01 : cellCap K j d 0 1=1 := diff (by simp [triStride])
  have c02 : cellCap K j d 0 2=1 := diff (by simp [triStride])
  have c10 : cellCap K j d 1 0=1 := diff (by simp [triStride])
  have c20 : cellCap K j d 2 0=1 := diff (by simp [triStride])
  simp only [prefixBound,Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add,c01,c02,c10,c20]
  omega

theorem count_divisors {K d : ℕ} (hK : 0<K) (hd : 0<d) :
    ((Finset.Icc K (2*K)).filter (fun s => s∣d)).card ≤ (d/K)/2+2 := by
  let Q := d/K
  let A := (Finset.Icc K (2*K)).filter (fun s => s∣d)
  have hc : A.card ≤ (Finset.Icc (Q/2) Q).card := by
    apply Finset.card_le_card_of_injOn (fun s => d/s)
    · intro s hs
      obtain ⟨hm,hdv⟩ := Finset.mem_filter.mp hs
      obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hm
      have he := Nat.div_mul_cancel hdv
      have hq : Q≤2*(d/s) := by
        by_contra! h
        have H := Nat.div_mul_le_self d K
        change Q*K≤d at H
        nlinarith [Nat.mul_le_mul_left (d/s) hhi,Nat.mul_le_mul_right K h]
      apply Finset.mem_Icc.mpr
      change Q/2≤d/s ∧ d/s≤Q
      exact ⟨by omega,Nat.div_le_div_left hlo hK⟩
    · intro s hs t ht h
      have e := Nat.div_mul_cancel (Finset.mem_filter.mp hs).2
      have e' := Nat.div_mul_cancel (Finset.mem_filter.mp ht).2
      change d/s=d/t at h
      rw [←h] at e'
      have hy : d/s≠0 := by
        intro hz
        rw [hz,Nat.zero_mul] at e
        omega
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hy) (e.trans e'.symm)
  rw [Nat.card_Icc] at hc
  have diff (x : ℕ) : x+1-x/2≤x/2+2 := by omega
  exact hc.trans (diff Q)

theorem active_merged {K d : ℕ} (hK : 0<K) (hd : 0<d) (A B : Finset ℕ)
    (hu : ∀ x∈A∪B, K≤x ∧ x≤2*K+1 ∧ x∣d) (hi : (A∩B).card≤3) :
    A.card+B.card ≤ (d/K)/2+6 := by
  let C := (Finset.Icc K (2*K)).filter (fun s => s∣d)
  have h : A∪B ⊆ insert (2*K+1) C := by
    intro x hx
    obtain ⟨h₁,h₂,hdv⟩ := hu _ hx
    by_cases he : x=2*K+1
    · exact Finset.mem_insert.mpr (Or.inl he)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h₁,by omega⟩,hdv⟩))
  have h₁ := Finset.card_le_card h
  have h₂ := Finset.card_insert_le (2*K+1) C
  have h₃ := Finset.card_union_add_card_inter A B
  have h₄ : C.card ≤ (d/K)/2+2 := count_divisors hK hd
  omega

end OMA.QuotaConstruction

namespace OMA.QuotaConstruction

theorem edge_quotient {H d lo hi : ℕ} (hd : H<d) :
    edgeBound H d lo hi ≤ (d-H)/(H+1) := by
  unfold edgeBound
  let enc (m : ℕ) := (d-H)/(H+low (m+1))
  rw [show (d-H)/(H+1)=(Finset.Icc 1 ((d-H)/(H+1))).card by simp]
  apply Finset.card_le_card_of_injOn enc
  · intro m hm
    have hv := (Finset.mem_filter.mp hm).2
    have hr := (div_invert (show 0<H+low (m+1) by simp [low]) (by omega : 0<d-H) hv).1
    exact Finset.mem_Icc.mpr ⟨hr,Nat.div_le_div_left (by simp [low]) (by omega)⟩
  · intro m hm m' hm' eq
    have hx (x : ℕ) (h : H+low (x+1)∣d-H) :
        (d-H)/enc x=H+low (x+1) :=
      (div_invert (by simp [low]) (by omega) h).2.1
    have h := hx m (Finset.mem_filter.mp hm).2
    have h' := hx m' (Finset.mem_filter.mp hm').2
    rw [eq,h'] at h
    dsimp [low] at h
    omega

theorem flat_cell_weight {H s h trim : ℕ} (hmin : H+1 ≤ s) (hmax : s≤2*H+2) (hp : 0<h) :
    H-lowerGap H s+1-h-trim ≤ 2*H+2-s := by
  unfold lowerGap
  split_ifs <;> omega

theorem distinct_close_divisors {K d a b : ℕ} (hK : 1≤K) (h : d < K*K/2)
    (ha : K≤a) (hb : a<b) (hc : b≤a+2) (hda : a∣d) (hdb : b∣d) (hd : 0<d) : False := by
  let x := d/a
  let y := d/b
  have e : x*a=d := Nat.div_mul_cancel hda
  have e' : y*b=d := Nat.div_mul_cancel hdb
  have py : 0<y := (div_invert (by omega) hd hdb).1
  have hx : y<x := by
    by_contra! hn
    have w₁ := Nat.mul_le_mul_right a hn
    have w₂ := Nat.mul_lt_mul_of_pos_left hb py
    omega
  have w₁ := Nat.mul_le_mul_right a (show y+1≤x by omega)
  have w₂ := Nat.mul_le_mul_left y hc
  have wa : a≤2*y := by nlinarith
  have e₃ := Nat.mul_le_mul_right K (ha.trans wa)
  have e₄ := Nat.mul_le_mul_left y (ha.trans hb.le)
  nlinarith [show 2*d<K*K by omega]

theorem div_count_refine {K d : ℕ} (hK : 0<K) (hd : 0<d) :
    ((Finset.Icc K (2*K)).filter (fun s=>s∣d)).card ≤ (d/K)/2+1 := by
  let Q := d/K
  let A := (Finset.Icc K (2*K)).filter (fun s => s∣d)
  have hc : A.card ≤ (Finset.Icc ((Q+1)/2) Q).card := by
    apply Finset.card_le_card_of_injOn (fun s => d/s)
    · intro s hs
      obtain ⟨hm,hv⟩ := Finset.mem_filter.mp hs
      obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hm
      have e := Nat.div_mul_cancel hv
      have hq : Q≤2*(d/s) := by
        by_contra! h
        have HH := Nat.div_mul_le_self d K
        change Q*K≤d at HH
        nlinarith [Nat.mul_le_mul_left (d/s) hhi,Nat.mul_le_mul_right K h]
      apply Finset.mem_Icc.mpr
      change (Q+1)/2≤d/s ∧ d/s≤Q
      exact ⟨by omega,Nat.div_le_div_left hlo hK⟩
    · intro s hs t ht e
      have p := (div_invert (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1; omega) hd
        (Finset.mem_filter.mp hs).2).2.1
      have q := (div_invert (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1; omega) hd
        (Finset.mem_filter.mp ht).2).2.1
      change d/s=d/t at e
      rw [e,q] at p
      exact p.symm
  rw [Nat.card_Icc] at hc
  change A.card≤Q/2+1
  change A.card≤Q+1-(Q+1)/2 at hc
  have hn : 0≤Q := Nat.zero_le _
  omega

end OMA.QuotaConstruction


namespace OMA.QuotaConstruction



theorem prefix_formula {K j d : ℕ} (hK : 0<K) (hd : K≤d) :
    prefixBound K j d=4+sameCap (2*K) (j+1) d+2*sameCap (2*K+1) j d+
      sameCap (2*K+1) j (d-K)+sameCap (2*K+1) j (d+K) := by
  have a : d+1-(1+K)=d-K := by omega
  have b : d+(1+K)-1=d+K := by omega
  simp [prefixBound,cellCap,triStride,triSize,triOff,Finset.sum_range_succ,sameCap,a,b,
    show 2*K≠2*K+1 by omega,show 2*K+1≠2*K by omega]
  split_ifs <;> omega

theorem cap_le (s v d : ℕ) : sameCap s v d≤v := by
  unfold sameCap
  split
  · exact Nat.sub_le _ _
  · exact Nat.zero_le _

theorem congr_exclusive {K d : ℕ} (hK : 0<K) (hd : K≤d) :
    ¬(2*K+1∣d ∧ 2*K+1∣d-K) ∧ ¬(2*K+1∣d ∧ 2*K+1∣d+K) ∧
    ¬(2*K+1∣d-K ∧ 2*K+1∣d+K) := by
  have sm (a : ℕ) (hp : 0<a) (hb : a<2*K+1) : ¬2*K+1∣a := by
    intro h
    exact (Nat.not_le_of_lt hb) (Nat.le_of_dvd hp h)
  refine ⟨?_,?_,?_⟩
  · rintro ⟨ha,hb⟩
    have x := Nat.dvd_sub ha hb
    rw [show d-(d-K)=K by omega] at x
    exact sm K hK (by omega) x
  · rintro ⟨ha,hb⟩
    have x := Nat.dvd_sub hb ha
    rw [show d+K-d=K by omega] at x
    exact sm K hK (by omega) x
  · rintro ⟨ha,hb⟩
    have x := Nat.dvd_sub hb ha
    rw [show d+K-(d-K)=2*K by omega] at x
    exact sm (2*K) (by omega) (by omega) x

theorem divisors_separate {K d : ℕ} (hK : 64≤K) (hd : K≤d) (hu : d<40*K)
    (he : 2*K∣d) : ¬2*K+1∣d ∧ ¬2*K+1∣d-K ∧ ¬2*K+1∣d+K := by
  let v := d/(2*K)
  have e : v*(2*K)=d := Nat.div_mul_cancel he
  have vpos : 0<v := (div_invert (by omega) (by omega) he).1
  have vsmall : v<20 := by
    by_contra! h
    have q := Nat.mul_le_mul_right (2*K) h
    omega
  have et : v*(2*K+1)=d+v := by nlinarith
  have dv : 2*K+1∣d+v := ⟨v,by nlinarith⟩
  have sm (a : ℕ) (hp : 0<a) (hb : a<2*K+1) : ¬2*K+1∣a :=
    fun he => (Nat.not_le_of_lt hb) (Nat.le_of_dvd hp he)
  refine ⟨?_,?_,?_⟩
  · intro h
    have x := Nat.dvd_sub dv h
    rw [show d+v-d=v by omega] at x
    exact sm _ vpos (by omega) x
  · intro h
    have x := Nat.dvd_sub dv h
    rw [show d+v-(d-K)=v+K by omega] at x
    exact sm _ (by omega) (by omega) x
  · intro h
    have x := Nat.dvd_sub h dv
    rw [show d+K-(d+v)=K-v by omega] at x
    exact sm _ (by omega) (by omega) x

theorem prefix_sharp {K j d : ℕ} (hK : 64≤K) (hj : 0<j) (hd : K≤d) (hu : d<40*K) :
    prefixBound K j d ≤ 2*j+4 := by
  rw [prefix_formula (by omega) hd]
  have all := congr_exclusive (by omega : 0<K) hd
  have separate := divisors_separate hK hd hu
  have x := cap_le (2*K) (j+1) d
  have y := cap_le (2*K+1) j d
  have z := cap_le (2*K+1) j (d-K)
  have w := cap_le (2*K+1) j (d+K)
  unfold sameCap at x y z w ⊢
  split_ifs at * <;> omega

end OMA.QuotaConstruction


namespace OMA.QuotaConstruction

def weighted (K d Q : ℕ) :=
  ∑ h ∈ Finset.Icc 1 Q, if h∣d then 2*K+2-d/h else 0

theorem flat_by_weight {K H d lo hi trim : ℕ} (hMax : H ≤ K) (hd : 0<d)
    (top : low hi ≤ H+1) :
    flatBound H d lo hi trim ≤ ∑ s ∈ active H d lo hi, (2*K+2-s) := by
  unfold flatBound active
  rw [←Finset.sum_filter]
  apply Finset.sum_le_sum
  intro s hs
  obtain ⟨hb,hv⟩ := Finset.mem_filter.mp hs
  obtain ⟨hl,hh⟩ := Finset.mem_Icc.mp hb
  have hp := (div_invert (show 0 < s by dsimp [low] at hl; omega) hd hv).1
  have x := flat_cell_weight (H:=H) (s:=s)
    (trim:=if s ≤ H+2 then trim else 0) (by dsimp [low] at hl; omega) (by omega) hp
  omega

theorem whole_weight {K d Q : ℕ} (hK : 0<K) (hd : 0<d) (qmax : d/K ≤ Q)
    (S : Finset ℕ) (band : ∀ s∈S, K ≤ s ∧ s∣d) :
    ∑ s ∈ S, (2*K+2-s) ≤ weighted K d Q := by
  have all : S.filter (fun s => s∣d)=S := Finset.filter_true_of_mem (fun s hs => (band s hs).2)
  let W (s : ℕ) := 2*K+2-s
  have qq := quotient_sum hd S W (fun s hs => ⟨hK.trans_le (band _ hs).1,
    (Nat.div_le_div_left (band _ hs).1 hK).trans qmax⟩)
  rw [all] at qq
  change (∑ s ∈ S,W s) ≤ _
  rw [qq]
  unfold weighted
  rw [←Finset.sum_filter]
  apply Finset.sum_le_sum_of_subset (f:=fun h => W (d/h))
  intro h hh
  obtain ⟨h₁,h₂,h₃⟩ := Finset.mem_filter.mp hh
  exact Finset.mem_filter.mpr ⟨h₁,h₂⟩

theorem mixed_overlap {K H d j : ℕ} (hK : 1 ≤ K) (eK : H+1=K) (hd : 0<d)
    (limit : d<K*K/2) (hj : 0<j) (hj' : j ≤ K) :
    let A := active K d 0 ((j-1)/2)
    let B := active H d (j/2) ((H-1)/2)
    (∑ s ∈ A∩B, (2*K+2-s)) ≤ (if K+j-1 ≤ d then min (K+3-j) (if d<2*(K+j-1) then 2*K+2-d else K+3-j) else 0) := by
  intro A B
  have info {s : ℕ} (hs : s∈A∩B) : K ≤ s ∧ K+j-1 ≤ s ∧ s ≤ K+j+1 ∧ s∣d := by
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hs
    change s∈active K d 0 ((j-1)/2) at a
    change s∈active H d (j/2) ((H-1)/2) at b
    simp only [active,Finset.mem_filter,Finset.mem_Icc,low] at a b
    omega
  have unique {s t : ℕ} (hs : s∈A∩B) (ht : t∈A∩B) : s=t := by
    have x := info hs
    have y := info ht
    rcases lt_trichotomy s t with h|h|h
    · exact False.elim (distinct_close_divisors hK limit x.1 h (by omega) x.2.2.2 y.2.2.2 hd)
    · exact h
    · exact False.elim (distinct_close_divisors hK limit y.1 h (by omega) y.2.2.2 x.2.2.2 hd)
  by_cases em : (A∩B).Nonempty
  · obtain ⟨s,hs⟩ := em
    have single : A∩B={s} := by
      ext t
      simp only [Finset.mem_singleton]
      exact ⟨fun h => unique h hs,fun e => e ▸ hs⟩
    have h := info hs
    have sd := Nat.le_of_dvd hd h.2.2.2
    have first : K+j-1 ≤ d := by omega
    rw [single,Finset.sum_singleton,if_pos first]
    by_cases sm : d<2*(K+j-1)
    · rw [if_pos sm]
      have es : d=s := by
        obtain ⟨v,ev⟩ := h.2.2.2
        have pos : 0<v := by
          by_contra! hw
          have ev' : v=0 := Nat.eq_zero_of_le_zero hw
          rw [ev',Nat.mul_zero] at ev
          omega
        by_contra! he
        have xv : 2 ≤ v := by
          by_contra! ww
          have vv : v=1 := by omega
          rw [vv,Nat.mul_one] at ev
          omega
        have bound := Nat.mul_le_mul_left s xv
        omega
      omega
    · rw [if_neg sm]
      omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp em,Finset.sum_empty]
    omega

end OMA.QuotaConstruction


namespace OMA.QuotaConstruction

theorem mixed_weight {H d j Q : ℕ} (hH : 0<H) (hd : 0<d) (hj : 0<j) (hJ : j ≤ H+1)
    (qmax : d/(H+1) ≤ Q) (limit : d<(H+1)*(H+1)/2) :
    flatBound (H+1) d 0 ((j-1)/2) 0 + flatBound H d (j/2) ((H-1)/2) 0 ≤ weighted (H+1) d Q + (if H+1+j-1 ≤ d then min (H+1+3-j)
        (if d<2*(H+1+j-1) then 2*(H+1)+2-d else H+1+3-j) else 0) := by
  let K := H+1
  let A := active K d 0 ((j-1)/2)
  let B := active H d (j/2) ((H-1)/2)
  let W (s : ℕ) := 2*K+2-s
  have r₁ := flat_by_weight (K:=K) (H:=K) (lo:=0) (hi:=(j-1)/2) (trim:=0)
    (le_refl _) hd (by dsimp [K,low]; omega)
  have r₂ := flat_by_weight (K:=K) (H:=H) (lo:=j/2) (hi:=(H-1)/2) (trim:=0)
    (Nat.le_succ _) hd (by dsimp [low]; omega)
  have union := whole_weight (K:=K) (by dsimp [K]; omega) hd qmax (A∪B) (by
    intro s hs
    rcases Finset.mem_union.mp hs with a|b
    · change s∈active K d 0 ((j-1)/2) at a
      simp only [active,Finset.mem_filter,Finset.mem_Icc,low] at a
      omega
    · change s∈active H d (j/2) ((H-1)/2) at b
      simp only [active,Finset.mem_filter,Finset.mem_Icc,low] at b
      dsimp [K]
      omega)
  have overlap := mixed_overlap (K:=K) (H:=H) (by dsimp [K]; omega) rfl hd limit hj hJ
  have sums : (∑ s ∈ A∪B,W s)+(∑ s ∈ A∩B,W s)=(∑ s ∈ A,W s)+(∑ s ∈ B,W s) := Finset.sum_union_inter
  change (∑ s ∈ A∩B,W s) ≤ _ at overlap
  change (∑ s ∈ A∪B,W s) ≤ weighted K d Q at union
  change flatBound K d 0 ((j-1)/2) 0 ≤ ∑ s ∈ A,W s at r₁
  change flatBound H d (j/2) ((H-1)/2) 0 ≤ ∑ s ∈ B,W s at r₂
  exact (Nat.add_le_add r₁ r₂).trans ((le_of_eq sums.symm).trans (Nat.add_le_add union overlap))

theorem base_sharp {H d : ℕ} (hH : 0<H) (hd : 0<d) :
    2*(2*(d/(H+1))+2-((d-1)/H+1)) ≤ 2*(d/(H+1))+4 := by
  have a := Nat.div_le_div_left (Nat.le_succ H) hH (a:=d)
  change d/(H+1) ≤ d/H at a
  have h : d/H ≤ (d-1)/H+1 := by
    by_contra! hx
    have t := Nat.div_mul_le_self d H
    have u := Nat.lt_mul_div_succ (d-1) hH
    have hh := Nat.mul_le_mul_right H (show (d-1)/H+2 ≤ d/H by omega)
    have e : d-1+1=d := by omega
    nlinarith
  have hb := Nat.zero_le (d/(H+1))
  omega

end OMA.QuotaConstruction

namespace OMA.QuotaConstruction

private theorem cost_sum {q a b f g u v e t w : ℕ}
    (a₀ : a≤2*q+4) (b₀ : b≤2*q+4) (fg : f+g≤w)
    (e₀ : e≤q) (t₀ : t≤q) :
    a+f+u+e+(b+g+v+t+(2*q+1))≤w+u+v+8*q+9 := by omega

private theorem missing_piece {a b c : ℕ} (h : a+b≤c) : a≤c :=
  (Nat.le_add_right _ _).trans h

private theorem baseline {S d Q : ℕ} (hp : 0<S) (hd : 0<d) (q : d/(S+1)≤Q) :
    2*(2*(d/(S+1))+2-((d-1)/S+1))≤2*Q+4 :=
  (base_sharp hp hd).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 q) 4)

private theorem border {S d lo hi Q : ℕ} (hs : S<d) (q : d/(S+1)≤Q) :
    edgeBound S d lo hi≤Q :=
  (edge_quotient hs).trans ((Nat.div_le_div_right (c:=S+1) (Nat.sub_le d S)).trans q)

private theorem split_drops {H j d : ℕ} (hH : 0<H) (hj : 0<j) (hJ : j≤H+1) :
    dropBound (H+1) d 0 ((j-1)/2)+dropBound H d (j/2) ((H-1)/2)≤H+1+2 := by
  apply (Nat.add_le_add (drop_coarse (H+1) d 0 ((j-1)/2)) (drop_coarse H d (j/2) ((H-1)/2))).trans
  omega

private theorem overlap_room (K d j : ℕ) :
    (if K+j-1≤d then min (K+3-j) (if d<2*(K+j-1) then 2*K+2-d else K+3-j) else 0)≤K+3 := by
  split
  · exact (min_le_left _ _).trans (Nat.sub_le _ _)
  · exact Nat.zero_le _

end OMA.QuotaConstruction


namespace OMA.QuotaConstruction

theorem weighted_coarse {K d : ℕ} (hK : 0<K) (hd : 0<d) :
    weighted K d (d/K) ≤ ((d/K)/2+1)*(K+2)+1 := by
  let Q := d/K
  let A := Finset.Icc K (2*K+1)
  let W (s : ℕ) := 2*K+2-s
  let B := (Finset.Icc 1 Q).filter (fun h => h∣d ∧ d/h∈A)
  have f := quotient_sum hd A W (by
    intro s hs
    have h := (Finset.mem_Icc.mp hs).1
    exact ⟨hK.trans_le h,Nat.div_le_div_left h hK⟩)
  have eq : weighted K d Q = ∑ h ∈ B,W (d/h) := by
    simp only [weighted,B,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro h hh
    obtain ⟨positive,cap⟩ := Finset.mem_Icc.mp hh
    change h ≤ d/K at cap
    have e := (Nat.le_div_iff_mul_le hK).mp cap
    have floor : K ≤ d/h := (Nat.le_div_iff_mul_le positive).mpr (by nlinarith)
    simp only [A,Finset.mem_Icc,W]
    split_ifs <;> omega
  change weighted K d Q ≤ _
  rw [eq]
  change _=∑ h ∈ B,W (d/h) at f
  rw [←f]
  have hsame : A=insert (2*K+1) (Finset.Icc K (2*K)) := by
    ext s
    simp only [A,Finset.mem_Icc,Finset.mem_insert]
    omega
  rw [hsame,Finset.filter_insert]
  have hw : (∑ s ∈ (Finset.Icc K (2*K)).filter (fun s => s∣d), W s) ≤ ((d/K)/2+1)*(K+2) := by
    have single (s : ℕ) (hs : s ∈ (Finset.Icc K (2*K)).filter (fun s => s∣d)) : W s ≤ K+2 := by
      have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
      dsimp [W]; omega
    apply (Finset.sum_le_sum single).trans
    simpa using Nat.mul_le_mul_right (K+2) (div_count_refine hK hd)
  have hz : 2*K+1∉(Finset.Icc K (2*K)).filter (fun s => s∣d) := by simp
  split_ifs
  · rw [Finset.sum_insert hz]
    have wval : W (2*K+1)=1 := by dsimp [W]; omega
    rw [wval]
    omega
  · omega

end OMA.QuotaConstruction

namespace OMA.QuotaConstruction

theorem drop_restrict {H d lo hi I : ℕ}
    (bound : ∀ m, lo ≤ m → m ≤ hi → ∀ e, e<2 → dropTest H (low m) (d+e) → low m ≤ I) :
    dropBound H d lo hi ≤ 2*(min hi ((I-1)/2)+1-lo) := by
  let f (m : ℕ) := ((Finset.range 2).filter (fun e => dropTest H (low m) (d+e))).card
  have e : (∑ m ∈ Finset.Icc lo hi,f m)=∑ m ∈ Finset.Icc lo (min hi ((I-1)/2)),f m := by
    apply (Finset.sum_subset (by intro m hm; simpa using
      (show lo ≤ m ∧ m ≤ hi from ⟨(Finset.mem_Icc.mp hm).1,(Finset.mem_Icc.mp hm).2.trans (min_le_left _ _)⟩))
      ?_).symm
    intro m hm hn
    have h := Finset.mem_Icc.mp hm
    have hi' : (I-1)/2 < m := by
      by_contra! hx
      exact hn (Finset.mem_Icc.mpr ⟨h.1,le_min h.2 hx⟩)
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨v',test⟩ := Finset.mem_filter.mp hv
    have lim := bound m h.1 h.2 v (Finset.mem_range.mp v') test
    dsimp [low] at lim
    omega
  change (∑ m ∈ Finset.Icc lo hi,f m) ≤ _
  rw [e]
  have single (x : ℕ) (_ : x∈Finset.Icc lo (min hi ((I-1)/2))) : f x≤2 :=
    (Finset.card_filter_le (Finset.range 2) _).trans_eq (Finset.card_range _)
  apply (Finset.sum_le_sum single).trans
  simp [Nat.mul_comm]


theorem drop_cut2 {H d lo hi : ℕ} (hd : H<d) :
    dropBound H d lo hi ≤ 2*(min hi (((d+1-H)/2-1)/2)+1-lo) := by
  apply drop_restrict
  intro m _ _ e he ht
  obtain ⟨h,hp,h₁,h₂⟩ := (drop_test H (low m) (d+e) (by simp [low])).mpr ht
  have hh : 2 ≤ h := by
    by_contra! hn
    have h1 : h=1 := by omega
    rw [h1,Nat.one_mul] at h₁
    omega
  have hx := Nat.mul_le_mul_right (H+low m) hh
  omega

theorem drop_cut3 {H d lo hi : ℕ} (hd : 3*H<d) (top : low hi ≤ H) :
    dropBound H d lo hi ≤ 2*(min hi (((d+1-2*H)/3-1)/2)+1-lo) := by
  apply drop_restrict
  intro m _ hm e he ht
  obtain ⟨h,hp,h₁,h₂⟩ := (drop_test H (low m) (d+e) (by simp [low])).mpr ht
  have lowle : low m ≤ H := by dsimp [low] at *; omega
  have hh : 3 ≤ h := by
    by_contra! hn
    have x := Nat.mul_le_mul_right (H+low m) (show h ≤ 2 by omega)
    omega
  have hx := Nat.mul_le_mul_right (H+low m) hh
  omega

end OMA.QuotaConstruction


namespace OMA.QuotaConstruction

theorem drop_cut3_rows {H d lo hi : ℕ} (hd : 2*H+low hi < d) :
    dropBound H d lo hi ≤ 2*(min hi (((d+1-2*H)/3-1)/2)+1-lo) := by
  apply drop_restrict
  intro m _ hm e he ht
  obtain ⟨h,hp,h₁,h₂⟩ := (drop_test H (low m) (d+e) (by simp [low])).mpr ht
  have hh : 3 ≤ h := by
    by_contra! hn
    have x := Nat.mul_le_mul_right (H+low m) (show h ≤ 2 by omega)
    dsimp [low] at hd x h₁
    omega
  have hx := Nat.mul_le_mul_right (H+low m) hh
  omega

theorem weight_short {K d : ℕ} :
    (weighted K d 1 ≤ 2*K+2-d) ∧
    (weighted K d 2 ≤ (2*K+2-d)+(2*K+2-d/2)) ∧
    (weighted K d 3 ≤ (2*K+2-d)+(2*K+2-d/2)+(2*K+2-d/3)) := by
  have step (m : ℕ) : weighted K d (m+1) ≤ weighted K d m+(2*K+2-d/(m+1)) := by
    unfold weighted
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m+1)]
    split_ifs <;> omega
  have a := step 0
  have b := step 1
  have c := step 2
  have z : weighted K d 0=0 := by simp [weighted]
  norm_num at a b c
  omega

theorem small_multiple {s x : ℕ} (hp : 0 < s) (hu : x < 3*s) (hv : s∣x) :
    x=0 ∨ x=s ∨ x=2*s := by
  obtain ⟨w,e⟩ := hv
  have h : w < 3 := by
    by_contra! hn
    have hx := Nat.mul_le_mul_left s hn
    omega
  interval_cases w <;> simp_all [Nat.mul_comm]

theorem prefix_light {K j d : ℕ} (hK : 64 ≤ K) (hd : K+2 ≤ d) (cap : d < 4*K)
    (exception : d≠2*K ∧ d≠2*K+1 ∧ d≠3*K+1 ∧ d≠3*K+2) : prefixBound K j d ≤ 4 := by
  rw [prefix_formula (by omega) (by omega)]
  have inactive {x : ℕ} (hu : x < 3*(2*K+1)) (h : x≠0 ∧ x≠2*K+1 ∧ x≠2*(2*K+1)) :
      ¬2*K+1∣x := fun e => by have f := small_multiple (by omega) hu e; omega
  have a : ¬2*K∣d := fun e => by
    have f := small_multiple (by omega : 0 < 2*K) (by omega : d < 3*(2*K)) e
    omega
  have b := inactive (x:=d) (by omega) (by omega)
  have c := inactive (x:=d-K) (by omega) (by omega)
  have e := inactive (x:=d+K) (by omega) (by omega)
  simp [sameCap,a,b,c,e]

theorem prefix_third {K j d : ℕ} (hK : 64 ≤ K) (hd : 3*K ≤ d) (cap : d < 4*K) :
    prefixBound K j d ≤ j+4 := by
  rw [prefix_formula (by omega) (by omega)]
  have a : ¬2*K∣d := fun e => by
    have f := small_multiple (by omega : 0 < 2*K) (by omega : d < 3*(2*K)) e
    omega
  have b : ¬2*K+1∣d := fun e => by
    have f := small_multiple (by omega : 0 < 2*K+1) (by omega : d < 3*(2*K+1)) e
    omega
  have h := (congr_exclusive (by omega : 0 < K) (by omega : K ≤ d)).2.2
  have l := cap_le (2*K+1) j (d-K)
  have r := cap_le (2*K+1) j (d+K)
  unfold sameCap at l r ⊢
  simp only [if_neg a,if_neg b]
  split_ifs at * <;> omega

theorem small_twice_flat {H j : ℕ} (hK : 64 ≤ H+1) (hj : 2*j < H+1) :
    flatBound H (2*(H+1)) 0 ((H-1)/2) j ≤ H+1-j ∧
    flatBound H (2*(H+1)+1) 0 ((H-1)/2) j=0 := by
  let K := H+1
  have odd : ¬2∣2*K+1 := by omega
  have sq : 2*K/(H+1)=2 := Nat.mul_div_cancel _ (by omega)
  have sq' : (2*K+1)/(H+1)=2 := (Nat.div_eq_of_lt_le (by dsimp [K]; omega) (by dsimp [K]; omega))
  have f := flat_short (H:=H) (d:=2*K) (lo:=0) (hi:=(H-1)/2) (trim:=j) (Q:=2)
    (by dsimp [K]; omega) sq.le
  have g := flat_short (H:=H) (d:=2*K+1) (lo:=0) (hi:=(H-1)/2) (trim:=j) (Q:=2)
    (by dsimp [K]; omega) sq'.le
  have e (D : ℕ) : qFlat H D 0 ((H-1)/2) j 2=
      (if 1∣D ∧ H+low 0 ≤ D/1 ∧ D/1 ≤ H+low ((H-1)/2)+1 then
        H-lowerGap H (D/1)+1-1-(if D/1 ≤ H+2 then j else 0) else 0)+
      (if 2∣D ∧ H+low 0 ≤ D/2 ∧ D/2 ≤ H+low ((H-1)/2)+1 then
        H-lowerGap H (D/2)+1-2-(if D/2 ≤ H+2 then j else 0) else 0) := by
    unfold qFlat
    rw [Finset.sum_Icc_succ_top (by decide : 1 ≤ 1+1)]
    simp
  have ei : low ((H-1)/2) ≤ H := by dsimp [low]; omega
  change flatBound H (2*K) _ _ j ≤ _ ∧ flatBound H (2*K+1) _ _ j=0
  rw [f,g,e,e]
  simp only [Nat.div_one,Nat.mul_div_cancel_left _ (by decide : 0 < 2),odd,false_and,if_false,low]
  dsimp [K]
  clear * - ei hK hj
  split_ifs <;> omega

theorem prefix_twice {K j : ℕ} (hK : 64 ≤ K) :
    prefixBound K j (2*K) ≤ j+4 := by
  rw [prefix_formula (by omega) (by omega)]
  have a := divisors_separate hK (d:=2*K) (by omega) (by omega) (dvd_refl _)
  have bound := cap_le (2*K) (j+1) (2*K)
  have single : sameCap (2*K) (j+1) (2*K)=j := by simp [sameCap, Nat.div_self (by omega : 0<2*K)]
  rw [single]
  simp only [sameCap,if_neg a.1,if_neg a.2.1,if_neg a.2.2]
  omega
  
end OMA.QuotaConstruction


namespace OMA.QuotaConstruction

theorem small_cost {H j d Q : ℕ} (hH : 0 < H) (sml : 2*j < H+1) (hd : H < d)
    (hq : d/(H+1) ≤ Q) :
    envelope H j d ≤ prefixBound (H+1) j d+flatBound H d 0 ((H-1)/2) j+
      dropBound H d 0 ((H-1)/2)+5*Q+5 := by
  have hb := base_sharp (d:=d) hH (by omega)
  have he := edge_quotient (lo:=0) (hi:=(H-1)/2) hd
  have eq := Nat.div_le_div_right (c:=H+1) (Nat.sub_le d H)
  simp only [envelope,if_pos sml,regularBound]
  omega

theorem big_cost {H j d Q : ℕ} (hH : 0 < H) (large : H+1 ≤ 2*j) (hJ : j ≤ H+1)
    (hd : H+1 < d) (hq : d/(H+1) ≤ Q) (hl : d<(H+1)*(H+1)/2) :
    envelope H j d ≤ weighted (H+1) d Q+
      (if H+1+j-1 ≤ d then min (H+1+3-j) (if d < 2*(H+1+j-1) then 2*(H+1)+2-d else H+1+3-j) else 0)+
      dropBound (H+1) d 0 ((j-1)/2)+dropBound H d (j/2) ((H-1)/2)+8*Q+9 := by
  have positive : 0<d := (Nat.zero_lt_succ H).trans hd
  have q := (Nat.div_le_div_left (Nat.le_succ (H+1)) (Nat.zero_lt_succ H) (a:=d)).trans hq
  have f := mixed_weight hH positive (by omega) hJ hq hl
  have h := cost_sum (u:=dropBound (H+1) d 0 ((j-1)/2)) (v:=dropBound H d (j/2) ((H-1)/2))
    (baseline (Nat.zero_lt_succ H) positive q) (baseline hH positive hq) f
    (border (lo:=0) (hi:=(j-1)/2) hd q) (border (lo:=j/2) (hi:=(H-1)/2) (Nat.lt_trans (Nat.lt_succ_self _) hd) hq)
  simp only [envelope,if_neg (by omega : ¬2*j<H+1),regularBound]
  split
  · exact (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hq) 1) _) _).trans h
  · exact missing_piece h

theorem small_flat {H j d Q : ℕ} (hH : 0 < H) (hd : 0 < d) (hq : d/(H+1) ≤ Q) :
    flatBound H d 0 ((H-1)/2) j ≤ weighted (H+1) d Q := by
  let S := active H d 0 ((H-1)/2)
  have a := flat_by_weight (K:=H+1) (lo:=0) (hi:=(H-1)/2) (trim:=j) (Nat.le_succ H) hd
    (by dsimp [low]; omega)
  apply a.trans (whole_weight (by omega) hd hq S ?_)
  intro s hs
  change s∈active H d 0 ((H-1)/2) at hs
  simp only [active,Finset.mem_filter,Finset.mem_Icc,low] at hs
  omega

theorem drop2_single {H d : ℕ} (hd : H<d) :
    dropBound H d 0 ((H-1)/2) ≤ (d+1-H)/2+1 := by
  have a := drop_cut2 (lo:=0) (hi:=(H-1)/2) hd
  omega

theorem drop2_mixed {H d j : ℕ} (hd : H+1<d) :
    dropBound (H+1) d 0 ((j-1)/2)+dropBound H d (j/2) ((H-1)/2) ≤ (d+1-H)/2+3 := by
  have a := drop_cut2 (lo:=0) (hi:=(j-1)/2) hd
  have b := drop_cut2 (lo:=j/2) (hi:=(H-1)/2) (by omega : H<d)
  omega

theorem drop3_single {H d : ℕ} (hd : 3*H<d) (pos : 0<H) :
    dropBound H d 0 ((H-1)/2) ≤ (d+1-2*H)/3+2 := by
  have a := drop_cut3 (lo:=0) (hi:=(H-1)/2) hd (by dsimp [low]; omega)
  omega

theorem drop3_mixed {H d j : ℕ} (hd : 3*(H+1)≤d) (hh : 2*(H+1)+low ((j-1)/2)<d)
    (pos : 0<H) :
    dropBound (H+1) d 0 ((j-1)/2)+dropBound H d (j/2) ((H-1)/2) ≤ (d+1-2*H)/3+4 := by
  have a := drop_cut3_rows (lo:=0) hh
  have b := drop_cut3 (lo:=j/2) (hi:=(H-1)/2) (by omega : 3*H<d) (by dsimp [low]; omega)
  omega

end OMA.QuotaConstruction

namespace OMA.QuotaConstruction

theorem merged_envelope {H j d : ℕ} (hK : 64≤H+1) (hj : 0<j) (hJ : j≤H+1)
    (hd : H+2≤d) (hu : d<40*(H+1)) (hl : d<(H+1)*(H+1)/2) :
    envelope H j d≤weighted (H+1) d (d/(H+1))+2*(H+1)+8*(d/(H+1))+15 := by
  have hH : 0<H := by omega
  have hD : 0<d := by omega
  by_cases sm : 2*j<H+1
  · have c := small_cost hH sm (by omega : H<d) (le_refl _)
    have f := small_flat (j:=j) hH hD (le_refl _)
    have p := prefix_sharp hK hj (by omega : H+1≤d) hu
    have dr := drop_coarse H d 0 ((H-1)/2)
    clear * - c f p dr sm
    omega
  · have c := big_cost hH (by omega : H+1≤2*j) hJ hd (le_refl _) hl
    have e := overlap_room (H+1) d j
    have dr := split_drops (d:=d) hH hj hJ
    clear * - c e dr
    omega

end OMA.QuotaConstruction


namespace OMA.QuotaConstruction

theorem improved_small_Q {H j d Q : ℕ} (height : 64≤H+1) (hj : 0<j) (hJ : j≤H+1)
    (hd : H+1<d) (small : d<40*(H+1)) (short : d<(H+1)*(H+1)/2)
    (upper : d/(H+1)≤Q) (room : 6*Q+12≤H+1) :
    envelope H j d≤weighted (H+1) d Q+2*(H+1)+5*Q+10 := by
  by_cases h : 2*j<H+1
  · have e := small_cost (by omega) h (by omega) upper
    have c := prefix_sharp height hj hd.le small
    have w := small_flat (j:=j) (by omega : 0<H) (by omega : 0<d) upper
    have dr := drop_coarse H d 0 ((H-1)/2)
    omega
  · have c := big_cost (by omega) (by omega : H+1≤2*j) hJ hd upper short
    have n := drop_coarse (H+1) d 0 ((j-1)/2)
    have m := drop_coarse H d (j/2) ((H-1)/2)
    split_ifs at c <;> omega

theorem moderate_arithmetic {K d : ℕ} (hk : 128≤K) (hd : 4*K≤d) (hu : d<8*K) :
    weighted K d (d/K)+2*K+5*(d/K)+10≤d := by
  let Q := d/K
  have lower : 4≤Q := (Nat.le_div_iff_mul_le (by omega : 0<K)).mpr hd
  have upper : Q<8 := (Nat.div_lt_iff_lt_mul (by omega : 0<K)).mpr hu
  have qk : Q*K≤d := Nat.div_mul_le_self _ _
  have upperW (m : ℕ) :
      weighted K d m ≤ ∑ h ∈ Finset.range m,(2*K+2-d/(h+1)) := by
    induction m with
    | zero => simp [weighted]
    | succ m ih =>
      unfold weighted at ih ⊢
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m+1),Finset.sum_range_succ]
      split_ifs <;> omega
  change weighted K d Q+2*K+5*Q+10≤d
  have cap := upperW Q
  interval_cases Q
  · simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add] at cap
    have part1 : 420*(2*K+2-d/1)≤0*K+1260 := by
      clear * - qk hk
      omega
    have part2 : 420*(2*K+2-d/2)≤0*K+1260 := by
      clear * - qk hk
      omega
    have part3 : 420*(2*K+2-d/3)≤280*K+1260 := by
      clear * - qk hk
      omega
    have part4 : 420*(2*K+2-d/4)≤420*K+1260 := by
      clear * - qk hk
      omega
    linarith only [cap,qk,hk,part1,part2,part3,part4]
  · simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add] at cap
    have part1 : 420*(2*K+2-d/1)≤0*K+1260 := by
      clear * - qk hk
      omega
    have part2 : 420*(2*K+2-d/2)≤0*K+1260 := by
      clear * - qk hk
      omega
    have part3 : 420*(2*K+2-d/3)≤140*K+1260 := by
      clear * - qk hk
      omega
    have part4 : 420*(2*K+2-d/4)≤315*K+1260 := by
      clear * - qk hk
      omega
    have part5 : 420*(2*K+2-d/5)≤420*K+1260 := by
      clear * - qk hk
      omega
    linarith only [cap,qk,hk,part1,part2,part3,part4,part5]
  · simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add] at cap
    have part1 : 420*(2*K+2-d/1)≤0*K+1260 := by
      clear * - qk hk
      omega
    have part2 : 420*(2*K+2-d/2)≤0*K+1260 := by
      clear * - qk hk
      omega
    have part3 : 420*(2*K+2-d/3)≤0*K+1260 := by
      clear * - qk hk
      omega
    have part4 : 420*(2*K+2-d/4)≤210*K+1260 := by
      clear * - qk hk
      omega
    have part5 : 420*(2*K+2-d/5)≤336*K+1260 := by
      clear * - qk hk
      omega
    have part6 : 420*(2*K+2-d/6)≤420*K+1260 := by
      clear * - qk hk
      omega
    linarith only [cap,qk,hk,part1,part2,part3,part4,part5,part6]
  · simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add] at cap
    have part1 : 420*(2*K+2-d/1)≤0*K+1260 := by
      clear * - qk hk
      omega
    have part2 : 420*(2*K+2-d/2)≤0*K+1260 := by
      clear * - qk hk
      omega
    have part3 : 420*(2*K+2-d/3)≤0*K+1260 := by
      clear * - qk hk
      omega
    have part4 : 420*(2*K+2-d/4)≤105*K+1260 := by
      clear * - qk hk
      omega
    have part5 : 420*(2*K+2-d/5)≤252*K+1260 := by
      clear * - qk hk
      omega
    have part6 : 420*(2*K+2-d/6)≤350*K+1260 := by
      clear * - qk hk
      omega
    have part7 : 420*(2*K+2-d/7)≤420*K+1260 := by
      clear * - qk hk
      omega
    linarith only [cap,qk,hk,part1,part2,part3,part4,part5,part6,part7]

end OMA.QuotaConstruction


namespace OMA.QuotaConstruction

private theorem nearSmallBound {H j d q p f z : ℕ} (pos : 0<H) (sm : 2*j<H+1) (hd : H<d)
    (hq : d/(H+1)≤q) (hp : prefixBound (H+1) j d≤p)
    (hf : flatBound H d 0 ((H-1)/2) j≤f) (hz : dropBound H d 0 ((H-1)/2)≤z) :
    envelope H j d≤p+f+z+5*q+5 :=
  (small_cost pos sm hd hq).trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add hp hf) hz) _) _)

private def nearExtra (K j d : ℕ) :=
  if K+j-1≤d then min (K+3-j) (if d<2*(K+j-1) then 2*K+2-d else K+3-j) else 0

private theorem extra_all (K j d : ℕ) : nearExtra K j d≤K+3-j := by
  unfold nearExtra
  split
  · exact min_le_left _ _
  · exact Nat.zero_le _

private theorem extra_low {K j d : ℕ} (h : d<K+j-1) : nearExtra K j d=0 :=
  if_neg (Nat.not_le.mpr h)

private theorem extra_inner {K j d : ℕ} (h : d<2*(K+j-1)) :
    nearExtra K j d≤2*K+2-d := by
  unfold nearExtra
  rw [if_pos h]
  split
  · exact min_le_right _ _
  · exact Nat.zero_le _

private theorem nearBigBound {H j d q f z : ℕ} (pos : 0<H) (sm : H+1≤2*j) (hj : j≤H+1)
    (hd : H+1<d) (hq : d/(H+1)≤q) (hl : d<(H+1)*(H+1)/2)
    (hf : weighted (H+1) d q≤f)
    (hz : dropBound (H+1) d 0 ((j-1)/2)+dropBound H d (j/2) ((H-1)/2)≤z) :
    envelope H j d≤f+nearExtra (H+1) j d+z+8*q+9 := by
  have h := big_cost pos sm hj hd hq hl
  change envelope H j d ≤ weighted (H+1) d q+nearExtra (H+1) j d+_+_+8*q+9 at h
  rw [Nat.add_assoc (weighted (H+1) d q+nearExtra (H+1) j d)] at h
  exact h.trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add_right hf _) hz) _) _)

private theorem divUpper {d K q : ℕ} (hK : 0<K) (h : d<(q+1)*K) : d/K≤q :=
  Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hK).mpr h)

private theorem nearSmallMain {H j d : ℕ} (size : 128≤H+1) (hj : 0<j) (sm : 2*j<H+1)
    (lower : H+1+24≤d) (upper : d<4*(H+1)) : envelope H j d≤d := by
  have ph : 0<H := by omega
  have pd : 0<d := by omega
  have hd : H<d := by omega
  have half : 64≤H+1 := by omega
  have hd2 : H+1+2≤d := by omega
  by_cases one : d<2*(H+1)
  · have light := prefix_light (j:=j) half hd2 upper (by omega)
    have q := divUpper (q:=1) (Nat.zero_lt_succ H) one
    apply (nearSmallBound ph sm hd q light ((small_flat (j:=j) ph pd q).trans
      (weight_short (K:=H+1) (d:=d)).1) (drop2_single hd)).trans
    clear * - size lower one
    omega
  by_cases two : d<3*(H+1)
  · have q := divUpper (q:=2) (Nat.zero_lt_succ H) two
    by_cases eq : d=2*(H+1)
    · subst d
      apply (nearSmallBound ph sm hd q (prefix_twice half) (small_twice_flat half sm).1
        (drop2_single hd)).trans
      clear * - size sm
      omega
    by_cases exc : d=2*(H+1)+1
    · subst d
      have fl := le_of_eq (small_twice_flat half sm).2
      apply (nearSmallBound ph sm hd q (prefix_sharp half hj (by omega) (by omega)) fl
        (drop2_single hd)).trans
      clear * - size sm
      omega
    have light := prefix_light (j:=j) half hd2 upper (by omega)
    apply (nearSmallBound ph sm hd q light ((small_flat (j:=j) ph pd q).trans
      (weight_short (K:=H+1) (d:=d)).2.1) (drop2_single hd)).trans
    clear * - size two one
    omega
  have q := divUpper (q:=3) (Nat.zero_lt_succ H) upper
  have cut : 3*(H+1)≤d := by omega
  apply (nearSmallBound ph sm hd q (prefix_third half cut upper)
    ((small_flat (j:=j) ph pd q).trans (weight_short (K:=H+1) (d:=d)).2.2)
    (drop3_single (by omega) ph)).trans
  clear * - size sm upper cut
  omega

private theorem nearBigMain {H j d : ℕ} (size : 128≤H+1) (sm : H+1≤2*j) (hj : j≤H+1)
    (lower : H+1+24≤d) (upper : d<4*(H+1)) : envelope H j d≤d := by
  have ph : 0<H := by omega
  have hd : H+1<d := by omega
  have hl : d<(H+1)*(H+1)/2 := by
    have w := Nat.mul_le_mul_right (H+1) (show 8≤H+1 by omega)
    omega
  by_cases one : d<2*(H+1)
  · have q := divUpper (q:=1) (Nat.zero_lt_succ H) one
    apply (nearBigBound ph sm hj hd q hl (weight_short (K:=H+1) (d:=d)).1
      (drop2_mixed (j:=j) hd)).trans
    clear * - size sm lower one
    by_cases cut : d<H+1+j-1
    · rw [extra_low cut]
      omega
    have extra := extra_all (H+1) j d
    omega
  by_cases two : d<3*(H+1)
  · have q := divUpper (q:=2) (Nat.zero_lt_succ H) two
    apply (nearBigBound ph sm hj hd q hl (weight_short (K:=H+1) (d:=d)).2.1
      (drop2_mixed (j:=j) hd)).trans
    clear * - size sm one two
    by_cases cut : d<2*(H+1+j-1)
    · have extra := extra_inner cut
      omega
    have extra := extra_all (H+1) j d
    omega
  have q := divUpper (q:=3) (Nat.zero_lt_succ H) upper
  have cut : 3*(H+1)≤d := by omega
  by_cases hi : 2*(H+1)+low ((j-1)/2)<d
  · apply (nearBigBound ph sm hj hd q hl (weight_short (K:=H+1) (d:=d)).2.2
      (drop3_mixed cut hi ph)).trans
    have extra := extra_all (H+1) j d
    clear * - size sm cut upper extra
    omega
  · have f := drop_coarse (H+1) d 0 ((j-1)/2)
    have g := drop_coarse H d (j/2) ((H-1)/2)
    apply (nearBigBound ph sm hj hd q hl (weight_short (K:=H+1) (d:=d)).2.2
      (Nat.add_le_add f g)).trans
    have extra := extra_all (H+1) j d
    clear * - size sm cut upper hi hj extra
    dsimp [low] at hi
    omega

theorem near128 {H j d : ℕ} (size : 128≤H+1) (hj : 0<j) (hJ : j≤H+1)
    (lower : H+1+24≤d) (upper : d<4*(H+1)) : envelope H j d≤d := by
  by_cases sm : 2*j<H+1
  · exact nearSmallMain size hj sm lower upper
  · exact nearBigMain size (Nat.le_of_not_gt sm) hJ lower upper

end OMA.QuotaConstruction


namespace OMA.QuotaConstruction

def widthPairs (p : ℕ→ℕ) (N d l : ℕ) :=
  (Finset.range N).filter (fun a => a+l ≤ N ∧ p (a+l)-p a=d)

theorem two_three {p : ℕ→ℕ} {N d : ℕ} (hp : StrictMono p) (hd : 0 < d)
    (length : ∀ a b, a ≤ N → b ≤ N → p b-p a=d → b=a+2 ∨ b=a+3) :
    representations p N d ≤ (widthPairs p N d 2).card+(widthPairs p N d 3).card := by
  rw [←Finset.card_disjSum]
  let f (z : ℕ×ℕ) : ℕ⊕ℕ := if z.2=z.1+2 then .inl z.1 else .inr z.1
  apply Finset.card_le_card_of_injOn f
  · rintro ⟨a,b⟩ h
    obtain ⟨hb,he⟩ := Finset.mem_filter.mp h
    obtain ⟨an,bn⟩ := Finset.mem_product.mp hb
    have ha := Finset.mem_range.mp an
    have hh := Finset.mem_range.mp bn
    change p b-p a=d at he
    change f (a,b)∈(widthPairs p N d 2).disjSum (widthPairs p N d 3)
    obtain l|l := length a b (by omega) (by omega) he
    · subst b
      simp only [f,if_true,Finset.inl_mem_disjSum,widthPairs,Finset.mem_filter,Finset.mem_range]
      exact ⟨by omega,by omega,he⟩
    · subst b
      simp only [f,if_neg (by omega : a+3≠a+2),Finset.inr_mem_disjSum,widthPairs,Finset.mem_filter,Finset.mem_range]
      exact ⟨by omega,by omega,he⟩
  · rintro ⟨a,b⟩ ha ⟨a',b'⟩ hb eq
    dsimp only [f] at eq
    have aa : a=a' := by split_ifs at eq <;> simp_all
    subst a'
    have ea : p b-p a=d := (Finset.mem_filter.mp ha).2
    have eb : p b'-p a=d := (Finset.mem_filter.mp hb).2
    have ee : p b=p b' := by omega
    exact Prod.ext rfl (hp.injective ee)

private theorem two_key_bound {H t m u : ℕ} (ht : t ≤ H) (valid : low m ≤ H)
    (hu : u < span H m) (h : H+low m+(if u+1=span H m then 2 else u%2)=H+t) :
    (if u+1=span H m then H-t else u/2) < H-t+1 := by
  by_cases e : u+1=span H m <;> simp only [e,if_true,if_false] at * <;> dsimp only [span,low] at * <;> omega

private theorem two_key_inj {H t m n u v : ℕ} (ht : t ≤ H) (x : low m ≤ H) (y : low n ≤ H)
    (hu : u < span H m) (hv : v < span H n)
    (h : H+low m+(if u+1=span H m then 2 else u%2)=H+t)
    (i : H+low n+(if v+1=span H n then 2 else v%2)=H+t)
    (eq : (if u+1=span H m then H-t else u/2)=(if v+1=span H n then H-t else v/2)) :
    m=n ∧ u=v := by
  by_cases a : u+1=span H m <;> by_cases b : v+1=span H n <;>
    simp only [a,b,if_true,if_false] at h i eq <;> dsimp only [span,low] at * <;> omega

theorem two_count {H t N : ℕ} (hp : 0 < t) (hl : t ≤ H)
    (bound : ∀ a < N, low (blockAt H a) ≤ H) :
    (widthPairs (regularPoint H) N (H+t) 2).card ≤ H-t+1 := by
  let f (a : ℕ) := if localIndex H a+1=span H (blockAt H a) then H-t else (localIndex H a)/2
  have info {a : ℕ} (ha : a∈widthPairs (regularPoint H) N (H+t) 2) :
      let m := blockAt H a
      let u := localIndex H a
      u < span H m ∧ a=startTime H m+u ∧ low m ≤ H ∧
      H+low m+(if u+1=span H m then 2 else u%2)=H+t := by
    have hn := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have he := (Finset.mem_filter.mp ha).2.2
    obtain ⟨e,hu⟩ := local_address H a
    refine ⟨hu,e,bound _ hn,?_⟩
    change jump H a=H+t at he
    change localIndex H a < span H (blockAt H a) at hu
    change a=startTime H (blockAt H a)+localIndex H a at e
    rw [←jump_formula (bound a hn) hu,←e]
    exact he
  conv_rhs => rw [←Finset.card_range (H-t+1)]
  apply Finset.card_le_card_of_injOn f
  · intro a ha
    obtain ⟨hu,_,hv,he⟩ := info ha
    apply Finset.mem_range.mpr
    exact two_key_bound hl hv hu he
  · intro a ha b hb eq
    obtain ⟨ua,ea,va,ha'⟩ := info ha
    obtain ⟨ub,eb,vb,hb'⟩ := info hb
    obtain ⟨same,uu⟩ := two_key_inj hl va vb ua ub ha' hb' eq
    rw [same,uu] at ea
    exact ea.trans eb.symm

theorem regular_lengths {H t N : ℕ} (ht : 0 < t) (hl : t ≤ H) (tail : N ≤ rowTime H H)
    {a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) (eq : regularPoint H b-regularPoint H a=H+t) :
    b=a+2 ∨ b=a+3 := by
  have before : a < b := by by_contra! h; have := (regular_strict H).monotone h; omega
  have valid := (row_band (H:=H) (a:=0) (b:=H) (t:=a) (Nat.zero_le _) (le_refl H)
    (by simp [rowTime]) (by omega)).2.2
  have ub := gap_at_most valid
  have after : a+2 ≤ b := by
    by_contra! h
    have e : b=a+1 := by omega
    rw [e] at eq
    omega
  by_contra! e
  have four : a+4 ≤ b := by omega
  have j₁ := regular_advance (H:=H) (t:=a) (last:=H) (by omega) (le_refl H)
  have j₂ := regular_advance (H:=H) (t:=a+2) (last:=H) (by omega) (le_refl H)
  change H+1 ≤ regularPoint H (a+4)-regularPoint H (a+2) at j₂
  have le := (regular_strict H).monotone four
  have mono := (regular_strict H).monotone (show a ≤ a+2 by omega)
  have mono' := (regular_strict H).monotone (show a+2 ≤ a+4 by omega)
  omega

end OMA.QuotaConstruction


namespace OMA.QuotaConstruction

theorem first_only {H a : ℕ} (hH : 0 < H) (valid : low (blockAt H a) ≤ H)
    (gap : gapValue (regularPoint H) a=1) : a=0 := by
  have v : low 0 ≤ H := by simp [low]; omega
  have b : blockAt H 0=0 := by
    apply blockAt_of (m:=0) (by simp [startTime])
    simp [startTime,span]
  have g : gapValue (regularPoint H) 0=1 := by
    simpa [startTime,low] using (gap_local (u:=0) v (by simp [span]))
  have va := label_bounds valid
  have vb := label_bounds (b.symm ▸ v)
  apply label_unique valid (b.symm ▸ v) _ (gap.trans g.symm)
  omega

def triCode (H a : ℕ) := let m:=blockAt H a; let u:=localIndex H a
  if u+1=span H m then 3 else if u+2=span H m then 2 else u%2

theorem three_info {H t N a : ℕ} (tail : N ≤ rowTime H H)
    (ha : a∈widthPairs (regularPoint H) N (H+t) 3) :
    3 ≤ t ∧ 2*low (blockAt H a) ≤ t ∧ triCode H a < 4 ∧
    jump H a+gapValue (regularPoint H) (a+2)=H+t := by
  obtain ⟨hn,haN,he⟩ := Finset.mem_filter.mp ha
  have va := (row_band (H:=H) (a:=0) (b:=H) (t:=a) (Nat.zero_le _) (le_refl _)
    (by simp [rowTime]) (by omega)).2.2
  have vb := (row_band (H:=H) (a:=0) (b:=H) (t:=a+2) (Nat.zero_le _) (le_refl _)
    (by simp [rowTime]) (by omega)).2.2
  have h₁ := (regular_strict H).monotone (show a ≤ a+2 by omega)
  have h₂ := (regular_strict H).monotone (show a+2 ≤ a+3 by omega)
  have sum : jump H a+gapValue (regularPoint H) (a+2)=H+t := by
    change regularPoint H (a+2)-regularPoint H a + (regularPoint H (a+3)-regularPoint H (a+2))=H+t
    omega
  have up := (jump_bounds va).1
  have bl := blockAt_mono H (show a ≤ a+2 by omega)
  have hi := label_bounds vb
  have ll : low (blockAt H a) ≤ gapValue (regularPoint H) (a+2) := by
    have seq : low (blockAt H a) ≤ low (blockAt H (a+2)) := by dsimp [low]; omega
    apply seq.trans (le_trans _ hi.2.1)
    unfold rowLabel
    omega
  have lowPos : 0 < low (blockAt H a) := by simp [low]
  have g2 : 2 ≤ gapValue (regularPoint H) (a+2) := by
    by_contra! h
    have one := first_only (by omega : 0 < H) vb (by omega)
    omega
  refine ⟨by omega,by omega,?_,sum⟩
  dsimp only [triCode]
  split_ifs <;> omega

private theorem end_codes {u v L : ℕ} (hu : u<L) (hv : v<L)
    (code : (if u+1=L then 3 else if u+2=L then 2 else u%2)=
        (if v+1=L then 3 else if v+2=L then 2 else v%2)) :
    (L≤u+2 → u=v) ∧ (u+2<L → v+2<L ∧ u%2=v%2) := by
  split_ifs at code <;> omega

private theorem gap_code_injective {u v H l : ℕ} (ul : u<2*(H-l)+1)
    (vl : v<2*(H-l)+1) (par : u%2=v%2)
    (eq : (if (u+2)%2=0 then l+(u+2)/2 else H-(u+2)/2)=
        (if (v+2)%2=0 then l+(v+2)/2 else H-(v+2)/2)) (uu : u+2<2*(H-l)+1)
    (vv : v+2<2*(H-l)+1) : u=v := by
  split_ifs at eq <;> omega


theorem three_count {H t N : ℕ} (tail : N ≤ rowTime H H) :
    (widthPairs (regularPoint H) N (H+t) 3).card ≤ 
      (if 3 ≤ t then (((t-2)/4)+1)*4 else 0) := by
  let A := widthPairs (regularPoint H) N (H+t) 3
  by_cases small : t < 3
  · rw [if_neg (by omega : ¬3 ≤ t)]
    have e : A=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun a ha => by have h := (three_info tail ha).1; omega)
    change A.card ≤ 0
    rw [e,Finset.card_empty]
  · rw [if_pos (by omega : 3 ≤ t)]
    let M := (t-2)/4+1
    let S := Finset.range M ×ˢ Finset.range 4
    have cs : S.card=M*4 := by simp [S]
    change A.card ≤ M*4
    rw [←cs]
    let enc (a : ℕ) := (blockAt H a,triCode H a)
    apply Finset.card_le_card_of_injOn enc
    · intro a ha
      obtain ⟨_,bound,q,_⟩ := three_info tail ha
      apply Finset.mem_product.mpr
      exact ⟨Finset.mem_range.mpr (by dsimp [M,enc,low] at *; omega),Finset.mem_range.mpr q⟩
    · intro a ha b hb eq
      obtain ⟨_,_,_,ga⟩ := three_info tail ha
      obtain ⟨_,_,_,gb⟩ := three_info tail hb
      change (blockAt H a,triCode H a)=(blockAt H b,triCode H b) at eq
      simp only [Prod.mk.injEq] at eq
      obtain ⟨em,ec⟩ := eq
      let m := blockAt H a
      let u := localIndex H a
      let v := localIndex H b
      have ea : a=startTime H m+u := index_loc H a
      have eb : b=startTime H m+v := by simpa only [m,v,em] using index_loc H b
      have ua : u < span H m := index_bounds H a
      have ub : v < span H m := by simpa only [m,v,em] using index_bounds H b
      have limA := (Finset.mem_filter.mp ha).2.1
      have valid : low m ≤ H := (row_band (H:=H) (a:=0) (b:=H) (t:=a) (Nat.zero_le _) (le_refl H)
        (by simp [rowTime]) (by omega)).2.2
      have codes : (if u+1=span H m then 3 else if u+2=span H m then 2 else u%2)=
          (if v+1=span H m then 3 else if v+2=span H m then 2 else v%2) := by
        simpa only [triCode,m,u,v,em] using ec
      have info := end_codes ua ub codes
      by_cases edge : u+2 ≥ span H m
      · have hs : u=v := info.1 edge
        omega
      · have ine : u+2<span H m := Nat.lt_of_not_ge edge
        have e' : v+2 < span H m := (info.2 ine).1
        have pa : u%2=v%2 := (info.2 ine).2
        have ja : jump H a=H+low m+u%2 := by
          rw [ea,jump_formula valid ua,if_neg (by omega)]
        have jb : jump H b=H+low m+v%2 := by
          rw [eb,jump_formula valid ub,if_neg (by omega)]
        have fa := gap_local (u:=u+2) valid (by omega)
        have fb := gap_local (u:=v+2) valid e'
        have eqs : gapValue (regularPoint H) (a+2)=gapValue (regularPoint H) (b+2) := by
          rw [ja,pa] at ga
          rw [jb] at gb
          omega
        rw [ea,eb,Nat.add_assoc,Nat.add_assoc,fa,fb] at eqs
        dsimp only [span] at ua ub
        have same : u=v := gap_code_injective ua ub pa eqs ine e'
        omega

theorem regular_short {H t N : ℕ} (ht : 0 < t) (hl : t ≤ H) (tail : N ≤ rowTime H H) :
    representations (regularPoint H) N (H+t) ≤ H+t-1 := by
  have a := two_three (N:=N) (regular_strict H) (by omega : 0 < H+t)
    (fun _ _ ha hb eq => regular_lengths ht hl tail ha hb eq)
  have b := two_count (N:=N) ht hl (by
    intro v hv
    exact (row_band (H:=H) (a:=0) (b:=H) (t:=v) (Nat.zero_le _) (le_refl _)
      (by simp [rowTime]) (by omega)).2.2)
  have c := three_count (t:=t) tail
  split_ifs at c <;> omega

end OMA.QuotaConstruction


namespace OMA.QuotaConstruction

def compressed (j t : ℕ) := if t < 3*j then 2*(t/3)+min (t%3) 1 else t-j

def extra (j t : ℕ) := t-compressed j t

theorem compression_facts (j t : ℕ) :
    compressed j t ≤ t ∧ compressed j t ≤ compressed j (t+1) ∧
    compressed j (t+1) ≤ compressed j t+1 ∧ compressed j t < compressed j (t+2) ∧
    extra j t ≤ extra j (t+1) := by
  unfold extra compressed
  split_ifs <;> omega

theorem compressed_mono (j : ℕ) : Monotone (compressed j) :=
  monotone_nat_of_le_succ (fun t => (compression_facts j t).2.1)

theorem extra_mono (j : ℕ) : Monotone (extra j) :=
  monotone_nat_of_le_succ (fun t => (compression_facts j t).2.2.2.2)

theorem compression_sum (j t : ℕ) : compressed j t+extra j t=t :=
  Nat.add_sub_of_le (compression_facts j t).1

theorem compression_position {H j : ℕ} (small : 2*j < H+1) (hh : 0 < H) (t : ℕ) :
    construction H j t=regularPoint H (compressed j t)+extra j t*(H+1) := by
  unfold construction
  rw [if_pos small]
  let K := H+1
  obtain ⟨cut,cutpos⟩ := small_cut small hh
  by_cases isPrefix : t < 3*j
  · rw [join_left (by omega : t ≤ 3*j)]
    rw [triplePrefix,if_pos isPrefix.le]
    let u := t/3
    have lim : u < j := by dsimp [u]; omega
    have timeE : 2*u ≤ span H 0 := by dsimp [span,low]; omega
    have timeO : 2*u+1 ≤ span H 0 := by dsimp [span,low]; omega
    have even := coord_at H 0 (2*u) timeE
    have odd := coord_at H 0 (2*u+1) timeO
    simp only [startTime,startPoint,Nat.zero_add,low,Nat.mul_zero,site_even,site_odd] at even odd
    rcases (show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega) with r|r|r
    · have e : t=3*u := by dsimp [u]; omega
      have y : compressed j t=2*u := by simp [compressed,isPrefix,r,u]
      have z : extra j t=u := by dsimp [extra]; omega
      rw [y,z,e,tri_site0,even]
      ring
    · have e : t=3*u+1 := by dsimp [u]; omega
      have y : compressed j t=2*u+1 := by simp [compressed,isPrefix,r,u]
      have z : extra j t=u := by dsimp [extra]; omega
      rw [y,z,e,tri_site1,odd]
      ring
    · have e : t=3*u+2 := by dsimp [u]; omega
      have y : compressed j t=2*u+1 := by simp [compressed,isPrefix,r,u]
      have z : extra j t=u+1 := by dsimp [extra]; omega
      rw [y,z,e,tri_site2,odd]
      ring
  · let u := t-3*j
    have e : t=3*j+u := by dsimp [u]; omega
    have y : compressed j t=2*j+u := by dsimp [compressed,u]; split_ifs <;> omega
    have z : extra j t=j := by dsimp [extra]; omega
    rw [y,z,e,join_right]
    have h := (regular_strict H).monotone (Nat.le_add_right (2*j) u)
    have start : triplePrefix (H+1) j (3*j)=j*(2*(H+1)) := by simp [triplePrefix,tri_site0]
    simp only [start,shift,Nat.add_zero,cutpos]
    rw [cutpos] at h
    have m : j*(2*(H+1))=2*(j*(H+1)) := by ring
    omega

theorem unchanged_unique {j a b c d : ℕ} (ab : a < b) (cd : c < d)
    (l : compressed j a=compressed j c) (_r : compressed j b=compressed j d)
    (e : extra j a=extra j b) (f : extra j c=extra j d) : a=c := by
  have close {x y : ℕ} (h : compressed j x=compressed j y) : y < x+2 := by
    by_contra! hn
    have h₁ := (compression_facts j x).2.2.2.1
    have h₂ := compressed_mono j hn
    omega
  have u := close l
  have u' := close l.symm
  have e₁ := compression_sum j a
  have e₂ := compression_sum j c
  rcases lt_trichotomy a c with h|h|h
  · have z := extra_mono j (show c ≤ b by omega)
    omega
  · exact h
  · have z := extra_mono j (show a ≤ d by omega)
    omega

theorem changed_shape {H j t a b : ℕ} (sml : 2*j < H+1) (hh : 0 < H)
    (hn : b ≤ totalGaps H j) (ab : a < b) (ht : 0 < t) (hl : t < H+1)
    (dist : construction H j b-construction H j a=H+1+t)
    (change' : extra j a≠extra j b) :
    b=a+2 ∧ a < 3*j ∧
      ((a%3=0 ∧ t=1+a/3) ∨ (a%3=1 ∧ t=H-a/3)) := by
  let A := compressed j a
  let B := compressed j b
  let E := extra j a
  let F := extra j b
  let K := H+1
  have leAB : A ≤ B := compressed_mono j ab.le
  have leEF : E ≤ F := extra_mono j ab.le
  have leX := (regular_strict H).monotone leAB
  have ex : regularPoint H A+E*K+(K+t)=regularPoint H B+F*K := by
    rw [compression_position sml hh,compression_position sml hh] at dist
    change regularPoint H B+F*K-(regularPoint H A+E*K)=K+t at dist
    dsimp only [K] at *
    omega
  have step : F=E+1 := by
    by_contra! hn'
    have low : E+2 ≤ F := by change E≠F at change'; omega
    have w := Nat.mul_le_mul_right K low
    dsimp only [K] at *
    nlinarith
  have diff : regularPoint H B-regularPoint H A=t := by
    rw [step,Nat.succ_mul] at ex
    omega
  have pos : A < B := by
    by_contra! hn
    have er : A=B := by omega
    rw [er,Nat.sub_self] at diff
    omega
  have bound : B ≤ rowTime H H := by
    dsimp [B,compressed]
    have cut := (small_cut sml hh).1
    dsimp [totalGaps] at hn
    split_ifs <;> omega
  have one : B=A+1 := by
    by_contra! he
    have s := regular_advance (H:=H) (t:=A) (last:=H) (by omega) (le_refl H)
    have y := (regular_strict H).monotone (show A+2 ≤ B by omega)
    omega
  have as : A+E=a := compression_sum j a
  have bs : B+F=b := compression_sum j b
  have pair : b=a+2 := by omega
  have pre : a < 3*j := by
    by_contra! hn'
    change extra j a≠extra j b at change'
    simp only [extra,compressed,if_neg (by omega : ¬a < 3*j),if_neg (by omega : ¬b < 3*j)] at change'
    omega
  have rne : a%3≠2 := by
    by_contra! he
    change compressed j b=compressed j a+1 at one
    simp only [compressed,if_pos pre,he] at one
    split_ifs at one <;> omega
  have hsmall : a/3 < j := by omega
  have loc : A < span H 0 := by
    dsimp [A,compressed,span,low]
    split_ifs <;> omega
  have hv : low 0 ≤ H := by dsimp [low]; omega
  have g := gap_local hv loc
  simp only [startTime,Nat.zero_add,low,Nat.mul_zero] at g
  rw [one] at diff
  change gapValue (regularPoint H) A=t at diff
  rw [g] at diff
  simp only [A,compressed,if_pos pre] at diff
  refine ⟨pair,pre,?_⟩
  rcases (show a%3=0 ∨ a%3=1 by omega) with h|h
  · left; refine ⟨h,?_⟩
    simp [h] at diff
    omega
  · right; refine ⟨h,?_⟩
    simp only [h,Nat.min_self] at diff
    split_ifs at diff <;> omega

end OMA.QuotaConstruction


namespace OMA.QuotaConstruction

theorem small_near {H j t : ℕ} (hh : 0 < H) (sml : 2*j < H+1) (ht : 0 < t) (lim : t+1 ≤ H) :
    representations (construction H j) (totalGaps H j) (H+1+t) ≤ H+1+t := by
  let G := construction H j
  let N := totalGaps H j
  let Y := rowTime H H
  let d := H+1+t
  let A := rawPairs G N d
  let B := rawPairs (regularPoint H) Y d
  have bound := regular_short (H:=H) (t:=t+1) (N:=Y) (by omega) lim (le_refl _)
  have same : H+(t+1)=d := by dsimp [d]; omega
  rw [same] at bound
  change B.card ≤ d-1 at bound
  have cap (b : ℕ) (hb : b ≤ N) : compressed j b ≤ Y := by
    have cut := (small_cut sml hh).1
    change b ≤ rowTime H H+j at hb
    dsimp [compressed,Y]
    split_ifs <;> omega
  let enc (z : ℕ×ℕ) : (ℕ×ℕ)⊕Unit := if extra j z.1=extra j z.2 then
    .inl (compressed j z.1,compressed j z.2) else .inr ()
  have core {a b : ℕ} (hx : (a,b)∈A) : a < b ∧ b ≤ N ∧ G b-G a=d := by
    obtain ⟨hn,he⟩ := Finset.mem_filter.mp hx
    have limB := Finset.mem_range.mp (Finset.mem_product.mp hn).2
    change G b-G a=d at he
    have pos : 0 < d := by dsimp [d]; omega
    exact ⟨by by_contra! u; have y := (construction_strict H j).monotone u; change G b ≤ G a at y; omega,by omega,he⟩
  have inj : A.card ≤ (B.disjSum ({()} : Finset Unit)).card := by
    apply Finset.card_le_card_of_injOn enc
    · rintro ⟨a,b⟩ h
      obtain ⟨ab,hb,he⟩ := core h
      change enc (a,b)∈B.disjSum {()}
      by_cases e : extra j a=extra j b
      · simp only [enc,if_pos e,Finset.inl_mem_disjSum]
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by have := cap a (by omega); omega),
          Finset.mem_range.mpr (by have := cap b hb; omega)⟩,?_⟩
        change construction H j b-construction H j a=d at he
        rw [compression_position sml hh,compression_position sml hh,e] at he
        simpa only [Nat.add_sub_add_right] using he
      · simp [enc,e]
    · rintro ⟨a,b⟩ x ⟨c,f⟩ y eq
      obtain ⟨ab,hb,he⟩ := core x
      obtain ⟨cf,hf,he'⟩ := core y
      dsimp only [enc] at eq
      by_cases e : extra j a=extra j b <;> by_cases g : extra j c=extra j f
      · simp only [if_pos e,if_pos g,Sum.inl.injEq,Prod.mk.injEq] at eq
        have ac := unchanged_unique ab cf eq.1 eq.2 e g
        rw [←ac] at he'
        have pos : 0 < d := by dsimp [d]; omega
        have eb : G b=G f := by omega
        exact Prod.ext ac ((construction_strict H j).injective eb)
      · simp [e,g] at eq
      · simp [e,g] at eq
      · obtain ⟨aend,ac,ar⟩ := changed_shape sml hh hb ab ht (by omega : t < H+1) he e
        obtain ⟨cend,cc,cr⟩ := changed_shape sml hh hf cf ht (by omega : t < H+1) he' g
        have matchA : a=c := by rcases ar with h|h <;> rcases cr with h'|h' <;> omega
        exact Prod.ext matchA (by change b=f; omega)
  rw [Finset.card_disjSum,Finset.card_singleton] at inj
  change A.card ≤ d
  dsimp [d] at *
  omega

theorem mixed_near {H j t : ℕ} (hj : 0 < j) (hJ : j ≤ H+1) (large : H+1 ≤ 2*j)
    (ht : 0 < t) (lim : t+2 ≤ j) :
    representations (construction H j) (totalGaps H j) (H+1+t) ≤ H+1+t := by
  let K := H+1
  let N := rowTime K j
  let M := rowTime H H-rowTime H j
  let p := regularPoint K
  let q := shift (regularPoint H) (rowTime H j)
  let g := join p N q
  let d := K+t
  have hp := regular_strict K
  have hq := shift_strict (regular_strict H) (rowTime H j)
  have hg : StrictMono g := join_mono hp hq N
  have e := rowTime_next hJ
  have c : rowTime H j ≤ rowTime H H := by rw [←time_extend H]; exact rowTime_mono H hJ
  have total : totalGaps H j=N+M := by dsimp [N,M,K,totalGaps]; omega
  have ht' : t ≤ K := by dsimp [K]; omega
  have tail : N ≤ rowTime K K := rowTime_mono K hJ
  have base := regular_short (N:=N) ht ht' tail
  change representations p N d ≤ d-1 at base
  have into : rawPairs g (N+M) d⊆rawPairs p N d := by
    rintro ⟨a,b⟩ h
    obtain ⟨hn,he⟩ := Finset.mem_filter.mp h
    have boundB := Finset.mem_range.mp (Finset.mem_product.mp hn).2
    change g b-g a=d at he
    have pos : 0 < d := by dsimp [d,K]; omega
    have hab : a < b := by by_contra! y; have z := hg.monotone y; omega
    have top : b ≤ N := by
      by_contra! outside
      have nz : 0 < M := by omega
      have hr : j < H := by by_contra! h'; have w := rowTime_mono H h'; dsimp [M] at nz; omega
      by_cases left : a < N
      · have np : 0 < N := by omega
        have sc := middle_seam (t:=N-1) hj hr (by change N-1+1=N; omega)
        have hg₁ := join_gap_left (p:=p) (q:=q) (N:=N) (show N-1 < N by omega)
        have hg₂ := join_gap_right (p:=p) hq N 0
        simp only [Nat.add_zero] at hg₂
        change K+j ≤ gapValue p (N-1)+gapValue q 0 at sc
        rw [←hg₁,←hg₂] at sc
        change K+j ≤ gapValue g (N-1)+gapValue g N at sc
        have eq := gap_sum hg (N-1)
        rw [show N-1+1=N by omega,show N-1+2=N+1 by omega] at eq
        have l := hg.monotone (show a ≤ N-1 by omega)
        have r := hg.monotone (show N+1 ≤ b by omega)
        change g b-g a=K+t at he
        omega
      · let u := a-N
        let v := b-N
        have ea : a=N+u := by dsimp [u]; omega
        have eb : b=N+v := by dsimp [v]; omega
        have bound : rowTime H j+u < rowTime H H := by dsimp [M] at boundB; omega
        have band := row_band hr.le (le_refl H) (Nat.le_add_right _ u) bound
        have diff : q v-q u=d := by
          change join p N q b-join p N q a=d at he
          rw [ea,eb,join_right,join_right] at he
          have ha := hq.monotone (Nat.zero_le u)
          have hb := hq.monotone (Nat.zero_le v)
          change q 0 ≤ q u at ha
          change q 0 ≤ q v at hb
          omega
        have ju := (jump_bounds band.2.2).1
        dsimp only [low,jump] at ju
        have hmono := regular_strict H
        by_cases two : u+2 ≤ v
        · have l := hmono.monotone (show rowTime H j+u+2 ≤ rowTime H j+v by omega)
          have z := hmono.monotone (show rowTime H j+u ≤ rowTime H j+u+2 by omega)
          dsimp [q,shift,d,K] at diff
          omega
        · have ev : v=u+1 := by omega
          have gcap := gap_at_most band.2.2
          dsimp [q,shift,d,K] at diff
          rw [ev,←Nat.add_assoc] at diff
          omega
    apply Finset.mem_filter.mpr
    apply And.intro (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩)
    change p b-p a=d
    change join p N q b-join p N q a=d at he
    rwa [join_left top,join_left (by omega : a ≤ N)] at he
  have sizes := Finset.card_le_card into
  change representations g (N+M) d ≤ representations p N d at sizes
  unfold construction
  rw [if_neg (by omega : ¬2*j < H+1),total]
  change representations g (N+M) d ≤ d
  omega

end OMA.QuotaConstruction


namespace OMA.QuotaConstruction

private theorem reg_coarse (H d lo hi trim : ℕ) :
    regularBound H d lo hi trim ≤ 4*(d/(H+1))+4+
      (active H d lo hi).card*(H+1)+3*(hi+1-lo) := by
  have hf := flat_coarse H d lo hi trim
  have hb := base_coarse H d
  have hn := drop_coarse H d lo hi
  have he := edge_coarse H d lo hi
  unfold regularBound
  omega

private theorem active_small {H d : ℕ} (hH : 0<H) (hd : 0<d) :
    (active H d 0 ((H-1)/2)).card ≤ (d/(H+1))/2+6 := by
  apply le_trans _ (active_merged (K:=H+1) (d:=d) (by omega) hd (active H d 0 ((H-1)/2)) ∅ ?_ (by simp))
  · simp
  · intro s hs
    simp only [Finset.union_empty,active,Finset.mem_filter,Finset.mem_Icc] at hs
    dsimp [low] at hs
    omega

private theorem active_big {H d j : ℕ} (hH : 0<H) (hd : 0<d) (hj : j≤H+1) (hj0 : 0<j) :
    (active (H+1) d 0 ((j-1)/2)).card+(active H d (j/2) ((H-1)/2)).card ≤
      (d/(H+1))/2+6 := by
  apply active_merged (K:=H+1) (d:=d) (by omega) hd
  · intro s hs
    rcases Finset.mem_union.mp hs with hm|hm <;>
      simp only [active,Finset.mem_filter,Finset.mem_Icc,low] at hm <;> omega
  · let I := Finset.Icc (H+1+j-1) (H+1+j+1)
    have h : active (H+1) d 0 ((j-1)/2) ∩ active H d (j/2) ((H-1)/2) ⊆ I := by
      intro s hs
      obtain ⟨a,b⟩ := Finset.mem_inter.mp hs
      simp only [active,Finset.mem_filter,Finset.mem_Icc,low] at a b
      apply Finset.mem_Icc.mpr
      omega
    apply (Finset.card_le_card h).trans
    dsimp [I]
    rw [Nat.card_Icc]
    omega

private theorem coarse_envelope {H d j : ℕ} (hH : 0<H) (hd : 0<d) (hj : j≤H+1) :
    envelope H j d ≤ ((d/(H+1))/2+6)*(H+2)+5*(H+1)+11*(d/(H+1))+20 := by
  let Q := d/(H+1)
  change envelope H j d ≤ (Q/2+6)*(H+2)+5*(H+1)+11*Q+20
  unfold envelope
  by_cases small : 2*j<H+1
  · rw [if_pos small]
    have hp := prefix_coarse (H+1) j d
    have hr := reg_coarse H d 0 ((H-1)/2) j
    have hc := active_small hH hd
    have hw : (active H d 0 ((H-1)/2)).card*(H+1) ≤ (Q/2+6)*(H+2) :=
      Nat.mul_le_mul hc (by omega)
    change regularBound H d 0 ((H-1)/2) j ≤ 4*Q+4+_+_ at hr
    change prefixBound (H+1) j d + regularBound H d 0 ((H-1)/2) j+(2*Q+1) ≤ _
    omega
  · rw [if_neg small]
    let A := active (H+1) d 0 ((j-1)/2)
    let B := active H d (j/2) ((H-1)/2)
    have hw : A.card*(H+2)+B.card*(H+1) ≤ (Q/2+6)*(H+2) := by
      have h := Nat.mul_le_mul_right (H+2) (active_big hH hd hj (by omega))
      change (A.card+B.card)*(H+2) ≤ (Q/2+6)*(H+2) at h
      rw [Nat.add_mul] at h
      exact (Nat.add_le_add_left (Nat.mul_le_mul_left B.card (by omega : H+1≤H+2)) _).trans h
    have h₁ := reg_coarse (H+1) d 0 ((j-1)/2) 0
    have h₂ := reg_coarse H d (j/2) ((H-1)/2) 0
    have hq : d/(H+1+1)≤Q := Nat.div_le_div_left (by omega) (by omega)
    change regularBound (H+1) d 0 ((j-1)/2) 0 ≤ 4*(d/(H+1+1))+4+A.card*(H+2)+_ at h₁
    change regularBound H d (j/2) ((H-1)/2) 0 ≤ 4*Q+4+B.card*(H+1)+_ at h₂
    change _ + (if j<H then _ + (2*Q+1) else 0) ≤ _
    split_ifs <;> omega

theorem high_arithmetic {K d : ℕ} (hK : 64≤K) (hd : 40*K≤d) :
    ((d/K)/2+6)*(K+1)+5*K+11*(d/K)+20 ≤ d := by
  let Q := d/K
  have hp : 0<K := by omega
  have hq : 40≤Q := (Nat.le_div_iff_mul_le hp).mpr hd
  have hm : Q*K≤d := Nat.div_mul_le_self _ _
  have half (x : ℕ) : 2*(x/2) ≤ x := by omega
  have w := Nat.mul_le_mul_right (K+1) (half Q)
  have eQ : Q=(Q-40)+40 := by omega
  have eK : K=(K-64)+64 := by omega
  have hprod : 40*K+64*Q ≤ Q*K+40*64 := by
    nlinarith [Nat.zero_le ((Q-40)*(K-64)),congrArg (fun z => z*K) eQ,
      congrArg (fun z => (Q-40)*z) eK]
  change (Q/2+6)*(K+1)+5*K+11*Q+20≤d
  nlinarith

theorem high_quota {H j d : ℕ} (hK : 64≤H+1) (hj : j≤H+1) (hd : 40*(H+1)≤d) :
    representations (construction H j) (totalGaps H j) d ≤ d := by
  have g := construction_envelope (H:=H) (j:=j) (d:=d) (by omega) hj (by omega)
  exact g.trans ((coarse_envelope (by omega) (by omega) hj).trans (high_arithmetic hK hd))

end OMA.QuotaConstruction

namespace OMA.QuotaConstruction

theorem range128 {K d : ℕ} (hk : 128 ≤ K) (hd : 8*K ≤ d) :
    ((d/K)/2+1)*(K+2)+1+2*K+8*(d/K)+15 ≤ d := by
  let Q := d/K
  have q8 : 8 ≤ Q := (Nat.le_div_iff_mul_le (by omega : 0<K)).mpr hd
  have qk : Q*K ≤ d := Nat.div_mul_le_self _ _
  have e : 2*(Q/2) ≤ Q := by omega
  have w := Nat.mul_le_mul_right (K+2) e
  have prod : 8*K+128*Q ≤ Q*K+1024 := by
    have a : Q=Q-8+8 := by omega
    have b : K=K-128+128 := by omega
    nlinarith [Nat.zero_le ((Q-8)*(K-128)),congrArg (fun z => z*K) a,congrArg (fun z => (Q-8)*z) b]
  change (Q/2+1)*(K+2)+1+2*K+8*Q+15 ≤ d
  nlinarith

theorem large128 {H j d : ℕ} (size : 128 ≤ H+1) (hj : 0 < j) (hJ : j ≤ H+1) (hd : 0 < d) :
    representations (construction H j) (totalGaps H j) d ≤ d := by
  by_cases low : d ≤ H+1
  · by_cases sm : 2*j < H+1
    · rcases eq_or_lt_of_le low with e|h
      · rw [e]
        exact small_max sm hj
      · exact small_low sm hj hd h
    · exact middle_quota hJ hj (by omega) hd low
  by_cases near : d < H+1+24
  · let t := d-(H+1)
    have ht : 0<t := by dsimp [t]; omega
    have eq : H+1+t=d := by dsimp [t]; omega
    rw [←eq]
    by_cases sm : 2*j<H+1
    · exact small_near (by omega) sm ht (by omega)
    · exact mixed_near hj hJ (by omega) ht (by omega)
  by_cases middle : d<4*(H+1)
  · exact (construction_envelope (by omega) hJ (by omega)).trans (near128 size hj hJ (by omega) middle)
  by_cases high : d<40*(H+1)
  · have upper : d/(H+1)<40 := (Nat.div_lt_iff_lt_mul (by omega)).mpr high
    have tiny : d<(H+1)*(H+1)/2 := by
      have wide := Nat.mul_le_mul_right (H+1) (show 80≤H+1 by omega)
      omega
    have e := construction_envelope (by omega : 0<H) hJ (by omega : H+2≤d)
    apply e.trans
    by_cases eight : 8*(H+1)≤d
    · have z := merged_envelope (by omega : 64≤H+1) hj hJ (by omega : H+2≤d) high tiny
      have w := weighted_coarse (by omega : 0<H+1) (by omega : 0<d)
      have r := range128 size eight
      omega
    · have q : d/(H+1)<8 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      have z := improved_small_Q (by omega : 64≤H+1) hj hJ (by omega : H+1<d) high tiny (le_refl _) (by omega)
      exact z.trans (moderate_arithmetic size (by omega) (by omega))
  · exact high_quota (by omega) hJ (by omega)

end OMA.QuotaConstruction


namespace OMA.QuotaConstruction

def evalDigits (B n : ℕ) (f : ℕ→ℕ) := ∑ i ∈ Finset.range n, f i*B^i

theorem eval_succ (B n : ℕ) (f : ℕ→ℕ) :
    evalDigits B (n+1) f=f 0+B*evalDigits B n (fun i => f (i+1)) := by
  simp only [evalDigits,Finset.sum_range_succ',pow_succ,Nat.pow_zero,Nat.mul_one,Finset.mul_sum]
  rw [Nat.add_comm]
  apply congrArg (fun z => f 0+z)
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem radix_digit {B : ℕ} (hB : 0 < B) (n r : ℕ) (hr : r < n) (f : ℕ→ℕ)
    (small : ∀ i < n, f i < B) : evalDigits B n f/B^r%B=f r := by
  induction n generalizing r f with
  | zero => omega
  | succ n ih =>
    rw [eval_succ]
    have front := small 0 (by omega)
    have power : (f 0+B*evalDigits B n (fun i => f (i+1)))/B=evalDigits B n (fun i => f (i+1)) := by
      rw [Nat.mul_comm B,Nat.add_mul_div_right _ _ hB,Nat.div_eq_of_lt front,Nat.zero_add]
    cases r with
    | zero => simp [Nat.add_mod,Nat.mod_eq_of_lt front]
    | succ r =>
      rw [pow_succ',←Nat.div_div_eq_div_mul,power]
      exact ih r (by omega) _ (fun i hi => small (i+1) (by omega))

def sitePoly (B N : ℕ) (p : ℕ→ℕ) := ∑ i ∈ Finset.range (N+1),B^(p i)

theorem radix_pair_count {B N d : ℕ} {p : ℕ→ℕ} (hp : StrictMono p) (width : N+1 < B)
    (hd : 0 < d) (lim : d ≤ p N) :
    representations p N d = (sitePoly B N (fun i => p N-p i)*sitePoly B N p / B^(p N+d))%B := by
  let L := p N
  let T := Finset.range (N+1) ×ˢ Finset.range (N+1)
  let index (z : ℕ×ℕ) := L-p z.1+p z.2
  let cnt (r : ℕ) := (T.filter (fun z => index z=r)).card
  have limits {a b : ℕ} (hx : (a,b)∈T) : a ≤ N ∧ b ≤ N ∧ p a ≤ L ∧ p b ≤ L := by
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hx
    have va := Finset.mem_range.mp ha
    have vb := Finset.mem_range.mp hb
    exact ⟨by omega,by omega,hp.monotone (by omega),hp.monotone (by omega)⟩
  have cap (r : ℕ) : cnt r ≤ N+1 := by
    apply le_trans _ (le_of_eq (Finset.card_range (N+1)))
    apply Finset.card_le_card_of_injOn Prod.fst
    · rintro ⟨a,b⟩ h; exact (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
    · rintro ⟨a,b⟩ x ⟨c,e⟩ y eq
      change a=c at eq
      subst c
      have l := (Finset.mem_filter.mp x).2
      have m := (Finset.mem_filter.mp y).2
      change L-p a+p b=r at l
      change L-p a+p e=r at m
      exact Prod.ext rfl (hp.injective (show p b=p e by omega))
  have product : sitePoly B N (fun i => L-p i)*sitePoly B N p=evalDigits B (2*L+1) cnt := by
    have fiber := Finset.sum_fiberwise_of_maps_to' (s:=T) (t:=Finset.range (2*L+1)) (g:=index)
      (by rintro ⟨a,b⟩ h; have hb := (limits h).2.2.2; apply Finset.mem_range.mpr; dsimp [index]; omega)
      (fun i => B^i)
    simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at fiber
    unfold evalDigits
    change _=∑ i ∈ Finset.range (2*L+1), (T.filter (fun z => index z=i)).card * B^i
    rw [fiber]
    simp only [sitePoly,T,Finset.sum_product,Finset.sum_mul,Finset.mul_sum,index,pow_add]
    rw [Finset.sum_comm]
  have target : representations p N d=cnt (L+d) := by
    unfold representations cnt
    congr 1
    ext z
    by_cases h : z∈T
    · obtain ⟨_,_,a,b⟩ := limits (a:=z.1) (b:=z.2) h
      simp only [Finset.mem_filter]
      change (z∈T ∧ p z.2-p z.1=d) ↔ (z∈T ∧ L-p z.1+p z.2=L+d)
      simp only [h,true_and]
      change p z.1 ≤ L at a
      omega
    · change (z∈T.filter _ ↔ z∈T.filter _)
      simp [h]
  rw [target]
  change _=(sitePoly B N (fun i => L-p i)*sitePoly B N p/B^(L+d))%B
  rw [product,radix_digit (by omega) _ _ (by change L+d < 2*L+1; dsimp [L]; omega) cnt (fun i _ => (cap i).trans_lt width)]

end OMA.QuotaConstruction


namespace OMA.QuotaConstruction

def candidateSites (H j : ℕ) : Sites (totalGaps H j) where
  point i := construction H j i
  increasing := by
    intro a b hab
    change (construction H j a.val : ℤ)<(construction H j b.val : ℤ)
    exact_mod_cast (construction_strict H j (show a.val<b.val from hab))

theorem actual_count (H j d : ℕ) (hd : 0<d) :
    ((candidateSites H j).distance d).card=representations (construction H j) (totalGaps H j) d := by
  let N := totalGaps H j
  let p := construction H j
  apply Finset.card_bij (fun z _ => (z.1.val,z.2.val))
  · intro z hz
    have h : (p z.2.val : ℤ) - p z.1.val = d := (Finset.mem_filter.mp hz).2
    have e : p z.2.val-p z.1.val=d := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr z.1.isLt,
      Finset.mem_range.mpr z.2.isLt⟩,e⟩
  · intro x _ y _ h
    apply Prod.ext
    · exact Fin.ext (congrArg Prod.fst h)
    · exact Fin.ext (congrArg Prod.snd h)
  · rintro ⟨a,b⟩ hz
    obtain ⟨h,e⟩ := Finset.mem_filter.mp hz
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp h
    let i : Fin (N+1) := ⟨a,Finset.mem_range.mp ha⟩
    let k : Fin (N+1) := ⟨b,Finset.mem_range.mp hb⟩
    refine ⟨(i,k),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    change (p b : ℤ)-p a=d
    change p b-p a=d at e
    omega

theorem actual_diameter {H j : ℕ} (hH : 0<H) (hj : j≤H+1) :
    (candidateSites H j).diameter=totalDiameter H j := by
  change ((construction H j (totalGaps H j) : ℤ) - construction H j 0).toNat=_
  rw [construction_end hH hj,construction_zero]
  simp

theorem basic_count {p : ℕ→ℕ} {N d : ℕ} (hp : StrictMono p) (hd : 0<d) :
    representations p N d ≤ N := by
  apply le_trans _ (le_of_eq (Finset.card_range N))
  apply Finset.card_le_card_of_injOn Prod.fst
  · rintro ⟨a,b⟩ hx
    obtain ⟨h,e⟩ := Finset.mem_filter.mp hx
    have hb := Finset.mem_range.mp (Finset.mem_product.mp h).2
    change p b-p a=d at e
    change a ∈ Finset.range N
    apply Finset.mem_range.mpr
    by_contra! hh
    have := hp.monotone (show b≤a by omega)
    omega
  · rintro ⟨a,b⟩ hx ⟨a',b'⟩ hy h
    change a=a' at h
    subst a'
    have e : p b-p a=d := (Finset.mem_filter.mp hx).2
    have e' : p b'-p a=d := (Finset.mem_filter.mp hy).2
    have eb : b=b' := hp.injective (by omega)
    exact Prod.ext rfl eb

end OMA.QuotaConstruction

namespace OMA.QuotaConstruction

def marks : List ℕ→ℕ→ℕ
  | [], i => i
  | _::_, 0 => 0
  | g::L, i+1 => g+marks L i

theorem marks_zero (L : List ℕ) : marks L 0=0 := by cases L <;> rfl

theorem marks_end (L : List ℕ) : marks L L.length=L.sum := by
  induction L with
  | nil => rfl
  | cons g L ih => simp [marks,ih]

theorem marks_mono {L : List ℕ} (h : ∀ x∈L, 0 < x) : StrictMono (marks L) := by
  induction L with
  | nil => exact strictMono_id
  | cons g L ih =>
    have p := h g (by simp)
    have tail := ih (fun x hx => h x (by simp [hx]))
    apply strictMono_nat_of_lt_succ
    intro t
    cases t with
    | zero => simp [marks,marks_zero,p]
    | succ t => exact Nat.add_lt_add_left (tail (show t < t+1 by omega)) g



def pack (B : ℕ) : List ℕ→Pack
  | [] => ⟨1,1,1⟩
  | g::L =>
    let x := pack B L
    let z := B^g
    let v := z*x.scale
    ⟨v,1+z*x.front,v+x.back⟩

theorem pack_spec {L : List ℕ} (B : ℕ) (pos : ∀ g∈L,0 < g) :
    (pack B L).scale=B^L.sum ∧ (pack B L).front=sitePoly B L.length (marks L) ∧
      (pack B L).back=sitePoly B L.length (fun t => L.sum-marks L t) := by
  induction L with
  | nil => simp [pack,sitePoly,marks]
  | cons g L ih =>
    have hp : ∀ x∈L,0 < x := fun x hx => pos x (by simp [hx])
    obtain ⟨s,f,b⟩ := ih hp
    simp only [pack,List.sum_cons,List.length_cons,pow_add,s,f,b]
    refine ⟨True.intro,?_,?_⟩
    · conv_rhs => rw [sitePoly,Finset.sum_range_succ']
      simp only [marks,pow_add,Nat.pow_zero,←Finset.mul_sum]
      change 1+B^g*sitePoly B L.length (marks L)=B^g*sitePoly B L.length (marks L)+1
      exact Nat.add_comm _ _
    · conv_rhs => rw [sitePoly,Finset.sum_range_succ']
      simp only [marks,Nat.add_sub_add_left,Nat.sub_zero,pow_add]
      exact Nat.add_comm _ _



theorem digits_spec {B start z n : ℕ} (h : digitsOK B n start z=true) (i : ℕ) (hi : i < n) :
    z/(B^i)%B ≤ start+i := by
  induction n generalizing z start i with
  | zero => omega
  | succ n ih =>
    simp only [digitsOK,Bool.and_eq_true,decide_eq_true_eq] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      rw [pow_succ',←Nat.div_div_eq_div_mul]
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih h.2 i (by omega)

def cert (L : List ℕ) (N D : ℕ) :=
  let B := 2^(Nat.log2 (N+1)+1)
  let x := pack B L
  let z := x.back*x.front/(B*x.scale)
  decide (L.length=N ∧ L.sum=D) && L.all (fun g => decide (0 < g)) &&
    digitsOK B N 1 (z%(B^N))

theorem eval_mod_digit {B n i z : ℕ} (hB : 0 < B) (hi : i < n) :
    (z%(B^n))/(B^i)%B = z/(B^i)%B := by
  have e : B^n=B^i * B^(n-i) := by rw [←pow_add]; congr 1; omega
  have e' : B∣B^(n-i) := dvd_pow_self _ (by omega : n-i≠0)
  rw [e,Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ e'

theorem cert_sound {L : List ℕ} {N D : ℕ} (verified : cert L N D=true) :
    L.length=N ∧ L.sum=D ∧ StrictMono (marks L) ∧
    ∀ d>0, representations (marks L) N d ≤ d := by
  let B := 2^(Nat.log2 (N+1)+1)
  let x := pack B L
  let z := x.back*x.front/(B*x.scale)
  change (decide (L.length=N ∧ L.sum=D) && L.all (fun g => decide (0 < g)) && digitsOK B N 1 (z%(B^N)))=true at verified
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at verified
  obtain ⟨⟨⟨len,diam⟩,pos⟩,checked⟩ := verified
  have mono := marks_mono pos
  have hiB : N+1 < B := by simpa [B,Nat.log2_eq_log_two] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (N+1)
  have positive : 0 < B := by omega
  refine ⟨len,diam,mono,?_⟩
  intro d hd
  by_cases top : d ≤ N
  · have hsum : N ≤ L.sum := by
      rw [←len]
      exact List.length_le_sum_of_one_le L pos
    have end' : marks L N=L.sum := len ▸ marks_end L
    have co := radix_pair_count (B:=B) mono hiB hd (show d ≤ marks L N by omega)
    obtain ⟨sc,fw,bw⟩ := pack_spec B pos
    change x.scale=_ at sc
    change x.front=_ at fw
    change x.back=_ at bw
    rw [len] at fw bw
    have digit := digits_spec checked (d-1) (by omega)
    rw [eval_mod_digit positive (by omega)] at digit
    have e : B*x.scale=B^(L.sum+1) := by rw [sc,pow_succ']
    have e' : L.sum+1+(d-1)=L.sum+d := by omega
    change _ ≤ d
    rw [co,end',←fw,←bw]
    dsimp only [z] at digit
    rw [e,Nat.div_div_eq_div_mul,←pow_add,e'] at digit
    omega
  · exact (basic_count mono hd).trans (by omega)

end OMA.QuotaConstruction


namespace OMA.QuotaConstruction










def rowCheck (K j : ℕ) := cert (finiteWord K j) (finiteCount (K-1) j) (finiteDiameter (K-1) j)

theorem finite_count_eq (H j : ℕ) : finiteCount H j=totalGaps H j := by
  unfold finiteCount totalGaps
  rw [time_total]
  congr 1
  rw [Finset.sum_range_id]
  have h : H+1-1=H := by omega
  rw [h,Nat.mul_comm H]

theorem finite_dia_eq (H j : ℕ) : finiteDiameter H j=totalDiameter H j := by
  unfold finiteDiameter totalDiameter
  rw [mass_total]
  congr 1
  have sum : 6*(∑ r ∈ Finset.range (H+1),r*r)=H*(H+1)*(2*H+1) := by
    induction H with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ (n:=n+1)]
      nlinarith
  omega





end OMA.QuotaConstruction


namespace OMA.QuotaConstruction





theorem joinPack_assoc (a b c : Pack) : joinPack (joinPack a b) c=joinPack a (joinPack b c) := by
  cases a; cases b; cases c
  simp only [joinPack,Pack.mk.injEq]
  constructor
  · ring
  constructor <;> ring

theorem joinPack_left (a : Pack) : joinPack emptyPack a=a := by cases a; simp [joinPack,emptyPack]
theorem joinPack_right (a : Pack) : joinPack a emptyPack=a := by cases a; simp [joinPack,emptyPack]



theorem pairPacks_eval (xs : List Pack) :
    (pairPacks xs).foldr joinPack emptyPack=xs.foldr joinPack emptyPack := by
  induction xs using pairPacks.induct with
  | case1 a b xs ih => simp [pairPacks,List.foldr_cons,ih,joinPack_assoc]
  | case2 xs h =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases xs with
      | nil => rfl
      | cons y ys => exact False.elim (h x y ys rfl)



theorem multiPack_spec (n : ℕ) (xs : List Pack) : multiPack n xs=xs.foldr joinPack emptyPack := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => rw [multiPack,ih,pairPacks_eval]

theorem foldPack_spec (B : ℕ) (L : List ℕ) :
    let v := (L.map (unitPack B)).foldr joinPack emptyPack
    Pack.mk v.scale (1+v.front) (1+v.back)=pack B L := by
  induction L with
  | nil => rfl
  | cons g L ih =>
    let v := (L.map (unitPack B)).foldr joinPack emptyPack
    change Pack.mk v.scale (1+v.front) (1+v.back)=pack B L at ih
    simp only [List.map_cons,List.foldr_cons,pack,←ih,joinPack,unitPack,Pack.mk.injEq]
    change _ ∧ 1+(B^g+B^g*v.front)=1+B^g*(1+v.front) ∧
      1+(v.back+v.scale*B^g)=B^g*v.scale+(1+v.back)
    refine ⟨rfl,?_,?_⟩ <;> ring



theorem fastPack_eq (B : ℕ) (L : List ℕ) : fastPack B L=pack B L := by
  unfold fastPack
  rw [multiPack_spec]
  exact foldPack_spec _ _



theorem fastCheck_eq (K j : ℕ) : fastCheck K j=rowCheck K j := by
  simp only [fastCheck,rowCheck,cert,fastPack_eq]

end OMA.QuotaConstruction


namespace OMA.QuotaConstruction

def toSites (p : ℕ→ℕ) (hp : StrictMono p) (n : ℕ) : Sites n where
  point i := p i
  increasing := by
    intro i k h
    change (p i.val : ℤ)<(p k.val : ℤ)
    exact_mod_cast hp (show i.val<k.val from h)

theorem toSites_bound {p : ℕ→ℕ} {n d : ℕ} (hp : StrictMono p) (hd : 0<d) :
    ((toSites p hp n).distance d).card ≤ representations p n d := by
  apply Finset.card_le_card_of_injOn (fun z : Fin (n+1)×Fin (n+1) => (z.1.val,z.2.val))
  · intro z hz
    have h : (p z.2.val : ℤ)-p z.1.val=d := (Finset.mem_filter.mp hz).2
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr z.1.isLt,Finset.mem_range.mpr z.2.isLt⟩,by change p z.2.val-p z.1.val=d; omega⟩
  · intro x _ y _ e
    exact Prod.ext (Fin.ext (congrArg Prod.fst e)) (Fin.ext (congrArg Prod.snd e))

theorem finite_witness {H j : ℕ} (check : fastCheck (H+1) j=true) :
    ∃ s : Sites (totalGaps H j), s.admissible ∧ s.diameter=totalDiameter H j := by
  rw [fastCheck_eq] at check
  change cert (finiteWord (H+1) j) (finiteCount H j) (finiteDiameter H j)=true at check
  rw [finite_count_eq,finite_dia_eq] at check
  let L := finiteWord (H+1) j
  obtain ⟨hn,hd,hmono,hgood⟩ := cert_sound check
  refine ⟨toSites (marks L) hmono _,fun d h => (toSites_bound hmono h).trans (hgood d h),?_⟩
  change ((marks L (totalGaps H j) : ℤ)-marks L 0).toNat=totalDiameter H j
  change L.length=totalGaps H j at hn
  change L.sum=totalDiameter H j at hd
  rw [←hn,marks_end,marks_zero]
  simpa only [Nat.cast_zero,sub_zero,Int.toNat_natCast] using hd

theorem index_exists (n : ℕ) (positive : 0<n) :
    ∃ H j, 0<j ∧ j≤H+1 ∧ n=totalGaps H j := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases z : n=0
    · exact ⟨0,1,by decide,by decide,by simp [z,totalGaps,rowTime]⟩
    obtain ⟨H,j,hj,bound,eq⟩ := ih (by omega)
    by_cases next : j<H+1
    · exact ⟨H,j+1,by omega,by omega,by dsimp [totalGaps] at eq ⊢; omega⟩
    · refine ⟨H+1,1,by decide,by omega,?_⟩
      unfold totalGaps at eq ⊢
      simp only [time_total] at eq ⊢
      rw [Finset.sum_range_succ (n:=H+1)]
      omega

theorem from_witness (all : ∀ H j, 0<j → j≤H+1 →
    ∃ s : Sites (totalGaps H j), s.admissible ∧ s.diameter=totalDiameter H j)
    (n : ℕ) (positive : 0<n) :
    ∃ H j : ℕ, 0<j ∧ j≤H+1 ∧ n=(∑ g ∈ Finset.range (H+1),g)+j ∧
       IsLeast {D | ∃ s : Sites n, s.admissible ∧ s.diameter=D}
         ((∑ g ∈ Finset.range (H+1),g*g)+j*(H+1)) := by
  obtain ⟨H,j,hj,hJ,eq⟩ := index_exists n positive
  subst n
  have en : totalGaps H j=(∑ g ∈ Finset.range (H+1),g)+j := by rw [totalGaps,time_total]
  have ed : totalDiameter H j=(∑ g ∈ Finset.range (H+1),g*g)+j*(H+1) := by rw [totalDiameter,mass_total]
  obtain ⟨s,hs,he⟩ := all H j hj hJ
  refine ⟨H,j,hj,hJ,en,⟨s,hs,he.trans ed⟩,?_⟩
  rintro D ⟨r,hr,rfl⟩
  exact lower_bound r hr en

end OMA.QuotaConstruction


namespace OMA.QuotaConstruction



theorem quickWeight_eq (K d q : ℕ) : quickWeight K d q=weighted K d q := by
  induction q with
  | zero => simp [quickWeight,weighted]
  | succ q ih =>
    rw [quickWeight,ih]
    unfold weighted
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ q+1)]
    simp only [weighted,Nat.dvd_iff_mod_eq_zero]



theorem prefix_major {K j j' d : ℕ} (hp : 0 < K) (hd : K ≤ d) (hj : j ≤ j') :
    prefixBound K j d ≤ prefixAt K j' d := by
  rw [prefix_formula hp hd]
  have mono (s t u D : ℕ) (h : t≤u) : sameCap s t D ≤ sameCap s u D := by
    unfold sameCap
    split
    · exact Nat.sub_le_sub_right h _
    · rfl
  have a := mono (2*K) (j+1) (j'+1) d (Nat.succ_le_succ hj)
  have z := Nat.mul_le_mul_left 2 (mono (2*K+1) j j' d hj)
  have c := mono (2*K+1) j j' (d-K) hj
  have e := mono (2*K+1) j j' (d+K) hj
  unfold prefixAt
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left a 4) z) c) e





theorem column_sound {H j d : ℕ} (hH : 0 < H) (hj : 0 < j) (hJ : j ≤ H+1)
    (hd : H+1 < d) (yes : columnBudget (H+1) d=true) :
    representations (construction H j) (totalGaps H j) d ≤ d := by
  let Q := d/(H+1)
  let W := weighted (H+1) d Q
  let K := H+1
  simp only [columnBudget,decide_eq_true_eq,Nat.add_sub_cancel,quickWeight_eq] at yes
  obtain ⟨tiny,sb,bb⟩ := yes
  have he := construction_envelope hH hJ (by omega : H+2 ≤ d)
  apply he.trans
  by_cases sm : 2*j < H+1
  · have c := small_cost hH sm (by omega : H < d) (le_refl Q)
    have f := small_flat (j:=j) hH (by omega : 0 < d) (le_refl Q)
    have p := prefix_major (by omega : 0 < H+1) hd.le (by omega : j ≤ H/2)
    have n := drop2_single (by omega : H < d)
    have n' := drop_coarse H d 0 ((H-1)/2)
    have cap := le_min n' n
    clear * - c f p cap sb
    dsimp only [Q] at *
    omega
  · have c := big_cost hH (by omega : H+1 ≤ 2*j) hJ hd (le_refl Q) tiny
    have ex : (if K+j-1 ≤ d then min (K+3-j) (if d < 2*(K+j-1) then 2*K+2-d else K+3-j) else 0) ≤ bigExtra K d := by
      dsimp only [K,bigExtra]
      clear * - sm hJ hd
      split_ifs <;> omega
    have n := drop2_mixed (j:=j) hd
    have n₁ := drop_coarse K d 0 ((j-1)/2)
    have n₂ := drop_coarse H d (j/2) ((H-1)/2)
    have dr : dropBound K d 0 ((j-1)/2)+dropBound H d (j/2) ((H-1)/2) ≤ K+2 := by
      clear * - n₁ n₂ hJ hH hj
      dsimp [K] at *
      omega
    have cap := le_min dr n
    clear * - c ex cap bb
    dsimp only [K,Q] at *
    omega



theorem easy_sound {H j d : ℕ} (hH : 0 < H) (hj : 0 < j) (hJ : j ≤ H+1) (hd : 0 < d)
    (hit : easyCell (H+1) j d=true) :
    representations (construction H j) (totalGaps H j) d ≤ d := by
  simp only [easyCell,decide_eq_true_eq,Nat.add_sub_cancel,finite_count_eq] at hit
  obtain low|s|b|high := hit
  · by_cases sml : 2*j < H+1
    · rcases eq_or_lt_of_le low with e|ht
      · rw [e]; exact small_max sml hj
      · exact small_low sml hj hd ht
    · exact middle_quota hJ hj (by omega) hd low
  · by_cases lo : d ≤ H+1
    · rcases eq_or_lt_of_le lo with e|ht
      · rw [e]; exact small_max s.2 hj
      · exact small_low s.2 hj hd ht
    · let t := d-(H+1)
      have ht : 0 < t := by dsimp [t]; omega
      have e : H+1+t=d := by dsimp [t]; omega
      rw [←e]
      exact small_near hH s.2 ht (by omega)
  · let t := d-(H+1)
    have ht : 0 < t := by dsimp [t]; omega
    have e : H+1+t=d := by dsimp [t]; omega
    rw [←e]
    exact mixed_near hj hJ b.2.2 ht b.2.1
  · exact (basic_count (construction_strict H j) hd).trans high

end OMA.QuotaConstruction


namespace OMA.QuotaConstruction







theorem flat_rows (H d lo hi trim : ℕ) : flatBound H d lo hi trim=
    ∑ m ∈ Finset.Icc lo hi,(flatTerm H d trim (H+low m)+flatTerm H d trim (H+low m+1)) := by
  change (∑ s ∈ Finset.Icc (H+low lo) (H+low hi+1),flatTerm H d trim s)=_
  by_cases h : lo≤hi
  · induction hi, h using Nat.le_induction with
    | base => rw [Finset.sum_Icc_succ_top (by omega)]; simp
    | succ hi h ih =>
      have a : H+low (hi+1)=H+low hi+1+1 := by dsimp [low]; omega
      have h₁ : H+low lo ≤ H+low hi+1+1 := by dsimp [low]; omega
      have h₂ : H+low lo ≤ H+low hi+1+1+1 := by omega
      rw [a,Finset.sum_Icc_succ_top h₂,Finset.sum_Icc_succ_top h₁,ih,
        Finset.sum_Icc_succ_top (by omega : lo≤hi+1),a]
      simp only [Nat.add_assoc]
  · have e : H+low hi+1<H+low lo := by dsimp [low]; omega
    simp [Finset.Icc_eq_empty_of_lt e,Finset.Icc_eq_empty_of_lt (Nat.lt_of_not_ge h)]

theorem total_rows (H d l h trim : ℕ) : regularBound H d l h trim=
    2*(2*(d/(H+1))+2-((d-1)/H+1)) + ∑ m∈Finset.Icc l h,rowCost H d trim m := by
  unfold regularBound
  rw [flat_rows]
  have pair (m : ℕ) : ((Finset.range 2).filter (fun e => dropTest H (low m) (d+e))).card =
      (if dropTest H (low m) d then 1 else 0)+(if dropTest H (low m) (d+1) then 1 else 0) := by
    have range : Finset.range 2={0,1} := by decide
    by_cases x : dropTest H (low m) d = true <;> by_cases y : dropTest H (low m) (d+1) = true <;>
      simp [range,Finset.filter_insert,Finset.filter_singleton, x,y]
  simp only [edgeBound,dropBound,pair,Finset.card_eq_sum_ones,Finset.sum_filter,
    Nat.add_assoc,rowCost,Finset.sum_add_distrib]

theorem prefix_cost_eq (H d n : ℕ) : prefixCosts H d n=∑ m∈Finset.range n,rowCost H d 0 m := by
  induction n with
  | zero => simp [prefixCosts]
  | succ n ih => rw [prefixCosts,ih,Finset.sum_range_succ]

theorem cost_slice (H d l h : ℕ) : (∑ m∈Finset.Icc l h,rowCost H d 0 m)=
    prefixCosts H d (h+1)-prefixCosts H d l := by
  by_cases e : l≤h
  · induction h, e using Nat.le_induction with
    | base => simp [prefixCosts]
    | succ h e ih =>
      have leq : prefixCosts H d l≤prefixCosts H d (h+1) := by
        rw [prefix_cost_eq,prefix_cost_eq]
        apply Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      rw [Finset.sum_Icc_succ_top (by omega : l≤h+1),ih,show prefixCosts H d (h+1+1)=prefixCosts H d (h+1)+rowCost H d 0 (h+1) from rfl]
      omega
  · have leq : prefixCosts H d (h+1)≤prefixCosts H d l := by
      rw [prefix_cost_eq,prefix_cost_eq]
      apply Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    simp [Finset.Icc_eq_empty_of_lt (Nat.lt_of_not_ge e),Nat.sub_eq_zero_of_le leq]

theorem ignore_trim {H d trim m : ℕ} (hm : 0 < m) : rowCost H d trim m=rowCost H d 0 m := by
  have h : ¬H+low m≤H+2 := by dsimp [low]; omega
  have h' : ¬H+low m+1≤H+2 := by omega
  simp only [rowCost,flatTerm,if_neg h,if_neg h']

theorem trimmed_cost (H d h trim : ℕ) : (∑ m∈Finset.Icc 0 h,rowCost H d trim m) =
    rowCost H d trim 0 + (prefixCosts H d (h+1)-prefixCosts H d 1) := by
  rw [←cost_slice H d 1 h]
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 0≤h+1),ih,Finset.sum_Icc_succ_top (by omega : 1≤h+1),
      ignore_trim (by omega : 0<h+1)]
    omega



def fastBound (H j d : ℕ) :=
  let K:=H+1
  let q:=2*(d/K)+1
  let n:=(H-1)/2+1
  if 2*j<K then prefixAt K j d+ (stepBase H d+rowCost H d j 0+
      (prefixCosts H d n-prefixCosts H d 1))+q
  else stepBase K d+prefixCosts K d ((j-1)/2+1)+
    (if j<H then stepBase H d+(prefixCosts H d n-prefixCosts H d (j/2))+q else 0)

theorem fastBound_eq {H j d : ℕ} (hd : H+1≤d) : envelope H j d=fastBound H j d := by
  unfold envelope fastBound stepBase
  by_cases h : 2*j<H+1
  · simp only [if_pos h,total_rows,trimmed_cost,prefix_formula (Nat.zero_lt_succ H) hd,prefixAt,Nat.add_assoc]
  · simp only [if_neg h,total_rows,cost_slice,prefixCosts,Nat.sub_zero]

end OMA.QuotaConstruction


namespace OMA.QuotaConstruction





theorem costAt_cached (H d n m r : ℕ) (hr : r≤n) :
    costAt (costTable H d n m (prefixCosts H d m)) r=prefixCosts H d (m+r) := by
  induction n generalizing r m with
  | zero => simp [show r=0 by omega,costAt,costTable]
  | succ n ih =>
    cases r with
    | zero => simp [costAt,costTable]
    | succ r =>
      change costAt (costTable H d n (m+1) (prefixCosts H d (m+1))) r = _
      rw [ih _ _ (by omega),show m+1+r=m+(r+1) by omega]



theorem cachedBound_eq (H j d : ℕ) (hj : j≤H+1) :
    cachedBound H j d (costTable H d ((H-1)/2+1) 0 0)
    (costTable (H+1) d (H/2+1) 0 0) = fastBound H j d := by
  have val (S n v : ℕ) (h : v≤n) : costAt (costTable S d n 0 0) v=prefixCosts S d v := by
    simpa only [prefixCosts,Nat.zero_add] using costAt_cached S d n 0 v h
  simp only [cachedBound,fastBound,val _ _ _ (le_refl _),val _ _ _ (show 1≤(H-1)/2+1 by omega),
    val _ _ _ (show (j-1)/2+1≤H/2+1 by omega), val _ _ _ (show j/2≤(H-1)/2+1 by omega)]

end OMA.QuotaConstruction


namespace OMA.QuotaConstruction



theorem smooth_major {K a d : ℕ} (ha : a≤d) (q : ℕ) : weighted K d q ≤ smoothWeight K a q := by
  rw [←quickWeight_eq]
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [quickWeight,smoothWeight]
    have h := Nat.div_le_div_right (c:=q+1) ha
    split_ifs <;> omega



theorem wide_sound {H j a d Q : ℕ} (hH : 0<H) (hj : 0<j) (hJ : j≤H+1)
    (hd : H+1<d) (ha : a≤d) (hz : d/(H+1)≤Q) (verified : wideTest (H+1) a Q=true) :
    representations (construction H j) (totalGaps H j) d≤d := by
  apply (construction_envelope hH hJ (by omega)).trans
  have w := smooth_major (K:=H+1) ha Q
  simp only [wideTest,decide_eq_true_eq,Nat.add_sub_cancel] at verified
  have q : d/(H+1+1)≤d/(H+1) := Nat.div_le_div_left (by omega) (by omega)
  have f {S lo hi trim : ℕ} (base : H≤S) (up : S≤H+1) (top : low hi≤S+1) :
      flatBound S d lo hi trim≤weighted (H+1) d Q := by
    apply (flat_by_weight up (by omega : 0<d) top).trans
    apply whole_weight (by omega) (by omega) hz
    intro s hs
    simp only [active,Finset.mem_filter,Finset.mem_Icc,low] at hs
    omega
  by_cases sm : 2*j<H+1
  · have c := small_cost hH sm (by omega : H<d) hz
    have p := prefix_coarse (H+1) j d
    have flat := small_flat (j:=j) hH (by omega : 0<d) hz
    have dr := drop_coarse H d 0 ((H-1)/2)
    omega
  · have f₁ := f (S:=H+1) (lo:=0) (hi:=(j-1)/2) (trim:=0) (by omega) (le_refl _) (by dsimp [low]; omega)
    have f₂ := f (S:=H) (lo:=j/2) (hi:=(H-1)/2) (trim:=0) (le_refl _) (by omega) (by dsimp [low]; omega)
    have n₁ := drop_coarse (H+1) d 0 ((j-1)/2)
    have n₂ := drop_coarse H d (j/2) ((H-1)/2)
    have a₁ := base_sharp (d:=d) (by omega : 0<H+1) (by omega)
    have a₂ := base_sharp (d:=d) hH (by omega)
    have e₁ := edge_quotient (lo:=0) (hi:=(j-1)/2) hd
    have e₂ := edge_quotient (lo:=j/2) (hi:=(H-1)/2) (by omega : H<d)
    have x := Nat.div_le_div_right (c:=H+1+1) (Nat.sub_le d (H+1))
    have y := Nat.div_le_div_right (c:=H+1) (Nat.sub_le d H)
    simp only [envelope,if_neg sm,regularBound]
    split_ifs <;> omega

end OMA.QuotaConstruction


namespace OMA.QuotaConstruction



end OMA.QuotaConstruction

namespace OMA.QuotaConstruction









theorem cell_verified {K j d : ℕ} (hK : 1<K) (hj : 0<j) (hJ : j≤K) (hd : K<d)
    (alt : alternative K j=false) (yes : columnCheck K d=true) :
    representations (construction (K-1) j) (totalGaps (K-1) j) d≤d := by
  rcases K with _|H
  · omega
  simp only [Nat.add_sub_cancel] at *
  have hH : 0<H := by omega
  have hD : H+2≤d := hd
  have pos : 0<d := (Nat.zero_lt_succ H).trans hd
  simp only [columnCheck,Nat.add_sub_cancel,Bool.or_eq_true] at yes
  obtain hit|hit := yes
  · exact column_sound hH hj hJ hd hit
  · have cell := sweep_sound hit hj hJ
    simp only [remainingCell,alt,Bool.false_or,Bool.or_eq_true,decide_eq_true_eq,Nat.add_sub_cancel,cachedBound_eq H j d hJ,←fastBound_eq hd.le] at cell
    exact cell.elim (easy_sound hH hj hJ pos) ((construction_envelope hH hJ hD).trans)











end OMA.QuotaConstruction


namespace OMA.QuotaConstruction







end OMA.QuotaConstruction


namespace OMA.QuotaConstruction

theorem validated_quota {H j d : ℕ} (hj : 0<j) (hJ : j≤H+1) (hd : 0<d)
    (alt : alternative (H+1) j=false) :
    representations (construction H j) (totalGaps H j) d≤d := by
  by_cases big : 128≤H+1
  · exact large128 big hj hJ hd
  have lo : 23≤H+1 := by
    by_contra! under
    simp [alternative,show H+1≤22 by omega] at alt
  have pos : 0<H := by omega
  by_cases low : d≤H+1
  · exact easy_sound pos hj hJ hd (by simp [easyCell,low])
  by_cases many : totalGaps H j≤d
  · exact (basic_count (construction_strict H j) hd).trans many
  by_cases far : 40*(H+1)≤d
  · apply high_quota _ hJ far
    by_contra! small
    have mul := Nat.mul_le_mul_right (H+1) (show H≤63 by omega)
    rw [←finite_count_eq] at many
    unfold finiteCount at many
    omega
  have size : d<finiteCount H (H+1) := by
    rw [←finite_count_eq] at many
    unfold finiteCount at *
    omega
  have row := finite_series lo (by omega)
  simp only [Nat.add_sub_cancel] at row
  obtain v|⟨l,Q,hl,hq,yes⟩ := row d (by omega) (lt_min (by omega) size)
  · simpa only [Nat.add_sub_cancel] using
      (cell_verified (K:=H+1) (j:=j) (d:=d) (Nat.succ_lt_succ pos) hj hJ
        (Nat.lt_of_not_ge low) alt v)
  · exact wide_sound (H:=H) (j:=j) (d:=d) (a:=l) (Q:=Q) pos hj hJ (Nat.lt_of_not_ge low) hl hq yes

theorem optimal_sites (H j : ℕ) (hj : 0<j) (hJ : j≤H+1) :
    ∃ s : Sites (totalGaps H j), s.admissible ∧ s.diameter=totalDiameter H j := by
  by_cases flag : alternative (H+1) j=true
  · exact finite_witness (alternative_lookup (by omega) hj hJ flag)
  have neg : alternative (H+1) j=false := Bool.eq_false_iff.mpr flag
  have hH : 0<H := by
    by_contra! h
    simp [show H=0 by omega,alternative] at neg
  refine ⟨candidateSites H j,?_,actual_diameter hH hJ⟩
  intro d hd
  rw [actual_count _ _ _ hd]
  exact validated_quota hj hJ hd neg

end OMA.QuotaConstruction

namespace OMA.S_oeis_a060432

open OMA.QuotaConstruction (Sites)

private def values {n : ℕ} (s : Sites n) : Finset ℤ := Finset.univ.image s.point

private theorem mem_values {n : ℕ} (s : Sites n) (x : ℤ) :
    x ∈ values s ↔ ∃ i, s.point i = x := by simp [values]

private theorem card_values {n : ℕ} (s : Sites n) : (values s).card=n+1 := by
  rw [values,Finset.card_image_of_injective _ s.increasing.injective]
  simp

private theorem count_values {n : ℕ} (s : Sites n) (d : ℕ) :
    (s.distance d).card=((values s).filter fun x => x+(d:ℤ)∈values s).card := by
  have mem (p : Fin (n+1) × Fin (n+1)) :
      p ∈ s.distance d ↔ s.point p.2 - s.point p.1 = d := by
    simp [OMA.QuotaConstruction.Sites.distance]
  apply Finset.card_bij (fun p _ => s.point p.1)
  · intro p hp
    have hp' := (mem p).mp hp
    exact Finset.mem_filter.mpr ⟨(mem_values _ _).mpr ⟨_,rfl⟩,
      (mem_values _ _).mpr ⟨p.2,by omega⟩⟩
  · intro p hp q hq eq
    have h₁ := (mem p).mp hp
    have h₂ := (mem q).mp hq
    exact Prod.ext (s.increasing.injective eq) (s.increasing.injective (by omega))
  · intro x hx
    obtain ⟨hx,hy⟩ := Finset.mem_filter.mp hx
    obtain ⟨i,rfl⟩ := (mem_values _ _).mp hx
    obtain ⟨j,hj⟩ := (mem_values _ _).mp hy
    exact ⟨(i,j),(mem _).mpr (by dsimp; omega),rfl⟩

private theorem diam_values {n : ℕ} (s : Sites n) :
    diameter (values s)=s.diameter := by
  have bounds (i : Fin (n+1)) := And.intro
    (s.increasing.monotone (Fin.zero_le i)) (s.increasing.monotone (Fin.le_last i))
  apply Nat.le_antisymm
  · apply Finset.sup_le
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    obtain ⟨i,rfl⟩ := (mem_values _ _).mp hx
    obtain ⟨j,rfl⟩ := (mem_values _ _).mp hy
    have hi := bounds i
    have hj := bounds j
    change (s.point i-s.point j).natAbs ≤ (s.point (Fin.last n)-s.point 0).toNat
    omega
  · have hp : (s.point (Fin.last n), s.point 0) ∈ values s ×ˢ values s :=
      Finset.mem_product.mpr ⟨(mem_values _ _).mpr ⟨_,rfl⟩,(mem_values _ _).mpr ⟨_,rfl⟩⟩
    have h := Finset.le_sup (f:=fun xy : ℤ × ℤ => (xy.1-xy.2).natAbs) hp
    change (s.point (Fin.last n)-s.point 0).toNat ≤ _
    exact (by omega : (s.point (Fin.last n)-s.point 0).toNat ≤
      (s.point (Fin.last n)-s.point 0).natAbs).trans h

private def sortedSites {n : ℕ} (S : Finset ℤ) (h : S.card=n+1) : Sites n where
  point i := (S.orderIsoOfFin h i).val
  increasing := (Subtype.strictMono_coe _).comp (S.orderIsoOfFin h).strictMono

private theorem values_sorted {n : ℕ} (S : Finset ℤ) (h : S.card=n+1) :
    values (sortedSites S h)=S := by
  ext x
  rw [mem_values]
  constructor
  · rintro ⟨i,rfl⟩
    exact (S.orderIsoOfFin h i).property
  · intro hx
    exact ⟨(S.orderIsoOfFin h).symm ⟨x,hx⟩,congrArg Subtype.val
      ((S.orderIsoOfFin h).apply_symm_apply ⟨x,hx⟩)⟩

private theorem diameter_set_eq (n : ℕ) :
    {D : ℕ | ∃ s : Sites n, s.admissible ∧ s.diameter=D} =
    {D : ℕ | ∃ S : Finset ℤ, S.card=n+1 ∧ admissible S ∧ diameter S=D} := by
  ext D
  constructor
  · rintro ⟨s,hs,he⟩
    refine ⟨values s,card_values s,fun d hd => ?_,(diam_values s).trans he⟩
    rw [←count_values]
    exact hs d hd
  · rintro ⟨S,hS,hs,he⟩
    let s := sortedSites S hS
    have hv : values s=S := values_sorted S hS
    refine ⟨s,fun d hd => ?_,?_⟩
    · rw [count_values,hv]
      exact hs d hd
    · rwa [←diam_values,hv]

private def tri (H : ℕ) := ∑ g ∈ Finset.range (H+1), g

private theorem block_entry (H t : ℕ) (ht : t≤H) :
    (Nat.sqrt (8*(tri H+t)+1)+1)/2=H+1 := by
  have eq : tri H * 2 = (H+1)*H := by
    simpa [tri] using Finset.sum_range_id_mul_two (H+1)
  have lo : 2*H+1≤Nat.sqrt (8*(tri H+t)+1) := Nat.le_sqrt.mpr (by nlinarith)
  have hi : Nat.sqrt (8*(tri H+t)+1)<2*H+3 := Nat.sqrt_lt.mpr (by nlinarith)
  omega

private theorem block_more (H j : ℕ) (hj : j≤H+1) :
    a (tri H+j)=a (tri H)+j*(H+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have add : a (tri H+j+1) = a (tri H+j) + (Nat.sqrt (8*(tri H+j)+1)+1)/2 :=
      Finset.sum_range_succ _ _
    rw [Nat.add_succ,add,ih (by omega),block_entry H j (by omega),Nat.succ_mul]
    omega

private theorem block_start (H : ℕ) :
    a (tri H)=∑ g ∈ Finset.range (H+1), g*g := by
  induction H with
  | zero => simp [tri,a]
  | succ H ih =>
    have eq : tri (H+1)=tri H+(H+1) := Finset.sum_range_succ _ _
    rw [eq,block_more _ _ (le_refl _),ih,Finset.sum_range_succ (n:=H+1)]

end OMA.S_oeis_a060432

namespace OMA.S_oeis_a060432

theorem registered_minimum (n : ℕ) (hn : 1≤n) :
    IsLeast {D : ℕ | ∃ S : Finset ℤ, S.card=n+1 ∧ admissible S ∧ diameter S=D}
      (a n) := by
  obtain ⟨H,j,_,hj,en,least⟩ :=
    OMA.QuotaConstruction.from_witness OMA.QuotaConstruction.optimal_sites n hn
  have eq : a n=(∑ g ∈ Finset.range (H+1),g*g)+j*(H+1) := by
    change n=tri H+j at en
    rw [en,block_more H j hj,block_start]
  rw [←diameter_set_eq,eq]
  exact least

end OMA.S_oeis_a060432

theorem OMA.solution : type_of% @OMA.S_oeis_a060432.main :=
  OMA.S_oeis_a060432.registered_minimum

