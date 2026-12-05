import OMAStatements.S_opg_half_integral_flow_polynomial_values
import Mathlib.Tactic.Eval
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Sym.Sym2
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Order.Ring.Abs

namespace MoharBridge
abbrev State := List Nat
def root : State := [3, 3, 3, 3, 18]
def digit (x t : Nat) := x / t % (if t = 16 then 2 else 16)

private def canonical (xs : State) := xs.mergeSort
private def singleton (x : Nat) : Bool := [1, 16, 32].contains x
private def replaceBlocks {R : Type*} [Zero R] (rest more : State)
    (renumber : Nat → Nat) (f : State → R) : R :=
  if more.any singleton then 0
  else f (canonical (((rest ++ more).filter (· != 0)).map renumber))

def selectedBlock {R : Type*} [CommRing R] (a b : R) (j : Fin 14)
    (f : State → R) (s : State) (x : Nat) : R :=
  let last := j.val == 13
  let t := if last then 1 else 32
  let rename := fun x => if last then x - digit x 32 * 32 + digit x 32 else x
  let h := (s.find? (fun x => digit x 16 != 0)).getD 0
  let rest := s.erase x
  let k := fun more => replaceBlocks (if h != 0 && x != h then rest.erase h else rest) more rename f
  if h = 0 then b * (k [x-1+t+16] - k [x-1,t+16])
  else if h = x then (a-3*b) * k [x-1+t] + b * k [x-1-16,t+16]
  else b * (k [x+h-1+t] - k [x-1+t,h] - k [x-1,h+t] -
    k [x-1+t+16,h-16] + k [x-1,h-16,t+16])

def phase {R : Type*} [CommRing R] (a b : R) (j : Fin 14)
    (f : State → R) (s : State) : R :=
  (s.map fun x => if digit x 1 == 0 then 0
    else (digit x 1 : R) * selectedBlock a b j f s x).sum

def layer {R : Type*} [CommRing R] (a b : R) (f : State → R) : State → R :=
  (List.finRange 14).foldr (phase a b) f

def blockSize (x : Nat) := digit x 1 + digit x 16 + digit x 32

def cap {R : Type*} [CommRing R] (a b : R) (s : State) : R :=
  a^(3-s.length) * b^s.length * (s.map fun x =>
    let r := blockSize x
    (a-b)^r + (a-b)*(-1)^r*b^(r-1)).prod

def closePair {R : Type*} [CommRing R] (hubFirst : Bool) (a b : R) (f : State → R) (s : State) : R :=
  let first := if hubFirst then 16 else 1
  let term := fun (xi yj : Nat × Nat) =>
    let x := xi.1
    let y := yj.1
    let i := xi.2
    let j := yj.2
    let w := digit x first * (digit y 1 - (if !hubFirst && i == j then 1 else 0))
    if w == 0 then 0 else
    let rest := ((s.zipIdx.filter (fun p => p.2 != i && p.2 != j)).map Prod.fst)
    let k := fun more => replaceBlocks rest more id f
    (w : R) * (if i = j then (a-b) * k [x-first-1]
      else b * (k [x+y-first-1] - k [x-first,y-1]))
  (s.zipIdx.map fun xi => (s.zipIdx.map (term xi)).sum).sum

def finish {R : Type*} [CommRing R] (a b : R) : State → R :=
  closePair true a b ((closePair false a b)^[5] (cap a b))

def raw {R : Type*} [CommRing R] (a b : R) (layers : Nat) : R :=
  ((layer a b)^[layers] (finish a b)) root

end MoharBridge

namespace SwitchGraph
def checkN (p : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => true
  | n+1 => p (lo+n) && checkN p lo n

theorem checkN_sound (p : Nat → Bool) (lo n : Nat) (h : checkN p lo n = true)
    (i : Nat) (hi : i < n) : p (lo+i) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [checkN, Bool.and_eq_true] at h
    by_cases he : i = n
    · simpa [he] using h.1
    · exact ih h.2 (by omega)

theorem joinChecks (p : Nat → Bool) (m n : Nat)
    (a : checkN p 0 m = true) (b : checkN p m n = true) : checkN p 0 (m+n) = true := by
  induction n with
  | zero => exact a
  | succ n ih =>
    simp only [checkN,Bool.and_eq_true,Nat.zero_add] at *
    exact ⟨b.1,ih b.2⟩

/-- Check each full chunk independently and check the final short chunk separately. -/
def Chunks (p : Nat → Bool) (width : Nat) : Nat → Prop
  | 0 => True
  | n+1 => Chunks p width n ∧ checkN p (n*width) width = true

theorem chunks_sound (p : Nat → Bool) (width n : Nat) (h : Chunks p width n) :
    checkN p 0 (n*width) = true := by
  induction n with
  | zero => simp only [Nat.zero_mul, checkN]
  | succ n ih =>
    simpa only [Nat.succ_mul] using joinChecks p (n*width) width (ih h.1) h.2

theorem chunks_tail (p : Nat → Bool) (width n tail : Nat) (h : Chunks p width n)
    (last : checkN p (n*width) tail = true) : checkN p 0 (n*width+tail) = true :=
  joinChecks p _ _ (chunks_sound p width n h) last

end SwitchGraph

namespace SwitchTransfer

/- A byte counts unvisited wires plus sixteen times visited wires. The
   first byte is the hub block. The remaining bytes form a sorted multiset.
   Width at most fifteen keeps each field in its byte. -/
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def ins : Nat → Nat → Nat → Nat
  | 0, a, p => a + 256*p
  | f+1, a, p =>
    if p == 0 then a else
    let b := Nat.land p 255
    if Nat.ble a b then a + 256*p
    else b + 256*ins f a (Nat.shiftRight p 8)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def put (a p : Nat) : Nat := if a == 0 then p else ins 8 a p

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def ordinary (a : Nat) : Bool := a != 1 && a != 16

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev Terms := List (Nat × Int)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def addTerm (h a b rest : Nat) (coef : Int) (ts : Terms) : Terms :=
  if h != 0 && ordinary a && ordinary b then
    (h + 256*put a (put b rest), coef) :: ts
  else ts

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def wireTerms (w h rest : Nat) (ts : Terms) : Terms :=
  let c := Int.ofNat (2 * Nat.land w 15)
  let ts := addTerm (h+w+15) 0 0 rest c ts
  let ts := addTerm h (w+15) 0 rest (-c) ts
  let ts := addTerm (h+16) (w-1) 0 rest (-c) ts
  let ts := addTerm (w+15) h 0 rest (-c) ts
  addTerm 16 (w-1) h rest c ts

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def allWireTerms (h : Nat) : Nat → Nat → Nat → Nat → Terms → Terms
  | 0, _, _, _, ts => ts
  | f+1, low, stride, high, ts =>
    if high == 0 then ts else
    let w := Nat.land high 255
    let tail := Nat.shiftRight high 8
    let ts := if Nat.land w 15 == 0 then ts else wireTerms w h (low+stride*tail) ts
    allWireTerms h f (low+stride*w) (stride*256) tail ts

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def terms (key : Nat) : Terms :=
  let h := Nat.land key 255
  let p := Nat.shiftRight key 8
  let u := Nat.land h 15
  let ts := if u == 0 then [] else
    addTerm 16 (h-1) 0 p (2*Int.ofNat u) [((h+15)+256*p, 5*Int.ofNat u)]
  allWireTerms h 8 0 1 p ts

inductive Table where
  | empty
  | node (key : Nat) (value : Int) (left right : Table)
  deriving Lean.ToExpr, Inhabited

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def Table.find : Table → Nat → Option Int
  | .empty, _ => none
  | .node k v l r, i => if Nat.beq i k then some v else
    if Nat.blt i k then l.find i else r.find i

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def foldTerms (t : Table) : Terms → Int → Option Int
  | [], acc => some acc
  | (k,c)::xs, acc => match t.find k with
    | none => none
    | some v => foldTerms t xs (acc + c*v)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem foldTerms_sound (t : Table) (f : Nat → Int)
    (ht : ∀ k v, t.find k = some v → v = f k) (ts : Terms) (a z : Int)
    (hz : foldTerms t ts a = some z) :
    z = ts.foldl (fun s e => s + e.2 * f e.1) a := by
  induction ts generalizing a with
  | nil => simpa [foldTerms] using hz.symm
  | cons e es ih =>
    rcases e with ⟨k,c⟩
    cases he : t.find k with
    | none => simp [foldTerms, he] at hz
    | some v =>
      simp only [foldTerms, he] at hz
      simpa only [List.foldl_cons, ht _ _ he] using ih _ hz

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def build (a : Array (Nat × Int)) : Nat → Nat → Nat → Table
  | 0, _, _ => .empty
  | d+1, start, n => if n == 0 then .empty else
    let m := n/2
    let (k,v) := a[start+m]!
    .node k v (build a d start m) (build a d (start+m+1) (n-m-1))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def table (xs : List (Nat × Int)) : Table :=
  let a := xs.toArray.qsort (fun x y => x.1 < y.1)
  build a (a.size.log2+1) 0 a.size

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def parts : Nat → Nat → Nat → Nat → List Nat
  | 0, u, v, _ => if u+v == 0 then [0] else []
  | f+1, u, v, lo => if u+v == 0 then [0] else Id.run do
    let mut out := []
    for a in [:u+1] do
      for b in [:v+1] do
        let w := a+16*b
        if a+b ≥ 2 && w ≥ lo then
          for p in parts f (u-a) (v-b) w do
            out := (w+256*p)::out
    return out

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def domain (u v : Nat) : List Nat := Id.run do
  let mut out := []
  for a in [:u+1] do
    for b in [:v+1] do
      if a+b > 0 then
        for p in parts 8 (u-a) (v-b) 0 do
          out := (a+16*b+256*p)::out
  return out.mergeSort
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def Table.all (p : Nat → Int → Bool) : Table → Bool
  | .empty => true
  | .node k v l r => p k v && l.all p && r.all p

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem Table.all_find (p : Nat → Int → Bool) (t : Table)
    (ha : t.all p = true) (k : Nat) (v : Int) (hv : t.find k = some v) : p k v = true := by
  induction t with
  | empty => simp [Table.find] at hv
  | node x y l r il ir =>
    simp only [Table.all, Bool.and_eq_true] at ha
    unfold Table.find at hv
    split at hv
    next he =>
      have hh : k = x := Nat.eq_of_beq_eq_true he
      cases hh
      cases hv
      exact ha.1.1
    next =>
      split at hv
      · exact il ha.1.2 hv
      · exact ir ha.2 hv

end SwitchTransfer
namespace SwitchTransfer

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def dot (es : Terms) (f : Nat → Int) : Int :=
  (es.map fun e => e.2 * f e.1).sum

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem dotZero (es : Terms) : dot es (fun _ => 0) = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih => simpa only [dot,List.map_cons,List.sum_cons,mul_zero,zero_add] using ih

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem dot_fold (es : Terms) (f : Nat → Int) (a : Int) :
    es.foldl (fun v e => v + e.2*f e.1) a = a + dot es f := by
  induction es generalizing a with
  | nil => simp [dot]
  | cons e es ih => simp only [List.foldl_cons, ih, dot, List.map_cons, List.sum_cons, add_assoc]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def runSpokes : Nat → (Nat → Int) → Nat → Int
  | 0,f => f
  | t+1,f => fun k => dot (terms k) (runSpokes t f)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def pack (base : Int) (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => f n + base * pack base f n

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem dotAffine (es : Terms) (x y : Nat → Int) (a : Int) :
    dot es (fun i => x i + a * y i) = dot es x + a * dot es y := by
  induction es with
  | nil => simp [dot]
  | cons e es ih => simp only [dot, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; ring

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem dotPack (es : Terms) (b : Int) (x : Nat → Nat → Int) (n : Nat) :
    dot es (fun i => pack b (fun j => x j i) n) = pack b (fun j => dot es (x j)) n := by
  induction n with
  | zero => exact dotZero es
  | succ n ih => simp only [pack, dotAffine, ih]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def mag (es : Terms) : Nat := (es.map (fun e => e.2.natAbs)).sum

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem dotBound (es : Terms) (f : Nat → Int) (q : Int) (h : ∀ e ∈ es, |f e.1| ≤ q) :
    |dot es f| ≤ (mag es : Int) * q := by
  induction es with
  | nil => simp [dot,mag]
  | cons e es ih =>
    have ht := ih (fun p hp => h p (.tail _ hp))
    have hd := mul_le_mul_of_nonneg_left (h e (.head _)) (abs_nonneg e.2)
    calc
      _ ≤ |e.2| * |f e.1| + |dot es f| := by
        simpa [dot,abs_mul] using abs_add_le (e.2 * f e.1) (dot es f)
      _ ≤ _ := by
        simp only [mag, List.map_cons, List.sum_cons, Nat.cast_add, add_mul, Int.natCast_natAbs]
        exact add_le_add hd ht

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem runZero (s : Nat) : runSpokes s (fun _ => 0) = fun _ => 0 := by
  induction s with
  | zero => rfl
  | succ s ih => funext k; simp [runSpokes,ih,dotZero]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem runAffine (s : Nat) (x y : Nat → Int) (c : Int) :
    runSpokes s (fun k => x k + c*y k) = fun k => runSpokes s x k + c*runSpokes s y k := by
  induction s with
  | zero => rfl
  | succ s ih => funext k; simp only [runSpokes, ih, dotAffine]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def applyBasis (fs : List (Nat → Int)) (v : List Int) (k : Nat) :=
  (fs.zipWith (fun f x => f k * x) v).sum

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem runBasis (fs : List (Nat → Int)) (v : List Int) (s k : Nat) :
    runSpokes s (applyBasis fs v) k =
      (List.zipWith (· * ·) (fs.map (fun f => runSpokes s f k)) v).sum := by
  induction fs generalizing v with
  | nil => change runSpokes s (fun _ => 0) k = 0; rw [runZero]
  | cons f fs ih =>
    cases v with
    | nil => change runSpokes s (fun _ => 0) k = 0; rw [runZero]
    | cons c cs =>
      have he : applyBasis (f::fs) (c::cs) = fun j => applyBasis fs cs j + c*f j := by
        funext j; simp [applyBasis]; ring
      rw [he,runAffine]
      simp only [ih, List.map_cons, List.zipWith_cons_cons, List.sum_cons]
      ring

end SwitchTransfer

namespace SwitchTransfer
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def unbytes : Nat → Nat → List Nat
  | 0, _ => []
  | d+1,k => if k == 0 then [] else Nat.land k 255 :: unbytes d (Nat.shiftRight k 8)

def Table.left : Table → Table
  | .empty => .empty
  | .node _ _ l _ => l

def Table.right : Table → Table
  | .empty => .empty
  | .node _ _ _ r => r

def Table.top (p : Nat → Int → Bool) : Table → Bool
  | .empty => true
  | .node k v _ _ => p k v

theorem combine (t : Table) (p : Nat → Int → Bool) (hm : t.top p = true)
    (hl : t.left.all p = true) (hr : t.right.all p = true) : t.all p = true := by
  cases t <;> simp_all [Table.top, Table.all, Table.left, Table.right]


/-- Leave each subtree at the given depth as a separate kernel check. -/
def CapChunks (t : Table) (p : Nat → Int → Bool) : Nat → Prop
  | 0 => t.all p = true
  | d+1 => t.top p = true ∧ CapChunks t.left p d ∧ CapChunks t.right p d

theorem capChunks_sound (t : Table) (p : Nat → Int → Bool) (d : Nat)
    (h : CapChunks t p d) : t.all p = true := by
  induction d generalizing t with
  | zero => exact h
  | succ d ih => exact combine t p h.1 (ih _ h.2.1) (ih _ h.2.2)

end SwitchTransfer
namespace MoharBridge

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def address (s : State) : Nat := s.foldr (fun x k => x + (k <<< 9)) 0

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def blocks : Nat → Nat → State
  | 0, _ => []
  | n+1, k => if k == 0 then [] else (k &&& 511) :: blocks n (k >>> 9)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def fits (s : State) : Bool :=
  s.length ≤ 7 && s.all (fun x => x != 0 && x < 512)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem blocks_address (xs : State) (fuel : Nat) (size : xs.length ≤ fuel)
    (bounds : ∀ x ∈ xs, x ≠ 0 ∧ x < 512) : blocks fuel (address xs) = xs := by
  induction xs generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons x xs ih =>
    cases fuel with
    | zero => simp at size
    | succ fuel =>
      have hx := bounds x List.mem_cons_self
      have len : xs.length ≤ fuel := by simp at size; omega
      have code : address (x :: xs) = x + 512*address xs := by
        change x + (address xs <<< 9) = _
        rw [Nat.shiftLeft_eq]
        omega
      have nz : address (x :: xs) ≠ 0 := by omega
      simp only [blocks, beq_iff_eq, if_neg nz]
      rw [Nat.and_two_pow_sub_one_eq_mod (n := 9), Nat.shiftRight_eq_div_pow, code]
      have lo : (x + 512*address xs)%512 = x := by omega
      have hi : (x + 512*address xs)/512 = address xs := by omega
      rw [lo, hi, ih fuel len (fun y hy => bounds y (List.mem_cons_of_mem x hy))]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem decode_fits {s : State} (h : fits s = true) : blocks 7 (address s) = s := by
  simp only [fits, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  exact blocks_address _ _ h.1 h.2

abbrev StateTerms := List (State × Int)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def insertBlock (x : Nat) : State → State
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertBlock x ys

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def sortBlocks : State → State
  | [] => []
  | x :: xs => insertBlock x (sortBlocks xs)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem insertBlock_perm (x : Nat) (s : State) : (insertBlock x s).Perm (x :: s) := by
  induction s with
  | nil => rfl
  | cons y s ih =>
    unfold insertBlock
    split
    · rfl
    · exact (ih.cons y).trans (.swap x y s)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem insertBlock_order (x : Nat) (s : State) (ordered : s.Pairwise (· ≤ ·)) :
    (insertBlock x s).Pairwise (· ≤ ·) := by
  induction s with
  | nil => simp [insertBlock]
  | cons y s ih =>
    obtain ⟨allY,tail⟩ := List.pairwise_cons.mp ordered
    unfold insertBlock
    split
    · rename_i h
      exact List.pairwise_cons.mpr ⟨fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact h
        · exact h.trans (allY z hz), ordered⟩
    · rename_i h
      refine List.pairwise_cons.mpr ⟨?_, ih tail⟩
      intro z hz
      rcases List.mem_cons.mp ((insertBlock_perm x s).mem_iff.mp hz) with rfl | hz
      · omega
      · exact allY z hz

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem sorted_blocks (s : State) : sortBlocks s = canonical s := by
  have ordered : (sortBlocks s).Pairwise (· ≤ ·) := by
    induction s with
    | nil => simp [sortBlocks]
    | cons x s ih => exact insertBlock_order x _ ih
  have perms (xs : State) : (sortBlocks xs).Perm xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => exact (insertBlock_perm x _).trans (ih.cons x)
  have eq := congrArg (fun ms : Multiset Nat => ms.sort (· ≤ ·)) (Quot.sound (perms s))
  change (sortBlocks s).mergeSort = canonical s at eq
  have version : (sortBlocks s).Pairwise (fun x y => decide (x ≤ y) = true) := by simpa using ordered
  rwa [List.mergeSort_of_pairwise version] at eq

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def destination (rest more : State) (rename : Nat → Nat) : Option State :=
  if more.any singleton then none
  else some (sortBlocks (((rest ++ more).filter (· != 0)).map rename))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def term (rest more : State) (rename : Nat → Nat) (c : Int) : StateTerms :=
  match destination rest more rename with
  | none => []
  | some s => [(s,c)]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def stateDot (ts : StateTerms) (f : State → Int) : Int :=
  (ts.map fun e => e.2 * f e.1).sum

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem stateDot_append (a b : StateTerms) (f : State → Int) :
    stateDot (a ++ b) f = stateDot a f + stateDot b f := by
  simp [stateDot, List.sum_append]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem stateDot_term (r m : State) (rename : Nat → Nat) (c : Int) (f : State → Int) :
    stateDot (term r m rename c) f = c * replaceBlocks r m rename f := by
  unfold term destination replaceBlocks
  cases h : m.any singleton <;> simp only [h, Bool.false_eq_true, if_true, if_false, stateDot,
    List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, add_zero, mul_zero, sorted_blocks]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def spokeTerms (j : Fin 14) (s : State) (h x : Nat) : StateTerms :=
  let w := (digit x 1 : Int)
  if digit x 1 == 0 then [] else
  let last := j.val == 13
  let t := if last then 1 else 32
  let rename := fun x => if last then x - digit x 32 * 32 + digit x 32 else x
  let rest := s.erase x
  let k := fun more c => term (if h != 0 && x != h then rest.erase h else rest) more rename c
  if h = 0 then k [x-1+t+16] (2*w) ++ k [x-1,t+16] (-2*w)
  else if h = x then k [x-1+t] (5*w) ++ k [x-1-16,t+16] (2*w)
  else k [x+h-1+t] (2*w) ++ k [x-1+t,h] (-2*w) ++ k [x-1,h+t] (-2*w) ++
    k [x-1+t+16,h-16] (-2*w) ++ k [x-1,h-16,t+16] (2*w)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def stateRow (j : Fin 14) (s : State) : StateTerms :=
  let h := (s.find? (fun x => digit x 16 != 0)).getD 0
  s.flatMap (spokeTerms j s h)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem stateDot_flatMap {α : Type} (xs : List α) (ts : α → StateTerms) (f : State → Int) :
    stateDot (xs.flatMap ts) f = (xs.map fun x => stateDot (ts x) f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, stateDot_append, ih, List.map_cons, List.sum_cons]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem spokeTerms_correct (j : Fin 14) (s : State) (x : Nat) (f : State → Int) :
    stateDot (spokeTerms j s ((s.find? (fun z => digit z 16 != 0)).getD 0) x) f =
      (if digit x 1 == 0 then 0 else
        (digit x 1 : Int) * selectedBlock 11 2 j f s x) := by
  let h := (s.find? (fun z => digit z 16 != 0)).getD 0
  change stateDot (spokeTerms j s h x) f = _
  by_cases z : digit x 1 = 0
  · simp [spokeTerms, z, stateDot]
  simp only [spokeTerms, beq_iff_eq, if_neg z, selectedBlock]
  change _ = _ * (if h = 0 then _ else if h = x then _ else _)
  by_cases hh : h = 0
  · simp only [if_pos hh, stateDot_append, stateDot_term]; ring
  · by_cases hx : h = x
    · simp only [if_neg hh, if_pos hx, stateDot_append, stateDot_term]; ring
    · simp only [if_neg hh, if_neg hx, stateDot_append, stateDot_term]; ring

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem stateRow_correct (j : Fin 14) (s : State) (f : State → Int) :
    stateDot (stateRow j s) f = phase 11 2 j f s := by
  unfold stateRow phase
  rw [stateDot_flatMap]
  congr 1
  exact List.map_congr_left (fun x _ => spokeTerms_correct j s x f)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def pairTerms (hubFirst : Bool) (s : State) : StateTerms :=
  let first := if hubFirst then 16 else 1
  s.zipIdx.flatMap fun (x,i) =>
    s.zipIdx.flatMap fun (y,j) =>
      let w := digit x first * (digit y 1 - (if !hubFirst && i == j then 1 else 0))
      if w == 0 then [] else
      let rest := ((s.zipIdx.filter (fun p => p.2 != i && p.2 != j)).map Prod.fst)
      let k := fun more c => term rest more id c
      if i = j then k [x-first-1] (9*w)
      else k [x+y-first-1] (2*w) ++ k [x-first,y-1] (-2*w)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem pairTerms_correct (hubFirst : Bool) (s : State) (f : State → Int) :
    stateDot (pairTerms hubFirst s) f = closePair hubFirst 11 2 f s := by
  unfold pairTerms closePair
  rw [stateDot_flatMap]
  congr 1
  apply List.map_congr_left
  rintro ⟨x,i⟩ _
  rw [stateDot_flatMap]
  congr 1
  apply List.map_congr_left
  rintro ⟨y,j⟩ _
  let first := if hubFirst then 16 else 1
  let w := digit x first * (digit y 1 - (if !hubFirst && i == j then 1 else 0))
  change stateDot (if w == 0 then [] else _) f =
    if w == 0 then 0 else _
  by_cases zero : w = 0
  · simp [zero, stateDot]
  simp only [beq_iff_eq, if_neg zero]
  by_cases same : i = j
  · simp only [if_pos same, stateDot_term]; ring
  · simp only [if_neg same, stateDot_append, stateDot_term]; ring

end MoharBridge
namespace MoharBridge

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def checkedAddress : Nat → State → Option Nat
  | _, [] => some 0
  | 0, _ :: _ => none
  | n+1, x :: xs =>
    if x == 0 || !(x < 512) then none
    else (checkedAddress n xs).map (fun k => x + (k <<< 9))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedAddress_sound (s : State) (n k : Nat) (h : checkedAddress n s = some k) :
    k = address s ∧ s.length ≤ n ∧ ∀ x ∈ s, x ≠ 0 ∧ x < 512 := by
  induction s generalizing n k with
  | nil =>
    cases n <;> simpa [checkedAddress, address, Eq.comm] using h
  | cons x xs ih =>
    cases n with
    | zero => simp [checkedAddress] at h
    | succ n =>
      unfold checkedAddress at h
      split at h
      · contradiction
      next good =>
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_or,
          not_not] at good
        cases e : checkedAddress n xs with
        | none => simp [e] at h
        | some a =>
          obtain ⟨rfl,len,fit⟩ := ih _ _ e
          simp only [e, Option.map_some, Option.some.injEq] at h
          refine ⟨h.symm, by simpa using len, ?_⟩
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact good
          · exact fit _ hy

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedAddress_fit {s : State} {k : Nat} (h : checkedAddress 7 s = some k) :
    k = address s ∧ fits s = true := by
  obtain ⟨eq,len,fit⟩ := checkedAddress_sound _ _ _ h
  refine ⟨eq, ?_⟩
  simpa only [fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] using And.intro len fit

end MoharBridge
namespace MoharBridge

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def insertPresent (x : Nat) (s : State) : State :=
  if x == 0 then s else insertBlock x s

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem insert_present (rest more : State) (ordered : rest.Pairwise (· ≤ ·))
    (positive : ∀ x ∈ rest, x ≠ 0) :
    more.foldr insertPresent rest = canonical ((rest ++ more).filter (· != 0)) := by
  have keep : rest.filter (· != 0) = rest :=
    List.filter_eq_self.mpr (fun x hx => bne_iff_ne.mpr (positive x hx))
  have struct (xs : State) : (xs.foldr insertPresent rest).Pairwise (· ≤ ·) ∧
      (xs.foldr insertPresent rest).Perm ((rest ++ xs).filter (· != 0)) := by
    induction xs with
    | nil => simp [ordered, keep]
    | cons x xs ih =>
      by_cases hx : x = 0
      · simpa [insertPresent, hx, List.filter_append, keep] using ih
      · refine ⟨?_, ?_⟩
        · simpa only [List.foldr_cons, insertPresent, beq_iff_eq, if_neg hx] using
            insertBlock_order x _ ih.1
        · have hp := ih.2
          rw [List.filter_append, keep] at hp
          have perm := (insertBlock_perm x _).trans ((hp.cons x).trans (List.perm_middle.symm))
          simpa only [List.foldr_cons, insertPresent, beq_iff_eq, if_neg hx, List.filter_append, keep,
            List.filter_cons, bne_iff_ne, if_pos hx] using perm
  obtain ⟨ordered', perm⟩ := struct more
  have eq := congrArg (fun ms : Multiset Nat => ms.sort (· ≤ ·)) (Quot.sound perm)
  change (more.foldr insertPresent rest).mergeSort = _ at eq
  have version : (more.foldr insertPresent rest).Pairwise (fun x y => decide (x ≤ y) = true) :=
    by simpa using ordered'
  rw [List.mergeSort_of_pairwise version] at eq
  exact eq

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def termBeforeReset (rest more : State) (c : Int) : StateTerms :=
  if more.any singleton then [] else [(more.foldr insertPresent rest, c)]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem term_before_reset (rest more : State) (c : Int) (ordered : rest.Pairwise (· ≤ ·))
    (positive : ∀ x ∈ rest, x ≠ 0) : termBeforeReset rest more c = term rest more id c := by
  unfold termBeforeReset term destination
  cases h : more.any singleton <;>
    simp only [h, if_true, Bool.false_eq_true, if_false, List.map_id, sorted_blocks,
      insert_present rest more ordered positive]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def beforeResetTerms (s : State) (h x : Nat) : StateTerms :=
  let w := (digit x 1 : Int)
  if digit x 1 == 0 then [] else
  let rest := s.erase x
  let k := termBeforeReset (if h != 0 && x != h then rest.erase h else rest)
  if h = 0 then k [x-1+32+16] (2*w) ++ k [x-1,32+16] (-2*w)
  else if h = x then k [x-1+32] (5*w) ++ k [x-1-16,32+16] (2*w)
  else k [x+h-1+32] (2*w) ++ k [x-1+32,h] (-2*w) ++ k [x-1,h+32] (-2*w) ++
    k [x-1+32+16,h-16] (-2*w) ++ k [x-1,h-16,32+16] (2*w)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem before_reset (j : Fin 14) (early : j.val ≠ 13) (s : State) (h x : Nat)
    (ordered : s.Pairwise (· ≤ ·)) (positive : ∀ y ∈ s, y ≠ 0) :
    beforeResetTerms s h x = spokeTerms j s h x := by
  let r := if h != 0 && x != h then (s.erase x).erase h else s.erase x
  have sub : r.Sublist s := by
    unfold r
    split
    · exact List.erase_sublist.trans List.erase_sublist
    · exact List.erase_sublist
  have agree (more : State) (c : Int) : termBeforeReset r more c = term r more id c :=
    term_before_reset _ _ _ (ordered.sublist sub) (fun y hy => positive y (sub.subset hy))
  change (if digit x 1 == 0 then [] else _) = spokeTerms j s h x
  simp only [beforeResetTerms, spokeTerms, beq_iff_eq, if_neg early]
  change (if digit x 1 = 0 then [] else if h = 0 then _ else if h = x then _ else _) = _
  have same : termBeforeReset r = fun more c => term r more id c := funext fun m => funext (agree m)
  rw [same]
  rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def fastStateRow (j : Fin 14) (s : State) : StateTerms :=
  if (j.val == 13) || !(s.all (· != 0)) || !(s.Pairwise (· ≤ ·)) then stateRow j s
  else
    let h := (s.find? (fun x => digit x 16 != 0)).getD 0
    s.flatMap (beforeResetTerms s h)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem fastStateRow_correct (j : Fin 14) (s : State) (f : State → Int) :
    stateDot (fastStateRow j s) f = phase 11 2 j f s := by
  unfold fastStateRow
  split
  · exact stateRow_correct _ _ _
  rename_i guard
  simp only [Bool.or_eq_true, beq_iff_eq, not_or, Bool.not_eq_true', not_not,
    ← Bool.not_eq_true] at guard
  rw [← stateRow_correct]
  unfold stateRow
  congr 1
  apply congrArg (fun g => s.flatMap g)
  funext x
  apply before_reset _ guard.1.1 _ _ _ (of_decide_eq_true guard.2)
  exact fun y hy => bne_iff_ne.mp (List.all_eq_true.mp guard.1.2 y hy)

end MoharBridge
namespace MoharBridge

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def stateFold (read : Nat → Option Int) : StateTerms → Int → Option Int
  | [], a => some a
  | (s,c)::ts, a =>
    match checkedAddress 7 s with
    | none => none
    | some k =>
      match read k with
      | none => none
      | some v => stateFold read ts (Int.add a (Int.mul c v))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem stateFold_correct (read : Nat → Option Int) (f : State → Int)
    (sound : ∀ s v, fits s = true → read (address s) = some v → v = f s)
    (es : StateTerms) (a z : Int) (h : stateFold read es a = some z) :
    z = a + stateDot es f := by
  induction es generalizing a with
  | nil => simpa [stateFold, stateDot] using (Option.some.inj h).symm
  | cons e es ih =>
    rcases e with ⟨s,c⟩
    cases hf : checkedAddress 7 s with
    | none => simp [stateFold, hf] at h
    | some k =>
      obtain ⟨rfl, fit⟩ := checkedAddress_fit hf
      cases hr : read (address s) with
      | none => simp [stateFold, hf, hr] at h
      | some v =>
        simp only [stateFold, hf, hr] at h
        have eq := ih _ h
        rw [sound _ _ fit hr] at eq
        simpa only [Int.add_def, Int.mul_def, stateDot, List.map_cons, List.sum_cons, add_assoc] using eq

end MoharBridge
namespace SwitchTransfer.Fast

open MoharBridge

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def phaseIndex (n : Nat) : Fin 14 := Fin.ofNat 14 (14 - n)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def suffix : Nat → (State → Int) → State → Int
  | 0,f => f
  | n+1,f => phase 11 2 (phaseIndex (n+1)) (suffix n f)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem suffix_layer (f : State → Int) : suffix 14 f = layer 11 2 f := by rfl

end SwitchTransfer.Fast
namespace MoharBridge

open SwitchTransfer

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def capSuffix : Nat → State → Int
  | 0 => cap 11 2
  | n+1 => closePair false 11 2 (capSuffix n)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def capCheck (prior : Table) (hubFirst : Bool) (k : Nat) (v : Int) : Bool :=
  stateFold prior.find (pairTerms hubFirst (blocks 7 k)) 0 == some v

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def capTable (keys : List Nat) (hubFirst : Bool) (prior : Table) : Table :=
  table (keys.map fun k => (k,(stateFold prior.find (pairTerms hubFirst (blocks 7 k)) 0).getD 0))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def capKeys (ends : Nat) : List Nat :=
  (parts 7 ends 0 0).map (fun k => address (unbytes 7 k))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def baseTable : Table := eval% table ((capKeys 3).map fun k => (k,cap 11 2 (blocks 7 k)))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def CapSound (tab : Table) (f : State → Int) : Prop :=
  ∀ k v, tab.find k = some v → v = f (blocks 7 k)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem baseSound : CapSound baseTable (capSuffix 0) := by
  intro k v get
  have verified : baseTable.all (fun k v => v == cap 11 2 (blocks 7 k)) = true := by decide +kernel
  exact beq_iff_eq.mp (baseTable.all_find _ verified k v get)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem cap_sound (t u : Table) (f : State → Int) (hubFirst : Bool)
    (prior : CapSound t f) (checked : u.all (capCheck t hubFirst) = true) :
    CapSound u (closePair hubFirst 11 2 f) := by
  intro k v get
  have verified := beq_iff_eq.mp (u.all_find _ checked k v get)
  have row := stateFold_correct t.find f (fun s w fit h => by
      rw [← decode_fits fit]
      exact prior _ _ h) _ _ _ verified
  simpa only [zero_add, pairTerms_correct] using row

end MoharBridge
namespace SwitchTransfer

open MoharBridge

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def byteWord (xs : List Nat) : Nat := xs.foldr (fun x k => x + 256*k) 0

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem byteWord_cons (x : Nat) (xs : List Nat) :
    byteWord (x :: xs) = x + 256*byteWord xs := rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem byteWord_append (xs ys : List Nat) :
    byteWord (xs ++ ys) = byteWord xs + 256^xs.length * byteWord ys := by
  induction xs with
  | nil => simp [byteWord]
  | cons x xs ih =>
    simp only [List.cons_append, byteWord_cons, ih, List.length_cons, pow_succ]
    ring

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem byteWord_low (x : Nat) (xs : List Nat) (fit : x < 256) :
    Nat.land (byteWord (x :: xs)) 255 = x := by
  change (byteWord (x :: xs) &&& (2^8-1)) = x
  rw [Nat.and_two_pow_sub_one_eq_mod (n := 8), byteWord_cons]
  change (x + 256 * byteWord xs)%256 = x
  omega

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem byteWord_high (x : Nat) (xs : List Nat) (fit : x < 256) :
    Nat.shiftRight (byteWord (x :: xs)) 8 = byteWord xs := by
  change (byteWord (x :: xs) >>> 8) = byteWord xs
  rw [Nat.shiftRight_eq_div_pow, byteWord_cons]
  change (x + 256 * byteWord xs)/256 = byteWord xs
  omega

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem unbytes_byteWord (xs : List Nat) (len : xs.length ≤ fuel)
    (fit : ∀ x ∈ xs, 0 < x ∧ x < 256) : unbytes fuel (byteWord xs) = xs := by
  induction xs generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons x xs ih =>
    cases fuel with
    | zero => simp at len
    | succ fuel =>
      obtain ⟨pos,small⟩ := fit x List.mem_cons_self
      have nz : byteWord (x :: xs) ≠ 0 := by rw [byteWord_cons]; omega
      simp only [unbytes, beq_iff_eq, if_neg nz, byteWord_low x xs small, byteWord_high x xs small]
      rw [ih (by simpa using len) (fun y hy => fit y (.tail _ hy))]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ins_byteWord (xs : List Nat) (len : xs.length ≤ fuel) (a : Nat)
    (fit : ∀ w ∈ xs, 0 < w ∧ w < 256) :
    ins fuel a (byteWord xs) = byteWord (insertBlock a xs) := by
  induction xs generalizing fuel with
  | nil => cases fuel <;> simp [ins, byteWord, insertBlock]
  | cons x xs ih =>
    cases fuel with
    | zero => simp at len
    | succ fuel =>
      obtain ⟨pos,small⟩ := fit x List.mem_cons_self
      have nz : byteWord (x :: xs) ≠ 0 := by rw [byteWord_cons]; omega
      simp only [ins, beq_iff_eq, if_neg nz, byteWord_low x xs small, byteWord_high x xs small,
        insertBlock, Nat.ble_eq]
      by_cases e : a ≤ x
      · simp only [if_pos e, byteWord_cons]
      · simp only [if_neg e]
        rw [ih (by simpa using len) (fun y hy => fit y (.tail _ hy))]
        rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem put_byteWord (xs : List Nat) (a : Nat) (len : xs.length ≤ 8)
    (fit : ∀ w ∈ xs, 0 < w ∧ w < 256) :
    put a (byteWord xs) = byteWord (insertPresent a xs) := by
  simp only [put, insertPresent, ins_byteWord xs len a fit]
  split <;> rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def wireScan (h : Nat) (done : List Nat) : List Nat → Terms → Terms
  | [], ts => ts
  | w :: ws, ts =>
    let ts := if Nat.land w 15 == 0 then ts else wireTerms w h (byteWord (done ++ ws)) ts
    wireScan h (done ++ [w]) ws ts

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem allWireTerms_byteWord (h fuel : Nat) (done xs : List Nat) (ts : Terms)
    (len : xs.length ≤ fuel) (fit : ∀ w ∈ xs, 0 < w ∧ w < 256) :
    allWireTerms h fuel (byteWord done) (256^done.length) (byteWord xs) ts =
      wireScan h done xs ts := by
  induction xs generalizing fuel done ts with
  | nil => cases fuel <;> simp [allWireTerms, byteWord, wireScan]
  | cons x xs ih =>
    cases fuel with
    | zero => simp at len
    | succ fuel =>
      obtain ⟨pos,small⟩ := fit x List.mem_cons_self
      have nz : byteWord (x :: xs) ≠ 0 := by rw [byteWord_cons]; omega
      simp only [allWireTerms, wireScan, beq_iff_eq, if_neg nz, byteWord_low x xs small,
        byteWord_high x xs small, ← byteWord_append]
      have low : byteWord done + 256^done.length*x = byteWord (done ++ [x]) := by
        simp only [byteWord_append, byteWord_cons]
        rfl
      have shift : 256^done.length*256 = 256^(done ++ [x]).length := by
        simp [List.length_append, pow_succ]
      rw [low, shift]
      exact ih fuel _ _ (by simpa using len) (fun y hy => fit y (.tail _ hy))

end SwitchTransfer
namespace SwitchTransfer.Fast

open MoharBridge

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def view (old k : Nat) : State :=
  let convert := fun w =>
    let u := w &&& 15
    let v := w >>> 4
    if old == 0 then u + v else u + 32*v
  let h := 16 + convert (k &&& 255)
  sortBlocks (h :: (unbytes 7 (k >>> 8)).map convert)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def translated (old k : Nat) : StateTerms :=
  (terms k).map fun (dest,c) => (view (old-1) dest,c)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def alignment (old k : Nat) : Bool :=
  (translated old k).isPerm (fastStateRow (phaseIndex old) (view old k))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def Anchor (ks : List Nat) (f : State → Int) (g : Nat → Int) : Prop :=
  ∀ k ∈ ks, f (view 14 k) = g (16*k)

end SwitchTransfer.Fast
namespace SwitchTransfer

open MoharBridge

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def low (w : Nat) := w % 16
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def high (w : Nat) := w / 16
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def physical (w : Nat) := low w + 32*high w
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def wires (w : Nat) := low w + high w

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem low_land (w : Nat) : Nat.land w 15 = low w := by
  exact Nat.and_two_pow_sub_one_eq_mod (n := 4) w

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem physical_zero (w : Nat) : physical w = 0 ↔ w = 0 := by
  unfold physical low high
  omega

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem physical_prev (w : Nat) (active : 0 < low w) :
    physical (w-1) = physical w-1 := by
  unfold physical low high at *
  omega

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem physical_visit (w : Nat) (active : 0 < low w) :
    physical (w+15) = physical w+31 := by
  unfold physical low high at *
  omega

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem physical_addVisit (w : Nat) : physical (w+16) = physical w+32 := by
  unfold physical low high
  omega

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem physical_merge (h w : Nat) (active : 0 < low w) (size : wires h + wires w ≤ 14) :
    physical (h+w+15) = physical h + physical w + 31 := by
  unfold physical wires low high at *
  omega

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem compact_cases_fit (h w : Nat) (active : 0 < low w) (size : wires h + wires w ≤ 14) :
    h < 256 ∧ w < 256 ∧ h+w+15 < 256 ∧ w+15 < 256 ∧ h+16 < 256 ∧ w-1 < 256 := by
  unfold wires low high at *
  omega

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem physical_hub_digit (w : Nat) :
    MoharBridge.digit (physical w+16) 16 = 1 := by
  unfold MoharBridge.digit physical low high
  simp only [if_true, if_pos rfl]
  omega

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem physical_no_hub (w : Nat) : MoharBridge.digit (physical w) 16 = 0 := by
  unfold MoharBridge.digit physical low high
  simp only [if_true, if_pos rfl]
  omega

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem physical_old (w : Nat) : MoharBridge.digit (physical w) 1 = low w := by
  unfold MoharBridge.digit physical low high
  simp only [if_neg (by decide : (1 : Nat) ≠ 16)]
  omega

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem physical_hub_old (w : Nat) :
    MoharBridge.digit (physical w+16) 1 = low w := by
  unfold MoharBridge.digit physical low high
  simp only [if_neg (by decide : (1 : Nat) ≠ 16)]
  omega

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem singleton_ordinary (w : Nat) (fit : w < 256) :
    MoharBridge.singleton (physical w) = !ordinary w := by
  have all : ∀ k : Fin 256, MoharBridge.singleton (physical k) = !ordinary k :=
    by decide +kernel
  exact all ⟨w,fit⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem singleton_hub (w : Nat) (fit : w < 256) :
    MoharBridge.singleton (physical w+16) = (w == 0) := by
  have all : ∀ k : Fin 256, MoharBridge.singleton (physical k+16) = (k.val == 0) :=
    by decide +kernel
  exact all ⟨w,fit⟩

end SwitchTransfer
namespace SwitchTransfer

open MoharBridge

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def ValidBytes (xs : List Nat) : Prop := ∀ x ∈ xs, 0 < x ∧ x < 256

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem insertPresent_valid (whereWas : ValidBytes xs) (x : Nat) (bound : x < 256) :
    ValidBytes (insertPresent x xs) := by
  by_cases z : x = 0
  · simpa [insertPresent,z] using whereWas
  · simp only [insertPresent,beq_iff_eq,if_neg z]
    intro y hy
    rcases List.mem_cons.mp ((insertBlock_perm _ _).mem_iff.mp hy) with rfl | he
    · exact ⟨by omega, bound⟩
    · exact whereWas y he

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem insertPresent_length_le (x : Nat) (xs : List Nat) :
    (insertPresent x xs).length ≤ xs.length+1 := by
  unfold insertPresent
  split
  · omega
  · exact Nat.le_of_eq (insertBlock_perm _ _).length_eq

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem insertPresent_filter_perm (xs more : List Nat) (positive : ∀ x ∈ xs, x ≠ 0) :
    (more.foldr insertPresent xs).Perm ((xs ++ more).filter (· != 0)) := by
  have keep : xs.filter (· != 0) = xs :=
    List.filter_eq_self.mpr (fun x hx => bne_iff_ne.mpr (positive x hx))
  induction more with
  | nil => simp [keep]
  | cons x more ih =>
    by_cases hx : x = 0
    · simpa [insertPresent, hx, List.filter_append, keep] using ih
    · rw [List.filter_append, keep] at ih
      have perm := (insertBlock_perm x _).trans ((ih.cons x).trans List.perm_middle.symm)
      simpa only [List.foldr_cons, insertPresent, beq_iff_eq, if_neg hx, List.filter_append,
        keep, List.filter_cons, bne_iff_ne, if_pos hx] using perm

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem sortBlocks_perm_eq {xs ys : State} (perm : xs.Perm ys) :
    sortBlocks xs = sortBlocks ys := by
  rw [sorted_blocks, sorted_blocks]
  exact congrArg (fun xs : Multiset Nat => xs.sort (· ≤ ·)) (Quot.sound perm)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem physical_filter (xs : List Nat) :
    (xs.map physical).filter (· != 0) = (xs.filter (· != 0)).map physical := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases zero : x = 0 <;> simp [List.filter_cons, ih, bne_iff_ne, physical_zero, zero]

end SwitchTransfer

namespace SwitchTransfer.Fast

open MoharBridge

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem view_open (n h : Nat) (xs : List Nat) (step : n ≠ 0) (small : h < 256)
    (fit : ValidBytes xs) (len : xs.length ≤ 7) :
    view n (h + 256*byteWord xs) = sortBlocks ((physical h+16) :: xs.map physical) := by
  have low : ((h+256*byteWord xs) &&& 255) = h := byteWord_low _ _ small
  have high : ((h+256*byteWord xs) >>> 8) = byteWord xs := byteWord_high _ _ small
  simp only [view, low, high, unbytes_byteWord _ len fit, beq_iff_eq, if_neg step]
  have eq (w : Nat) : (w &&& 15) + 32*(w >>> 4) = physical w := by
    have field : (w &&& 15) = SwitchTransfer.low w := low_land w
    rw [field, Nat.shiftRight_eq_div_pow]
    rfl
  simp only [eq, add_comm 16]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem addTerm_symbolic (n h a b : Nat) (r : List Nat) (c : Int) (ts : Terms)
    (step : n ≠ 0) (hh : h < 256) (ha : a < 256) (hb : b < 256)
    (fit : ValidBytes r) (size : r.length ≤ 5 ∨ (r.length ≤ 6 ∧ (a = 0 ∨ b = 0))) (f : State → Int) :
    dot (addTerm h a b (byteWord r) c ts) (fun k => f (view n k)) =
      stateDot (term (r.map physical) [physical h+16, physical a, physical b] id c) f +
        dot ts (fun k => f (view n k)) := by
  let new := insertPresent a (insertPresent b r)
  have fitB := insertPresent_valid fit b hb
  have lenB := insertPresent_length_le b r
  have lenNew := insertPresent_length_le a (insertPresent b r)
  have fitNew := insertPresent_valid fitB a ha
  have lenRest : r.length ≤ 6 := size.elim (by omega) And.left
  have code : put a (put b (byteWord r)) = byteWord new := by
    rw [put_byteWord _ _ (by omega) fit, put_byteWord _ _ (by omega) fitB]
  have finalSize : new.length ≤ 7 := by
    rcases size with small | ⟨bounded, zero | zero⟩
    · dsimp [new]
      omega
    · simpa [new,zero,insertPresent] using lenB.trans (show r.length+1 ≤ 7 by omega)
    · have h := insertPresent_length_le a r
      simpa [new,zero,insertPresent] using h.trans (show r.length+1 ≤ 7 by omega)
  have decode := view_open n h new step hh fitNew finalSize
  have perm := insertPresent_filter_perm r [a,b] (fun x hx => (fit x hx).1.ne')
  change new.Perm ((r ++ [a,b]).filter (· != 0)) at perm
  have states : sortBlocks ((physical h+16) :: new.map physical) =
      sortBlocks (((r.map physical ++ [physical h+16, physical a, physical b]).filter (· != 0)).map id) := by
    apply sortBlocks_perm_eq
    have hp := (perm.map physical).cons (physical h+16)
    rw [← physical_filter, List.map_append] at hp
    rw [List.map_id]
    refine hp.trans ?_
    have move := (List.perm_middle (a := physical h+16) (l₁ := r.map physical)
      (l₂ := [physical a, physical b])).symm.filter (· != 0)
    simpa [physical_zero, List.filter_cons, List.filter_append] using move
  have prune : ([physical h+16, physical a, physical b].any singleton) =
      !(h != 0 && ordinary a && ordinary b) := by
    simp only [List.any_cons,List.any_nil,singleton_hub _ hh,singleton_ordinary _ ha,
      singleton_ordinary _ hb]
    change _ = !(!(h == 0) && ordinary a && ordinary b)
    cases (h == 0) <;> cases ordinary a <;> cases ordinary b <;> rfl
  unfold addTerm term destination
  rw [prune]
  cases flag : (h != 0 && ordinary a && ordinary b)
  · simp [flag, stateDot]
  · simp only [flag, if_true, Bool.not_true, Bool.false_eq_true, if_false,
      dot, stateDot, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, code, decode, states]

end SwitchTransfer.Fast
namespace MoharBridge

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem sortBlocks_perm (s : State) : (sortBlocks s).Perm s := by
  induction s with
  | nil => rfl
  | cons x xs ih => exact (insertBlock_perm x _).trans (ih.cons x)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem singleton_filter (s : State) : (s.filter (· != 0)).any singleton = s.any singleton := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    by_cases z : x = 0
    · subst x
      simp [singleton, ih]
    · simp [z, ih]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem term_same {r r' m m' : State} (rest : r.Perm r')
    (more : (m.filter (· != 0)).Perm (m'.filter (· != 0))) (c : Int) :
    term r m id c = term r' m' id c := by
  have flag := more.any_eq (f := singleton)
  rw [singleton_filter, singleton_filter] at flag
  have dst := SwitchTransfer.sortBlocks_perm_eq ((rest.filter (· != 0)).append more)
  unfold term destination
  rw [flag]
  cases eq : m'.any singleton <;> simp only [eq, Bool.false_eq_true, if_true, if_false,
    List.filter_append, List.map_id, dst]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem filter_append_zero (s : State) :
    (s ++ [0]).filter (· != 0) = s.filter (· != 0) := by
  rw [List.filter_append]
  change s.filter (· != 0) ++ [] = s.filter (· != 0)
  exact List.append_nil _

end MoharBridge

namespace SwitchTransfer.Fast

open MoharBridge

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem wireTerms_symbolic (n h w : Nat) (r : State) (s : State) (f : State → Int)
    (j : Fin 14) (early : j.val ≠ 13) (positive : n ≠ 0) (active : 0 < low w)
    (size : wires h + wires w ≤ 14) (fits : ValidBytes r) (len : r.length ≤ 5)
    (input : s.Perm (physical w :: (physical h+16) :: r.map physical)) (tail : Terms) :
    dot (wireTerms w h (byteWord r) tail) (fun k => f (view n k)) =
      stateDot (spokeTerms j s (physical h+16) (physical w)) f + dot tail (fun k => f (view n k)) := by
  have ⟨hh,hw,hm,hn,ht,hp⟩ := compact_cases_fit h w active size
  have v := physical_visit w active
  have p := physical_prev w active
  have m := physical_merge h w active size
  have hv := physical_addVisit h
  have diff : physical w ≠ physical h+16 := by
    intro eq
    have := congrArg (fun x => MoharBridge.digit x 16) eq
    simp only [physical_no_hub,physical_hub_digit,Nat.zero_ne_one] at this
  have hubNz : physical h+16 ≠ 0 := by omega
  have positiveCode : 0 < physical w := by unfold physical; omega
  have zeroCode : physical 0 = 0 := by decide
  have room : physical w - 1 + 32 = physical w + 31 := by
    omega
  have blockErase :
      ((s.erase (physical w)).erase (physical h+16)).Perm (r.map physical) := by
    simpa using (input.erase (physical w)).erase (physical h+16)
  have nz : MoharBridge.digit (physical w) 1 ≠ 0 := by rw [physical_old]; omega
  have termEq (x y : State) (hx : (x.filter (· != 0)).Perm (y.filter (· != 0))) (c : Int) :
      term (r.map physical) x id c =
      term ((s.erase (physical w)).erase (physical h+16)) y id c :=
    term_same blockErase.symm hx c
  have cut0 (c : Int) :
      term (r.map physical) [physical (h+w+15)+16, physical 0, physical 0] id c =
      term ((s.erase (physical w)).erase (physical h+16)) [physical w+(physical h+16)-1+32] id c := by
    apply termEq
    rw [m]
    have e : physical h + physical w + 31 + 16 = physical w+(physical h+16)-1+32 := by omega
    rw [e, zeroCode]
    change (([_] ++ [0,0]).filter (· != 0)).Perm ([_].filter (· != 0))
    simp [List.filter_append]
  have cut1 (c : Int) :
      term (r.map physical) [physical h+16, physical (w+15), physical 0] id c =
      term ((s.erase (physical w)).erase (physical h+16)) [physical w-1+32,physical h+16] id c := by
    apply termEq
    rw [v, room, zeroCode]
    change (([_,_] ++ [0]).filter (· != 0)).Perm _
    simpa [List.filter_append] using
      (List.Perm.swap (physical w+31) (physical h+16) []).filter (· != 0)
  have cut2 (c : Int) :
      term (r.map physical) [physical (h+16)+16, physical (w-1), physical 0] id c =
      term ((s.erase (physical w)).erase (physical h+16)) [physical w-1,physical h+16+32] id c := by
    apply termEq
    rw [hv,p,zeroCode]
    have e : physical h+32+16 = physical h+16+32 := by omega
    rw [e]
    change (([_,_] ++ [0]).filter (· != 0)).Perm _
    rw [filter_append_zero]
    exact (List.Perm.swap (physical w-1) (physical h+16+32) []).filter (· != 0)
  have cut3 (c : Int) :
      term (r.map physical) [physical (w+15)+16, physical h, physical 0] id c =
      term ((s.erase (physical w)).erase (physical h+16))
        [physical w-1+32+16,physical h+16-16] id c := by
    apply termEq
    rw [v, room, Nat.add_sub_cancel, zeroCode]
    change (([_,_] ++ [0]).filter (· != 0)).Perm _
    rw [filter_append_zero]
  have cut4 (c : Int) :
      term (r.map physical) [physical 16+16, physical (w-1), physical h] id c =
      term ((s.erase (physical w)).erase (physical h+16)) [physical w-1,physical h+16-16,32+16] id c := by
    apply termEq
    rw [p,Nat.add_sub_cancel]
    change ([48,physical w-1,physical h].filter (· != 0)).Perm
      ([physical w-1,physical h,48].filter (· != 0))
    exact (List.perm_middle (a := 48) (l₁ := [physical w-1,physical h])
      (l₂ := [])).symm.filter (· != 0)
  simp only [wireTerms]
  rw [addTerm_symbolic n 16 (w-1) h r _ _ positive (by decide) hp hh fits (.inl len),
    addTerm_symbolic n (w+15) h 0 r _ _ positive hn hh (by decide) fits (.inl len),
    addTerm_symbolic n (h+16) (w-1) 0 r _ _ positive ht hp (by decide) fits (.inl len),
    addTerm_symbolic n h (w+15) 0 r _ _ positive hh hn (by decide) fits (.inl len),
    addTerm_symbolic n (h+w+15) 0 0 r _ _ positive hm (by decide) (by decide) fits (.inl len)]
  have remove : (((physical h+16) != 0) && (physical w != (physical h+16))) = true := by
    simp [hubNz,diff]
  simp only [cut0, cut1, cut2, cut3, cut4, spokeTerms, beq_iff_eq, if_neg nz, if_neg early,
    if_neg hubNz, if_neg diff.symm, remove, if_true, stateDot_append, low_land, physical_old,
    if_neg (show low w ≠ 0 by omega), Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_ofNat]
  have identity : (fun x : Nat => x) = id := rfl
  simp only [identity]
  ring

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def hubTerms (h : Nat) (r : List Nat) : Terms :=
  let u := Nat.land h 15
  if u == 0 then [] else
    addTerm 16 (h-1) 0 (byteWord r) (2*Int.ofNat u)
      [((h+15)+256*byteWord r, 5*Int.ofNat u)]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem hubTerms_symbolic (n h : Nat) (r : List Nat) (s : State) (f : State → Int)
    (j : Fin 14) (early : j.val ≠ 13) (positive : n ≠ 0)
    (size : wires h ≤ 14) (fit : ValidBytes r) (len : r.length ≤ 6)
    (input : s.Perm ((physical h+16) :: r.map physical)) :
    dot (hubTerms h r) (fun k => f (view n k)) =
      stateDot (spokeTerms j s (physical h+16) (physical h+16)) f := by
  let H := physical h+16
  have rest : (s.erase H).Perm (r.map physical) := by simpa [H] using input.erase H
  have hubNz : H ≠ 0 := by dsimp [H]; omega
  have code : MoharBridge.digit H 1 = low h := physical_hub_old h
  by_cases idle : low h = 0
  · change _ = stateDot (spokeTerms j s H H) f
    simp only [hubTerms, low_land, idle, spokeTerms, code, dot, stateDot, beq_self_eq_true,
      if_true, List.map_nil, List.sum_nil]
  have active : 0 < low h := Nat.pos_of_ne_zero idle
  have size0 : wires 0 + wires h ≤ 14 := by simpa [wires, low, high] using size
  have ⟨_,hh,_,hn,_,hp⟩ := compact_cases_fit 0 h active size0
  have newHubNz : h+15 ≠ 0 := by omega
  have single :
      addTerm (h+15) 0 0 (byteWord r) (5*Int.ofNat (low h)) [] =
      [((h+15)+256*byteWord r, 5*Int.ofNat (low h))] := by
    simp [addTerm, ordinary, newHubNz, put]
  simp only [hubTerms, low_land, beq_iff_eq, if_neg idle, ← single]
  rw [addTerm_symbolic n 16 (h-1) 0 r _ _ positive (by decide) hp (by decide) fit
      (.inr ⟨len,.inr rfl⟩),
    addTerm_symbolic n (h+15) 0 0 r _ _ positive hn (by decide) (by decide) fit
      (.inr ⟨len,.inr rfl⟩)]
  have cut0 (c : Int) :
      term (r.map physical) [physical (h+15)+16, physical 0, physical 0] id c =
      term (s.erase H) [H-1+32] id c := by
    have e : physical (h+15)+16 = H-1+32 := by
      rw [physical_visit h active]
      dsimp [H] <;> omega
    apply term_same rest.symm
    rw [e, show physical 0 = 0 by decide]
    change (([_] ++ [0,0]).filter (· != 0)).Perm ([_].filter (· != 0))
    simp [List.filter_append]
  have cut1 (c : Int) :
      term (r.map physical) [physical 16+16, physical (h-1), physical 0] id c =
      term (s.erase H) [H-1-16,32+16] id c := by
    apply term_same rest.symm
    have eq : H-1-16 = physical h-1 := by dsimp [H]; omega
    rw [eq,physical_prev h active, show physical 0 = 0 by decide]
    change (([48,physical h-1] ++ [0]).filter (· != 0)).Perm _
    rw [filter_append_zero]
    exact (List.Perm.swap (physical h-1) 48 []).filter (· != 0)
  change _ = stateDot (spokeTerms j s H H) f
  simp only [cut0, cut1, dot, List.map_nil, List.sum_nil, add_zero, spokeTerms, code, beq_iff_eq,
    if_neg idle, if_neg early, if_neg hubNz, if_pos rfl, bne_self_eq_false, Bool.and_false,
    Bool.false_eq_true, if_false, if_true, stateDot_append, Int.ofNat_eq_natCast]
  have identity : (fun x : Nat => x) = id := rfl
  simp only [identity]
  ring

end SwitchTransfer.Fast
namespace SwitchTransfer.Fast

open MoharBridge

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem wireScan_symbolic (n h : Nat) (done xs : List Nat) (s : State) (f : State → Int)
    (j : Fin 14) (early : j.val ≠ 13) (positive : n ≠ 0)
    (fit : ValidBytes (done ++ xs)) (len : (done ++ xs).length ≤ 6)
    (width : wires h + ((done ++ xs).map wires).sum ≤ 14)
    (state : s.Perm ((physical h+16) :: (done ++ xs).map physical)) (tail : Terms) :
    dot (wireScan h done xs tail) (fun k => f (view n k)) =
      (xs.map fun w => stateDot (spokeTerms j s (physical h+16) (physical w)) f).sum +
        dot tail (fun k => f (view n k)) := by
  induction xs generalizing done tail with
  | nil => simp [wireScan]
  | cons w xs ih =>
    let H := physical h+16
    let z := stateDot (spokeTerms j s H (physical w)) f
    let rest := done ++ xs
    have partition : ((done ++ [w]) ++ xs) = done ++ w::xs := by simp
    have rs : ValidBytes rest := by
      intro x hx
      apply fit x
      rcases List.mem_append.mp hx with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (.tail _ h)
    have rlen : rest.length ≤ 5 := by
      simp only [rest,List.length_append,List.length_cons] at len ⊢
      omega
    have wide : wires h + wires w ≤ 14 := by
      simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons] at width
      omega
    have first : s.Perm (physical w :: H :: rest.map physical) := by
      have p : (done ++ w::xs).Perm (w :: rest) := List.perm_middle
      exact state.trans (((p.map physical).cons H).trans (List.Perm.swap _ _ _))
    let mid := if Nat.land w 15 == 0 then tail else wireTerms w h (byteWord rest) tail
    have step : dot mid (fun k => f (view n k)) = z + dot tail (fun k => f (view n k)) := by
      by_cases idle : low w = 0
      · simp only [mid, low_land, idle, z, spokeTerms, physical_old, stateDot, beq_self_eq_true,
          if_true, List.map_nil, List.sum_nil, zero_add]
      · simpa only [mid,low_land,beq_iff_eq,if_neg idle,z,H] using
          wireTerms_symbolic n h w rest s f j early positive (Nat.pos_of_ne_zero idle)
            wide rs rlen first tail
    change dot (wireScan h (done ++ [w]) xs mid) (fun k => f (view n k)) = _
    rw [ih (done ++ [w]) (by simpa only [partition] using fit)
      (by simpa only [partition] using len) (by simpa only [partition] using width)
      (by simpa only [partition] using state) mid, step]
    simp only [List.map_cons, List.sum_cons, z, H]
    ring

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem hub_find (h : Nat) (xs s : State) (shape : s.Perm ((physical h+16) :: xs.map physical)) :
    (s.find? (fun x => MoharBridge.digit x 16 != 0)).getD 0 = physical h+16 := by
  cases e : s.find? (fun x => MoharBridge.digit x 16 != 0) with
  | none =>
    have test := List.find?_eq_none.mp e (physical h+16) (shape.mem_iff.mpr List.mem_cons_self)
    simp [physical_hub_digit] at test
  | some x =>
    have yes := List.find?_some e
    rcases List.mem_cons.mp (shape.mem_iff.mp (List.mem_of_find?_eq_some e)) with rfl | hx
    · rfl
    · obtain ⟨w,_,rfl⟩ := List.mem_map.mp hx
      simp [physical_no_hub] at yes

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem terms_symbolic (n h : Nat) (xs : List Nat) (f : State → Int)
    (j : Fin 14) (early : j.val ≠ 13) (old : n ≠ 0) (next : m ≠ 0) (small : h < 256)
    (fit : ValidBytes xs) (len : xs.length ≤ 6) (width : wires h + (xs.map wires).sum ≤ 14) :
    dot (terms (h+256*byteWord xs)) (fun k => f (view m k)) =
      phase 11 2 j f (view n (h+256*byteWord xs)) := by
  let key := h+256*byteWord xs
  let s := view n key
  let H := physical h+16
  have el : s = sortBlocks (H :: xs.map physical) :=
    view_open n h xs old small fit (by omega)
  have shape : s.Perm (H :: xs.map physical) := by
    rw [el]
    exact sortBlocks_perm _
  have hub := hub_find h xs s shape
  have expand : terms key = wireScan h [] xs (hubTerms h xs) := by
    unfold terms
    have lowByte : Nat.land key 255 = h := byteWord_low h xs small
    have highWord : Nat.shiftRight key 8 = byteWord xs := byteWord_high h xs small
    rw [lowByte, highWord]
    exact allWireTerms_byteWord h 8 [] xs _ (by omega) fit
  change dot (terms key) (fun k => f (view m k)) = phase 11 2 j f s
  rw [expand]
  rw [wireScan_symbolic m h [] xs s f j early next (by simpa using fit)
    (by simpa using len) (by simpa using width) (by simpa using shape)]
  rw [hubTerms_symbolic m h xs s f j early next (by omega) fit len shape]
  rw [← stateRow_correct, stateRow, hub, stateDot_flatMap]
  have hsum := (shape.map (fun w => stateDot (spokeTerms j s H w) f)).sum_eq
  simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def] at hsum
  rw [hsum]
  ring

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def shapeCheck (k : Nat) : Bool :=
  let h := k &&& 255
  let xs := unbytes 7 (k >>> 8)
  (h+256*byteWord xs == k) && xs.length ≤ 6 &&
    (xs.all (fun w => 0 < w && w < 256)) &&
    wires h + (xs.map wires).sum ≤ 14

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem shapeCheck_sound (n k : Nat) (nLo : 1 < n) (nHi : n ≤ 14)
    (checked : shapeCheck k = true) (f : State → Int) :
    dot (terms k) (fun j => f (view (n-1) j)) = phase 11 2 (phaseIndex n) f (view n k) := by
  have extract := checked
  simp only [shapeCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at extract
  rcases extract with ⟨⟨⟨size,len⟩,fit⟩, width⟩
  let h := k &&& 255
  let xs := unbytes 7 (k >>> 8)
  have small : h < 256 := Nat.and_lt_two_pow k (by decide : (255 : Nat) < 2^8)
  have early : (phaseIndex n).val ≠ 13 := by
    change (14-n)%14 ≠ 13
    omega
  change h+256*byteWord xs = k at size
  rw [← size]
  exact terms_symbolic n h xs f _ early (by omega) (by omega) small fit len width

end SwitchTransfer.Fast
namespace SwitchTransfer.Fast
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem unpackPacked (dec : Nat → Int → List Int) (h : Int) (hp : 0<h)
    (nil : ∀ z, dec 0 z = []) (cons : ∀ n z, dec (n+1) z =
      ((z+h)%(2*h)-h) :: dec n ((z+h)/(2*h))) (n : Nat) (f : Nat → Int)
    (bound : ∀ j<n, |f j|<h) :
    dec n (pack (2*h) f n) = (List.range n).reverse.map f := by
  induction n with
  | zero => simp [nil]
  | succ n ih =>
    have b := abs_lt.mp (bound n (by omega))
    let r := pack (2*h) f n
    have eq : pack (2*h) f (n+1)+h = (f n+h)+(2*h)*r := by simp only [pack,r]; ring
    have h0 : 0 ≤ f n+h := by omega
    have h1 : f n+h < 2*h := by omega
    have hn : 2*h ≠ 0 := by omega
    rw [cons,eq,Int.add_mul_emod_self_left,Int.emod_eq_of_lt h0 h1,
        Int.add_mul_ediv_left _ _ hn,Int.ediv_eq_zero_of_lt h0 h1]
    simp only [add_sub_cancel_right,zero_add,r,ih (fun j hj => bound j (by omega)),
      List.range_succ,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.singleton_append,List.map_cons]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def boundary : List Nat := eval% Id.run do
  let keys := (domain 14 0).toArray
  return (List.range 101).map fun i => keys[(0x63c972ee0bd8b0df952e7ccab426d9ad4e8ceb76ac57a9495ac5eb5ab05cf5b32630df386ece3c480fddb969264468b0a0bc74347101e4c8972848e182a84e992c9511e34a13233e6d5294e91001040c2050c1c409142c600 >>> (7*i)) &&& 127]!
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def scalarUnit (j k : Nat) : Int := if k = 16*boundary[100-j]?.getD 0 then 1 else 0
-- Direct Nat operations for the concrete row checker. The mathematical
-- recurrence keeps the original definitions and uses the identity below.
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem beq_nat (a b : Nat) : Nat.beq a b = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.beq_eq, beq_iff_eq]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private def insertByte : Nat → Nat → Nat → Nat
  | 0, a, p => Nat.add a (Nat.mul 256 p)
  | f+1, a, p =>
    bif Nat.beq p 0 then a else
    let b := Nat.land p 255
    bif Nat.ble a b then Nat.add a (Nat.mul 256 p)
    else Nat.add b (Nat.mul 256 (insertByte f a (Nat.shiftRight p 8)))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem insertByte_eq (f a p : Nat) : insertByte f a p = ins f a p := by
  induction f generalizing p with
  | zero => rfl
  | succ f ih => simp only [insertByte, ins, cond_eq_ite,beq_nat, ih] <;> rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private def putByte (a p : Nat) := bif Nat.beq a 0 then p else insertByte 8 a p
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem putByte_eq (a p : Nat) : putByte a p = put a p := by
  simp only [putByte,put,cond_eq_ite,beq_nat,insertByte_eq] <;> rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private def keepByte (a : Nat) := !(Nat.beq a 1) && !(Nat.beq a 16)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private def pushTerm (h a b rest : Nat) (c : Int) (ts : Terms) : Terms :=
  bif !(Nat.beq h 0) && keepByte a && keepByte b then
    (Nat.add h (Nat.mul 256 (putByte a (putByte b rest))), c) :: ts
  else ts

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem pushTerm_eq (h a b r : Nat) (c : Int) (ts : Terms) :
    pushTerm h a b r c ts = addTerm h a b r c ts := by
  simp only [pushTerm,addTerm,cond_eq_ite,beq_nat,putByte_eq,keepByte,ordinary] <;> rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private def pushWire (w h rest : Nat) (ts : Terms) : Terms :=
  let c := Int.ofNat (Nat.mul 2 (Nat.land w 15))
  let n := Int.neg c
  let a := Nat.add w 15
  let b := Nat.sub w 1
  let ts := pushTerm (Nat.add h a) 0 0 rest c ts
  let ts := pushTerm h a 0 rest n ts
  let ts := pushTerm (Nat.add h 16) b 0 rest n ts
  let ts := pushTerm a h 0 rest n ts
  pushTerm 16 b h rest c ts

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem pushWire_eq (w h r : Nat) (ts : Terms) : pushWire w h r ts = wireTerms w h r ts := by
  simp only [pushWire,wireTerms,pushTerm_eq,Nat.add_assoc] <;> rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private def pushWires (h : Nat) : Nat → Nat → Nat → Nat → Terms → Terms
  | 0, _, _, _, ts => ts
  | f+1, low, stride, high, ts =>
    bif Nat.beq high 0 then ts else
    let w := Nat.land high 255
    let tail := Nat.shiftRight high 8
    let ts := bif Nat.beq (Nat.land w 15) 0 then ts else
      pushWire w h (Nat.add low (Nat.mul stride tail)) ts
    pushWires h f (Nat.add low (Nat.mul stride w)) (Nat.mul stride 256) tail ts

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem pushWires_eq (h f lo stride hi : Nat) (ts : Terms) :
    pushWires h f lo stride hi ts = allWireTerms h f lo stride hi ts := by
  induction f generalizing lo stride hi ts with
  | zero => rfl
  | succ f ih => simp only [pushWires,allWireTerms,cond_eq_ite,beq_nat,ih,pushWire_eq] <;> rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private def checkTerms (key : Nat) : Terms :=
  let h := Nat.land key 255
  let p := Nat.shiftRight key 8
  let u := Nat.land h 15
  let ts := bif Nat.beq u 0 then [] else
    pushTerm 16 (Nat.sub h 1) 0 p (Int.ofNat (Nat.mul 2 u))
      [(Nat.add (Nat.add h 15) (Nat.mul 256 p), Int.ofNat (Nat.mul 5 u))]
  pushWires h 8 0 1 p ts

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem checkTerms_eq (k : Nat) : checkTerms k = terms k := by
  simp only [checkTerms,terms,cond_eq_ite,beq_nat,pushWires_eq,pushTerm_eq] <;> rfl

-- Each row cites the already checked theorems for its immediate successors.
-- The elaborator proposes literals. The two Boolean equalities below check
-- the full transition list, its signed sum, and the bound in the kernel.
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def gain : Nat → Nat
  | 0 => 1
  | d+1 => (10*(d+1))*gain d

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def Known (d k : Nat) (z : Int) : Prop :=
  z = pack (2^84) (fun j => runSpokes d (scalarUnit j) k) 101 ∧
  ∀ j < 101, |runSpokes d (scalarUnit j) k| ≤ (gain d : Int)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem pack_ext (b : Int) (f g : Nat → Int) (n : Nat)
    (h : ∀ j<n, f j = g j) : pack b f n = pack b g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pack,h n (by omega),ih (fun j hj => h j (by omega))]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem keyDistinct : boundary.Nodup := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem keyLength : boundary.length = 101 := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem seedKnown (i k : Nat) (z : Int) (atKey : boundary[i]? = some k)
    (eq : (z == pack (2^84) (fun j => if i=100-j then 1 else 0) 101) = true) :
    Known 0 (16*k) z := by
  refine ⟨(beq_iff_eq.mp eq).trans (pack_ext _ _ _ _ ?_), ?_⟩
  · intro j hj
    obtain ⟨hi,hk⟩ := List.getElem?_eq_some_iff.mp atKey
    have hj' : 100-j < boundary.length := by rw [keyLength]; omega
    simp only [runSpokes,scalarUnit,List.getElem?_eq_getElem hj',Option.getD_some,← hk]
    have iff := List.getElem_inj (i:=i) (j:=100-j) (h₀:=hi) (h₁:=hj') keyDistinct
    by_cases e : i=100-j
    · simp [e]
    · have ne : boundary[i] ≠ boundary[100-j] := fun h => e (iff.mp h)
      simp [e,ne]
  · intro j _
    change |scalarUnit j (16*k)| ≤ (1 : Int)
    unfold scalarUnit
    split <;> decide

structure Layout where
  buckets : Nat
  slots : Nat
  shifts : Nat
  shiftMask : Nat
  shiftBits : Nat

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def Layout.addr (h : Layout) (k : Nat) : Nat :=
  let off := Nat.mul (Nat.mod k h.buckets) h.shiftBits
  let d := Nat.land (Nat.shiftRight h.shifts off) h.shiftMask
  Nat.mod (Nat.add k d) h.slots

structure Page where
  tags : Nat
  numbers : Nat
  deriving Lean.ToExpr, Inhabited

inductive Pages where
  | leaf (x : Page)
  | node (pivot : Nat) (l r : Pages)
  deriving Lean.ToExpr, Inhabited

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def Pages.page : Pages → Nat → Page
  | .leaf x,_ => x
  | .node p l r,i => if Nat.blt i p then l.page i else r.page i

structure Format where
  bits : Nat
  mask : Nat
  bias : Nat
  pageBits : Nat
  pageMask : Nat
  pageSize : Nat
  deriving Lean.ToExpr

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def fmt (bits pageBits : Nat) : Format :=
  ⟨bits,2^bits-1,2^(bits-1),pageBits,2^pageBits-1,2^pageBits⟩

structure Store where
  h : Layout
  f : Format
  data : Pages

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def Store.p (s : Store) (i : Nat) := s.data.page (Nat.shiftRight i s.f.pageBits)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def Store.tag (s : Store) (i : Nat) : Nat :=
  Nat.land (Nat.shiftRight (s.p i).tags (Nat.shiftLeft (Nat.land i s.f.pageMask) 6)) 18446744073709551615
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def Store.number (s : Store) (i : Nat) : Int :=
  let off := Nat.mul (Nat.land i s.f.pageMask) s.f.bits
  let n := Nat.land (Nat.shiftRight (s.p i).numbers off) s.f.mask
  Int.sub (Int.ofNat n) (Int.ofNat s.f.bias)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def Store.get (s : Store) (k : Nat) : Option Int :=
  let i := s.h.addr k
  if Nat.beq (s.tag i) k then some (s.number i) else none

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def fold (s : Store) : Terms → Int → Option Int
  | [],a => some a
  | (k,c)::tl,a => match s.get k with
    | none => none
    | some v => fold s tl (Int.add a (Int.mul c v))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def makePage (f : Format) (a : Array (Nat × Int)) (i : Nat) : Page := Id.run do
  let mut tags := 0
  let mut nums := 0
  for j in [:f.pageSize] do
    let (key,v) := a[i*f.pageSize+j]?.getD (0,0)
    tags := tags ||| (key <<< (64*j))
    nums := nums ||| ((v+Int.ofNat f.bias).toNat <<< (f.bits*j))
  return ⟨tags,nums⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def mkData (f : Format) (a : Array (Nat × Int)) : Nat → Nat → Nat → Pages
  | 0,i,_ => .leaf (makePage f a i)
  | d+1,i,n => if n≤1 then .leaf (makePage f a i) else
    let m := n/2
    .node (i+m) (mkData f a d i m) (mkData f a d (i+m) (n-m))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def render (h : Layout) (f : Format) (xs : List (Nat × Int)) : Pages := Id.run do
  let mut a := Array.replicate h.slots (0,0)
  for (k,v) in xs do a := a.set! (h.addr k) (k,v)
  let n := (h.slots+f.pageSize-1)/f.pageSize
  return mkData f a (n.log2+1) 0 n

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def checked (s : Store) (pred : Nat → Int → Bool) (i : Nat) :=
  Nat.beq (s.tag i) 0 || pred (s.tag i) (s.number i)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem getSound (s : Store) (pr : Nat → Int → Bool) (h : SwitchGraph.checkN (checked s pr) 0 s.h.slots = true)
    (pos : 0 < s.h.slots) {k v} (hk : k ≠ 0) (he : s.get k = some v) : pr k v = true := by
  have bound : s.h.addr k < s.h.slots := Nat.mod_lt _ pos
  have hc := SwitchGraph.checkN_sound _ _ _ h _ bound
  simp only [Nat.zero_add] at hc
  simp only [Store.get] at he
  split at he
  next eq =>
    have e := Nat.eq_of_beq_eq_true eq
    have val := Option.some.inj he
    simpa [checked,e,hk,val] using hc
  next => contradiction

open MoharBridge

/- The same lookup certifies the packed basis values and the symbolic transition. -/
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def Matches (d k : Nat) : Prop :=
  ∀ f g, Anchor boundary f g → suffix d f (view d k) = runSpokes d g k

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def Certified (d : Nat) (t : Store) : Prop :=
  ∀ k z, k ≠ 0 → t.get k = some z → Known d k z ∧ Matches d k

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def seedTest (k : Nat) (z : Int) : Bool :=
  let a := Nat.div k 16
  let i := boundary.idxOf a
  Nat.beq k (Nat.mul 16 a) && (boundary[i]? == some a) &&
    (view 0 k == view 14 a) &&
    (z == pack (2^84) (fun j => if i=100-j then 1 else 0) 101)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem seedCertified (t : Store) (pos : 0 < t.h.slots)
    (allRows : SwitchGraph.checkN (checked t seedTest) 0 t.h.slots = true) : Certified 0 t := by
  intro k z nz hk
  have ok := getSound t _ allRows pos nz hk
  simp only [seedTest,Bool.and_eq_true,Nat.beq_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨key,atKey⟩,state⟩,word⟩ := ok
  change k = 16 * (k / 16) at key
  constructor
  · have h := seedKnown _ _ _ atKey (beq_iff_eq.mpr word)
    exact Eq.mp (congrArg (fun a => Known 0 a z) key.symm) h
  · intro f g agree
    change f (view 0 k) = g k
    rw [state]
    exact (agree _ (List.mem_of_getElem? atKey)).trans (congrArg g key.symm)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def inspect (t : Store) (z : Int) (limit : Nat) : Terms → Int → Nat → Bool
  | [], a, m => (a == z) && Nat.ble m limit
  | (k,c)::es, a, m =>
    bif Nat.beq k 0 then false else match t.get k with
    | none => false
    | some w => inspect t z limit es (Int.add a (Int.mul c w)) (Nat.add m c.natAbs)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem inspect_sound {d : Nat} (t : Store) (prior : Certified d t) (z : Int) (limit : Nat)
    (es : Terms) (a : Int) (m : Nat) (ok : inspect t z limit es a m = true) :
    a + dot es (fun k => pack (2^84) (fun j => runSpokes d (scalarUnit j) k) 101) = z ∧
    m + mag es ≤ limit ∧
    ∀ e ∈ es, Matches d e.1 ∧ ∀ j < 101, |runSpokes d (scalarUnit j) e.1| ≤ (gain d : Int) := by
  induction es generalizing a m with
  | nil => simpa [inspect,dot,mag,Nat.ble_eq] using ok
  | cons e es ih =>
    obtain ⟨k,c⟩ := e
    by_cases nz : k = 0
    · simp [inspect,nz] at ok
    have flag : Nat.beq k 0 = false := Bool.eq_false_iff.mpr (fun h => nz (Nat.eq_of_beq_eq_true h))
    cases hv : t.get k with
    | none => simp [inspect,hv,flag] at ok
    | some w =>
      simp only [inspect,flag,cond_false,hv] at ok
      obtain ⟨val,budget,mem⟩ := ih _ _ ok
      obtain ⟨⟨word,bound⟩,align⟩ := prior k w nz hv
      refine ⟨?_,?_,?_⟩
      · simpa only [dot,List.map_cons,List.sum_cons,Int.add_def,Int.mul_def,word,add_assoc] using val
      · change (m+c.natAbs) + mag es ≤ limit at budget
        simpa only [mag,List.map_cons,List.sum_cons,Nat.add_assoc] using budget
      · intro e he
        rcases List.mem_cons.mp he with rfl|h
        · exact ⟨align,bound⟩
        · exact mem e h

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def geometry (d k : Nat) : Bool := bif Nat.beq d 0 then alignment 1 k else shapeCheck k

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem geometry_sound (d k : Nat) (hi : d+1 ≤ 14) (ok : geometry d k = true) (f : State → Int) :
    dot (terms k) (fun j => f (view d j)) = phase 11 2 (phaseIndex (d+1)) f (view (d+1) k) := by
  cases d with
  | zero =>
    change alignment 1 k = true at ok
    have perm := List.isPerm_iff.mp ok
    rw [← fastStateRow_correct]
    simpa only [dot,stateDot,translated,List.map_map,Function.comp_def] using
      (perm.map (fun e => e.2 * f e.1)).sum_eq
  | succ n => exact shapeCheck_sound _ k (by omega) hi ok f

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def laneTest (d : Nat) (t : Store) (k : Nat) (z : Int) : Bool :=
  geometry d k && inspect t z (Nat.mul 10 (Nat.succ d)) (checkTerms k) 0 0

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem nextCertified (d : Nat) (t u : Store) (prior : Certified d t) (hi : d+1 ≤ 14)
    (pos : 0 < u.h.slots)
    (allRows : SwitchGraph.checkN (checked u (laneTest d t)) 0 u.h.slots = true) : Certified (d+1) u := by
  intro k z nz hk
  have ok := getSound u _ allRows pos nz hk
  simp only [laneTest,Bool.and_eq_true,checkTerms_eq] at ok
  obtain ⟨sum,budget,members⟩ := inspect_sound t prior z _ _ _ _ ok.2
  simp only [zero_add] at sum budget
  constructor
  · constructor
    · exact sum.symm.trans (dotPack ..)
    · intro j hj
      apply (dotBound (terms k) _ (gain d) (fun e he => (members e he).2 j hj)).trans
      exact_mod_cast Nat.mul_le_mul_right (gain d) budget
  · intro f g agree
    change phase 11 2 (phaseIndex (d+1)) (suffix d f) (view (d+1) k) = dot (terms k) (runSpokes d g)
    rw [← geometry_sound d k hi ok.1]
    apply congrArg List.sum
    apply List.map_congr_left
    intro e he
    exact congrArg (e.2 * ·) ((members e he).1 f g agree)


def format : Format := eval% fmt 8568 2
def layout0 : Layout := ⟨37,137,0x2a50130050030010051481031000001c0041000343047084046010,63,6⟩
def layout1 : Layout := ⟨101,389,0x433c000418004100030a0ca0032c1103000a418820400000001c01c42c024490004170100300304200b0000020047413931060422880c1280042000181000882000283000341045003005,63,6⟩
def layout2 : Layout := ⟨229,829,0x8045042e880c20041c22453000021976404853c20d908b0c30810882000861031c209a7050c10c000514070144b14d1043c009b1980c404004058200204d05800008204f08900300210e1000661030031010c35c00000070002803440890c005c1c50002810c82810000441c200d0040420010820c20410011010d600218018004204004c0070002010800813405c20410000000000000000402810c618008418009800600610100200f450,63,6⟩
def layout3 : Layout := ⟨359,1399,0x62cc24329600800f2060d72c86850017440821457012c018018504204e08a00404a00e45238f8021432850542cf7860041403382104c610f0200130c11035010c005b35010714c1c41c34c00470800421836800020030070000400830000820011c300c1400000950011800cf0040030803000800470570404070081c01804562833482480422c00802430460001c12014001c220004a08300018710001020000100608018014009d04604c0021811c61c80070471450c54c12810010400431040863801c204100300e0060022072400c02400000860410020800002462441431430000480410c40c11802920000050820001c01c00050822c7000200040004381380280008040024003004042,63,6⟩
def layout4 : Layout := ⟨541,2053,0x20052812812410c02290c00810020003061803801e274111b0a650a10100940031001000304609018a0097c53424415062d42c514408d2453864c40004c93023851530510825465502835051004052890c044800a14410c06e0420001c710f40021938150414204508525000a00220325304a00d4c020000f0810020112410990024480510461038020030880011441c254000010105624418144044104021400204124e1031012c028b04008c08044144104c0d01c218630a2400401cd0960404063410c10cd0001cc1c200048304d08a00b0095471034c20011801810403006c038a0081000012494000420450470000823800011011021c40003410c00401441821490402c20c83481000460940c00490820010020005810430c824004000300a3c82800031020470d41510040452070001450c20000080400450460960c92071c90440523051001440ca0840002400001c00000091012c00031800c300010a0474c934018004034100500108608100220100d0411c408708400010600f0051c01020460000071040c600004308614b1c1082102,63,6⟩
def layout5 : Layout := ⟨677,2633,0x7080873d001810502041822e5168002309132c002822208b02046000c143c00200200041c093010830a1306a4000060050000004801204b8226181840c1439400002820000209aa0c50c361cb8006001810c6000b521d8ac002800006b00091608000000080b0080b0100203010c141af0040080063470f0000113000400b0e000010e6028014040810e100010800013180c480041c000001c1002a28c800c001001a0041200281910600081020c101000000d030db00082850b1040083000c11b060438010000800a080006a140840200282080c182642828018081072c0412300001830000203042138208181800c00882001c28302042800400b82180008b224c4880a00481120c10c1c1c0812a0c50200542012400ba0380440b08200011e0828f0450e82041c18300005870024e87382400800001000e086860c34000280008006000800200000140000300001010a28280000c38724140040000115060158a106448104000000888004043c1000a00082001028012000000000402020410504342060204180001840012086032e2c00204300030018001041c1810000305022c0000018b08080c00b002048d10040060400302023c00002141803c5020102108001c0030c000408406200800c38282140c004061c30b1400000000428306180010214489040820b0004100020000104203080a1808b000c10104001020230000021c2830200103000400008000033200000000000104000841008000000c4000004003001408204201810600503001c20902180000000304000c482001840b1858380000008116002000e00005,127,7⟩
def layout6 : Layout := ⟨797,3061,0x10880100cb811a18580080420e1804102021c291003410a002c0002e040030804020ae207030e14d2a000018028040010c006810020510000028504001870ebd08b04000000e11084061400c1c052030624408103cc860c1420000045011204586021160e120c0150408000040c403006c1010a10317000000c000c38d0c04297003c3000e946871000f801400381022408e10248090809b8062380260014186423c59e0a0019c10140020e247071000006040400f300c513023c185022020b0680017000448a060020d1404704012c28c0c68888222c60004001001404803003c38a50001000e0808300003820a0c28c003c28d24445800034282002c7001c244830e784011860003020c2820a004030e302002838b020838180020028c060c0040208081022030200247000e6420612001802a0c002060418002041840a00680100418040000870400102140c38b08001820018b8e00082040c302090a002800418001020802902040060e043030018384141000b1464483040c40e34641122e1c0000000700208410802004040e0410504241063008201040c3824414007001808000006001e61002080c88600147050010c0e1a20011200c6072a2810000200950000008000030f0e180060610001160019002000052004000000518e00384880c0c401040c5890604a1402d4283041c0160038003020000702043060200105021008014041811a000820014186060c00002240011a041020a180003018781122c1031614a070204c0a0e0c00312004810054104060c10100184850a200000818001100408d042c1020c000840208388020401724080830008406020418c200020c120428002a40010c084800204103000010b002419106044810c202000434009001420102001020a0c3020204087040008b0824014000c5001808080041820000141800a18402000c203000008600081800028182,127,7⟩
def layout7 : Layout := ⟨823,3203,0x801270e027a14084130a00182081828502243082014f05081418000003930631d84040080136006801620f024e1c19518009841c48581561800506840801a08b860a0c08602040860e14505092830a0010002100861500003000c8400104000021608a8000002000c1800026040800414e020014181000000800f060e04001084210000041c087084c396240c6011a60711104c787181c0871201886080a00600000800e0000f54010800618501281c10154281031400009061c0070404484020420b3404a0f3200085000c081003458a0808605000c5030605519122880f14140170e00916024c18504226090210580221068d040040228040000608109183c4850a0018902083891cbc200340031b2c4c0110c54496000009904044220800000020401a00340000018400080018002042040a10582241800b0e00000000080000000802e14002000008032200070004012020408002080030e1470c045c001003420004200800008680082c2020a0400100040800274708083440002440000e04e004a00099021d682165c00b00141026e0c0070a140030c24006000c00000307810a200020000d032814383000c18000001030400102060400000042001e0008b16005024e180041004280000c100081461a00041001218300040000006000000000081100d208201040504040870e0040606003000a0400004180010008007060800200001820604000024c6800c045012400a08084040500140831c346820408009062c31f28280800604180000d004103c0800000004145408f120408514042000430080041008518000001a001810208182001c0030c1c70004003000000000000418008041810004000000411406100860004182020060600101800a00082040000e0008e82020c10100201800214000000000906040021814d09021c0810000201081408e06043800010106003000d00280180218901020808300043810010200060000104144030004106,127,7⟩
def layout8 : Layout := ⟨797,3061,0x1000000b02bc6010c0828a0214001002838d00500060270783162098014280030c24801402450b126838d0e2040b021099340183008a089040c0809e629c090000441f0018286227803402301800e10109009000b56285131c04c8100303a506001855e148001e0c2ae1100287041000206081000601700121c08718042001a380041601d82400c00e2c101000894001001c005000870a2000701400c28d000003308005000a2190c000808006002a84c382000c00600001c71f0a240150240280000428410042842e041820ea80060044580082c0000800987020000100000010c000022024209002818008182002a00100080800200381072c301022c708800e0c4801218005081c1841a040210a7c6092634190005411b0600283027838000503000614295104c0030c003040a000830a0c0060e0078300201000e0878000002803204310021000418083000a0438210000070e2400d0e702040404400060c000004cd8c4a0c1050014b961204308000000006041061c1800c0e182810000080000400d140048842081820064001000c5001800206008818f040c405060000d0e0008d0e10200180010608049851a100800684082046cb820a0010904003020a207020a04380020c101020c0822c383050c00009003c1080c081010c100040e140832e08980040c380083498108c43010408182000088402005010c44780060421d001090512000070a0878c0000107040000100382800c18102001000100042021e0c08404100000608580020001302007080a0020e0a1c280080c00638081970604b180e109070e0048c0008281001850300100020238807001c0810004380000048f04180010818000440050510080001e0c18c0a58180005c1800014115060c584020c0031c20001000c4000c00007022070302009050c04083001470300042820408180040418a00000000404000000400d0228100,127,7⟩
def layout9 : Layout := ⟨677,2633,0xa060c18732457030410901040c0031e04e84341c2821e04581001440506101012e0888c02a8f051c145893804181122c2801a100060e10c82220458007100062c0809d0a1470116040830200c8200a050010300010014e00040448b0204006360c0802600000080410410ac3000204b140201300004000006201022c584000c0020812086810200c8208080820a200800e6850500000a10410082062880c1438104080088f1e00a062a44502000018316600010a54502000010b00280800e10102084c38402081801804201080c302000830008281031a001850004300000c08108100961e0c483220028a001408500142010a04800040478c161808e06081031220882020c00812cc1802238a830218281160c20202104190400000000c39f0a0c0890a10000000c6880c1c080002c083080030100041800014281020828108080001200b000c04106021400520201800000604141410402306810a00100202010c002421200102000600281000800006181840e14000380400a00001810e0c90300000830c14100044040016000000a0c0000604101062c68e02281001010200000808206091801200016020000006044802c0018504040000454080142008300040010e0098206284800010200020010206080891c0408a38042090e0020202000000400003000471a1c0020100140000a5400000400000600003020c280000000000002020238009100008700040830e0048126300040e0c0830600104100400702002001004100021001206005830a08088020000000041000004004080088100080010c3421402180810004000,127,7⟩
def layout10 : Layout := ⟨557,2053,0x1600081181070a00101038302100052618315040008004008030c104820024034060008f02005810010c912028307029c3881e3000b0204880000c1890a010150201688040c0010200106180258000080040e283822e000022a1008e12083014a24100101028510044080430005580050b1c00480080001f064c00916041800214f814a7400110084042a1c0370c280832a00209203800140001ca1804105025018202080844c34002040020a141c010040000402000800008012001010600245800a142000404c830218383160400a022951c02080100058603085008b3200080060008030001010800087120400a14090090c0c2050400084021860b1400600222448718000010c3058004003842c08e040000202087400500000020c00082069d1002404103000008600180000018103043c0000414582301080202002820024002101c8800c1810000089800a04484002048006002010204281000c48308340072c448801a101842e00307005400b1e0c00e040009902341830800381061828002184040e0c102002000002000020000183140800000000010608000020800002045801a008060808085021819024000000408104000400804000022800003000409304042022c00300020000100081001e080060024181000c2800a0000b00106000000301,127,7⟩
def layout11 : Layout := ⟨359,1399,0x3042130180088010706020c2111a0088608a0800068060c041c6070640200045c18d061088214000010c08203180c98d401c6841000002160138c0034606001ca0626040100004103107060d3890010025038b0c2c185060430008045800838106001010102682040a1c0871c3c4050c00009080870a180421600180080004b0404002093a1400114180010004084001410802102010c000010404283000018802100000200005060000806081810804102013400d0018202020819f040c48608080061c109060a2010002200000408088040c08000080002e10181026810d0e0408e0e300800200004020009208040010e00c800020280101400e02042021a001010419314000000200001860a04382020820302004820208003160808200241000e1c28200002810a040890400080060c00100003020408001,127,7⟩
def layout12 : Layout := ⟨223,829,0x408d07204209100a2c05051c300028004d0010c31010870400073d404414038e02514d10a1932470268d02c0080b8228710018c00200f0910464030000060c81840040401801000c40c524028000524000b1c25401c024408c0450020000400041024031423870ca00404028100008224100800028200104c3c81094403842080400001410001813400000803010000c00053461810830070d1054180183105040040004041043,63,6⟩
def layout13 : Layout := ⟨101,389,0xc5f814af0051431e808208408e04a1000830412052e000804b0020c00021ca00e0820000005411c02001c30c32400410010431400030400013c01c11020440000c01000c01000c000020b,63,6⟩
def layout14 : Layout := ⟨37,137,0x17094401800051400100211044112020084010044000c00,31,5⟩
def phaseEntries0 : List (Nat × Int) :=
  boundary.zipIdx.map fun (k,i) => (16*k,Int.ofNat (1 <<< (84*i)))
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def data0 : Pages := eval% render layout0 format phaseEntries0
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def store0 : Store := ⟨layout0,format,data0⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
noncomputable def slots0 := checked store0 seedTest
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checked0 : SwitchGraph.checkN slots0 0 137 = true := by
  refine SwitchGraph.chunks_tail slots0 32 4 9 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem certified0 : Certified 0 store0 := seedCertified _ (by decide) checked0
def phaseEntries1 : List (Nat × Int) :=
  (domain 1 13).map fun k => (k,(fold store0 (terms k) 0).getD 0)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def data1 : Pages := eval% render layout1 format phaseEntries1
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def store1 : Store := ⟨layout1,format,data1⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
noncomputable def slots1 := checked store1 (laneTest 0 store0)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checked1 : SwitchGraph.checkN slots1 0 389 = true := by
  refine SwitchGraph.chunks_tail slots1 32 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem certified1 : Certified 1 store1 := nextCertified 0 store0 store1 certified0 (by decide) (by decide) checked1
def phaseEntries2 : List (Nat × Int) :=
  (domain 2 12).map fun k => (k,(fold store1 (terms k) 0).getD 0)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def data2 : Pages := eval% render layout2 format phaseEntries2
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def store2 : Store := ⟨layout2,format,data2⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
noncomputable def slots2 := checked store2 (laneTest 1 store1)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checked2 : SwitchGraph.checkN slots2 0 829 = true := by
  refine SwitchGraph.chunks_tail slots2 32 25 29 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem certified2 : Certified 2 store2 := nextCertified 1 store1 store2 certified1 (by decide) (by decide) checked2
def phaseEntries3 : List (Nat × Int) :=
  (domain 3 11).map fun k => (k,(fold store2 (terms k) 0).getD 0)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def data3 : Pages := eval% render layout3 format phaseEntries3
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def store3 : Store := ⟨layout3,format,data3⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
noncomputable def slots3 := checked store3 (laneTest 2 store2)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checked3 : SwitchGraph.checkN slots3 0 1399 = true := by
  refine SwitchGraph.chunks_tail slots3 32 43 23 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem certified3 : Certified 3 store3 := nextCertified 2 store2 store3 certified2 (by decide) (by decide) checked3
def phaseEntries4 : List (Nat × Int) :=
  (domain 4 10).map fun k => (k,(fold store3 (terms k) 0).getD 0)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def data4 : Pages := eval% render layout4 format phaseEntries4
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def store4 : Store := ⟨layout4,format,data4⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
noncomputable def slots4 := checked store4 (laneTest 3 store3)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checked4 : SwitchGraph.checkN slots4 0 2053 = true := by
  refine SwitchGraph.chunks_tail slots4 32 64 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem certified4 : Certified 4 store4 := nextCertified 3 store3 store4 certified3 (by decide) (by decide) checked4
def phaseEntries5 : List (Nat × Int) :=
  (domain 5 9).map fun k => (k,(fold store4 (terms k) 0).getD 0)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def data5 : Pages := eval% render layout5 format phaseEntries5
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def store5 : Store := ⟨layout5,format,data5⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
noncomputable def slots5 := checked store5 (laneTest 4 store4)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checked5 : SwitchGraph.checkN slots5 0 2633 = true := by
  refine SwitchGraph.chunks_tail slots5 32 82 9 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem certified5 : Certified 5 store5 := nextCertified 4 store4 store5 certified4 (by decide) (by decide) checked5
def phaseEntries6 : List (Nat × Int) :=
  (domain 6 8).map fun k => (k,(fold store5 (terms k) 0).getD 0)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def data6 : Pages := eval% render layout6 format phaseEntries6
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def store6 : Store := ⟨layout6,format,data6⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
noncomputable def slots6 := checked store6 (laneTest 5 store5)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checked6 : SwitchGraph.checkN slots6 0 3061 = true := by
  refine SwitchGraph.chunks_tail slots6 32 95 21 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem certified6 : Certified 6 store6 := nextCertified 5 store5 store6 certified5 (by decide) (by decide) checked6
def phaseEntries7 : List (Nat × Int) :=
  (domain 7 7).map fun k => (k,(fold store6 (terms k) 0).getD 0)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def data7 : Pages := eval% render layout7 format phaseEntries7
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def store7 : Store := ⟨layout7,format,data7⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
noncomputable def slots7 := checked store7 (laneTest 6 store6)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checked7 : SwitchGraph.checkN slots7 0 3203 = true := by
  refine SwitchGraph.chunks_tail slots7 32 100 3 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem certified7 : Certified 7 store7 := nextCertified 6 store6 store7 certified6 (by decide) (by decide) checked7
def phaseEntries8 : List (Nat × Int) :=
  (domain 8 6).map fun k => (k,(fold store7 (terms k) 0).getD 0)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def data8 : Pages := eval% render layout8 format phaseEntries8
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def store8 : Store := ⟨layout8,format,data8⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
noncomputable def slots8 := checked store8 (laneTest 7 store7)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checked8 : SwitchGraph.checkN slots8 0 3061 = true := by
  refine SwitchGraph.chunks_tail slots8 32 95 21 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem certified8 : Certified 8 store8 := nextCertified 7 store7 store8 certified7 (by decide) (by decide) checked8
def phaseEntries9 : List (Nat × Int) :=
  (domain 9 5).map fun k => (k,(fold store8 (terms k) 0).getD 0)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def data9 : Pages := eval% render layout9 format phaseEntries9
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def store9 : Store := ⟨layout9,format,data9⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
noncomputable def slots9 := checked store9 (laneTest 8 store8)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checked9 : SwitchGraph.checkN slots9 0 2633 = true := by
  refine SwitchGraph.chunks_tail slots9 32 82 9 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem certified9 : Certified 9 store9 := nextCertified 8 store8 store9 certified8 (by decide) (by decide) checked9
def phaseEntries10 : List (Nat × Int) :=
  (domain 10 4).map fun k => (k,(fold store9 (terms k) 0).getD 0)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def data10 : Pages := eval% render layout10 format phaseEntries10
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def store10 : Store := ⟨layout10,format,data10⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
noncomputable def slots10 := checked store10 (laneTest 9 store9)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checked10 : SwitchGraph.checkN slots10 0 2053 = true := by
  refine SwitchGraph.chunks_tail slots10 32 64 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem certified10 : Certified 10 store10 := nextCertified 9 store9 store10 certified9 (by decide) (by decide) checked10
def phaseEntries11 : List (Nat × Int) :=
  (domain 11 3).map fun k => (k,(fold store10 (terms k) 0).getD 0)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def data11 : Pages := eval% render layout11 format phaseEntries11
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def store11 : Store := ⟨layout11,format,data11⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
noncomputable def slots11 := checked store11 (laneTest 10 store10)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checked11 : SwitchGraph.checkN slots11 0 1399 = true := by
  refine SwitchGraph.chunks_tail slots11 32 43 23 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem certified11 : Certified 11 store11 := nextCertified 10 store10 store11 certified10 (by decide) (by decide) checked11
def phaseEntries12 : List (Nat × Int) :=
  (domain 12 2).map fun k => (k,(fold store11 (terms k) 0).getD 0)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def data12 : Pages := eval% render layout12 format phaseEntries12
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def store12 : Store := ⟨layout12,format,data12⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
noncomputable def slots12 := checked store12 (laneTest 11 store11)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checked12 : SwitchGraph.checkN slots12 0 829 = true := by
  refine SwitchGraph.chunks_tail slots12 32 25 29 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem certified12 : Certified 12 store12 := nextCertified 11 store11 store12 certified11 (by decide) (by decide) checked12
def phaseEntries13 : List (Nat × Int) :=
  (domain 13 1).map fun k => (k,(fold store12 (terms k) 0).getD 0)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def data13 : Pages := eval% render layout13 format phaseEntries13
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def store13 : Store := ⟨layout13,format,data13⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
noncomputable def slots13 := checked store13 (laneTest 12 store12)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checked13 : SwitchGraph.checkN slots13 0 389 = true := by
  refine SwitchGraph.chunks_tail slots13 32 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem certified13 : Certified 13 store13 := nextCertified 12 store12 store13 certified12 (by decide) (by decide) checked13
def phaseEntries14 : List (Nat × Int) :=
  (domain 14 0).map fun k => (k,(fold store13 (terms k) 0).getD 0)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def data14 : Pages := eval% render layout14 format phaseEntries14
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def store14 : Store := ⟨layout14,format,data14⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
noncomputable def slots14 := checked store14 (laneTest 13 store13)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checked14 : SwitchGraph.checkN slots14 0 137 = true := by
  refine SwitchGraph.chunks_tail slots14 32 4 9 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem certified14 : Certified 14 store14 := nextCertified 13 store13 store14 certified13 (by decide) (by decide) checked14
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def decode : Nat → Int → List Int
  | 0,_ => []
  | n+1,z => ((z+2^83)%(2*(2^83))-2^83) :: decode n ((z+2^83)/(2*(2^83)))
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem scalarRow (k : Nat) (word : Int) (hk : k ≠ 0) (hv : store14.get k = some word) :
    decode 101 word = (List.range 101).reverse.map (fun j => runSpokes 14 (scalarUnit j) k) := by
  obtain ⟨h,bound⟩ := (certified14 k word hk hv).1
  let half : Int := 2^83
  have step (n : Nat) (z : Int) : decode (n+1) z =
      ((z+half)%(2*half)-half) :: decode n ((z+half)/(2*half)) := rfl
  rw [h]
  apply unpackPacked decode half (by decide +kernel) (fun _ => rfl) step
  intro j hj
  have cap : (8717829120000000000000000:Int) < half := by decide +kernel
  exact (bound j hj).trans_lt cap
end SwitchTransfer.Fast
namespace SwitchTransfer

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def bytes (p : List Nat) := p.foldr (fun w k => w+256*k) 0

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def makeTerm (c : Int) (p : List Nat) : Terms :=
  if p.contains 1 then [] else [(p.foldr put 0,c)]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def ordinaryPair (k : Nat) : Terms := Id.run do
  let p := (unbytes 8 k).zipIdx
  let mut out := []
  for (x,i) in p do
    for (y,j) in p do
      let rest := (p.filter (fun z => z.2 != i && z.2 != j)).map Prod.fst
      if i == j then
        out := makeTerm (Int.ofNat (9*x*(x-1))) ((x-2)::rest) ++ out
      else
        let c := Int.ofNat (2*x*y)
        out := makeTerm c ((x+y-2)::rest) ++ makeTerm (-c) ((x-1)::(y-1)::rest) ++ out
  return out

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def hubPair (k : Nat) : Terms := Id.run do
  let h := Nat.land k 255
  let p := unbytes 8 (Nat.shiftRight k 8)
  let mut out := makeTerm (Int.ofNat (9*h)) ((h-1)::p)
  for (w,i) in p.zipIdx do
    let rest := p.eraseIdx i
    let c := Int.ofNat (2*w)
    out := makeTerm c ((h+w-1)::rest) ++ makeTerm (-c) (h::(w-1)::rest) ++ out
  return out

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def cap (free k : Nat) : Int :=
  let p := unbytes 8 k
  11^(free-p.length) * 2^p.length *
    (p.map (fun w => 9^w + 9*(-1)^w*2^(w-1))).prod

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def applyMap (rows : Nat → Terms) (f : Nat → Int) (k : Nat) := dot (rows k) f

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def capTest (t : Table) (rows : Nat → Terms) (k : Nat) (v : Int) :=
  foldTerms t (rows k) 0 == some v

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem contraction (rows : Nat → Terms) (t s : Table) (f : Nat → Int)
    (hs : ∀ k v, s.find k = some v → v = f k)
    (ok : t.all (capTest s rows) = true) :
    ∀ k v, t.find k = some v → v = applyMap rows f k := by
  intro k v hv
  have h := t.all_find _ ok k v hv
  simpa only [applyMap,dot_fold,zero_add] using
    foldTerms_sound _ _ hs _ 0 v (beq_iff_eq.mp h)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def capTable (keys : List Nat) (r : Nat → Terms) (t : Table) :=
  table (keys.map fun k => (k,(foldTerms t (r k) 0).getD 0))

end SwitchTransfer
namespace SwitchTransfer
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def keys : List Nat := eval% domain 14 0
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def c0 := eval% table ((parts 8 3 0 0).map fun k => (k,cap 3 k))
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private def capRule0 : Nat → Int → Bool := fun k v => v == cap 3 k
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem cap0 : c0.all capRule0 = true := by
  apply capChunks_sound c0 capRule0 4
  (repeat' apply And.intro) <;> (try simp only [CapChunks]) <;> decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem cs0 : ∀ k v, c0.find k = some v → v = cap 3 k :=
  fun k v hv => beq_iff_eq.mp (c0.all_find _ cap0 k v hv)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def fcap0 := cap 3
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def c1 := eval% capTable (parts 8 5 0 0) ordinaryPair c0
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def fcap1 := applyMap ordinaryPair fcap0
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private def capRule1 : Nat → Int → Bool := capTest c0 ordinaryPair
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem cap1 : c1.all capRule1 = true := by
  apply capChunks_sound c1 capRule1 4
  (repeat' apply And.intro) <;> (try simp only [CapChunks]) <;> decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem cs1 : ∀ k v, c1.find k = some v → v = fcap1 k :=
  contraction _ _ _ _ cs0 cap1
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def c2 := eval% capTable (parts 8 7 0 0) ordinaryPair c1
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def fcap2 := applyMap ordinaryPair fcap1
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private def capRule2 : Nat → Int → Bool := capTest c1 ordinaryPair
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem cap2 : c2.all capRule2 = true := by
  apply capChunks_sound c2 capRule2 4
  (repeat' apply And.intro) <;> (try simp only [CapChunks]) <;> decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem cs2 : ∀ k v, c2.find k = some v → v = fcap2 k :=
  contraction _ _ _ _ cs1 cap2
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def c3 := eval% capTable (parts 8 9 0 0) ordinaryPair c2
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def fcap3 := applyMap ordinaryPair fcap2
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private def capRule3 : Nat → Int → Bool := capTest c2 ordinaryPair
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem cap3 : c3.all capRule3 = true := by
  apply capChunks_sound c3 capRule3 4
  (repeat' apply And.intro) <;> (try simp only [CapChunks]) <;> decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem cs3 : ∀ k v, c3.find k = some v → v = fcap3 k :=
  contraction _ _ _ _ cs2 cap3
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def c4 := eval% capTable (parts 8 11 0 0) ordinaryPair c3
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def fcap4 := applyMap ordinaryPair fcap3
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private def capRule4 : Nat → Int → Bool := capTest c3 ordinaryPair
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem cap4 : c4.all capRule4 = true := by
  apply capChunks_sound c4 capRule4 4
  (repeat' apply And.intro) <;> (try simp only [CapChunks]) <;> decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem cs4 : ∀ k v, c4.find k = some v → v = fcap4 k :=
  contraction _ _ _ _ cs3 cap4
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def c5 := eval% capTable (parts 8 13 0 0) ordinaryPair c4
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def fcap5 := applyMap ordinaryPair fcap4
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private def capRule5 : Nat → Int → Bool := capTest c4 ordinaryPair
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem cap5 : c5.all capRule5 = true := by
  apply capChunks_sound c5 capRule5 4
  (repeat' apply And.intro) <;> (try simp only [CapChunks]) <;> decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem cs5 : ∀ k v, c5.find k = some v → v = fcap5 k :=
  contraction _ _ _ _ cs4 cap5
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def c6 := eval% capTable keys hubPair c5
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def fcap6 := applyMap hubPair fcap5
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private def capRule6 : Nat → Int → Bool := capTest c5 hubPair
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem cap6 : c6.all capRule6 = true := by
  apply capChunks_sound c6 capRule6 4
  (repeat' apply And.intro) <;> (try simp only [CapChunks]) <;> decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem cs6 : ∀ k v, c6.find k = some v → v = fcap6 k :=
  contraction _ _ _ _ cs5 cap6
end SwitchTransfer

namespace Procedural
open SwitchTransfer SwitchTransfer.Fast
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def initialValue (k : Nat) := (c6.find k).getD 0
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def decodedRow (k : Nat) := decode 101 ((store14.get k).getD 0)

noncomputable def row0 : List Int := eval% decodedRow boundary[0]!
noncomputable def row1 : List Int := eval% decodedRow boundary[1]!
noncomputable def row2 : List Int := eval% decodedRow boundary[2]!
noncomputable def row3 : List Int := eval% decodedRow boundary[3]!
noncomputable def row4 : List Int := eval% decodedRow boundary[4]!
noncomputable def row5 : List Int := eval% decodedRow boundary[5]!
noncomputable def row6 : List Int := eval% decodedRow boundary[6]!
noncomputable def row7 : List Int := eval% decodedRow boundary[7]!
noncomputable def row8 : List Int := eval% decodedRow boundary[8]!
noncomputable def row9 : List Int := eval% decodedRow boundary[9]!
noncomputable def row10 : List Int := eval% decodedRow boundary[10]!
noncomputable def row11 : List Int := eval% decodedRow boundary[11]!
noncomputable def row12 : List Int := eval% decodedRow boundary[12]!
noncomputable def row13 : List Int := eval% decodedRow boundary[13]!
noncomputable def row14 : List Int := eval% decodedRow boundary[14]!
noncomputable def row15 : List Int := eval% decodedRow boundary[15]!
noncomputable def row16 : List Int := eval% decodedRow boundary[16]!
noncomputable def row17 : List Int := eval% decodedRow boundary[17]!
noncomputable def row18 : List Int := eval% decodedRow boundary[18]!
noncomputable def row19 : List Int := eval% decodedRow boundary[19]!
noncomputable def row20 : List Int := eval% decodedRow boundary[20]!
noncomputable def row21 : List Int := eval% decodedRow boundary[21]!
noncomputable def row22 : List Int := eval% decodedRow boundary[22]!
noncomputable def row23 : List Int := eval% decodedRow boundary[23]!
noncomputable def row24 : List Int := eval% decodedRow boundary[24]!
noncomputable def row25 : List Int := eval% decodedRow boundary[25]!
noncomputable def row26 : List Int := eval% decodedRow boundary[26]!
noncomputable def row27 : List Int := eval% decodedRow boundary[27]!
noncomputable def row28 : List Int := eval% decodedRow boundary[28]!
noncomputable def row29 : List Int := eval% decodedRow boundary[29]!
noncomputable def row30 : List Int := eval% decodedRow boundary[30]!
noncomputable def row31 : List Int := eval% decodedRow boundary[31]!
noncomputable def row32 : List Int := eval% decodedRow boundary[32]!
noncomputable def row33 : List Int := eval% decodedRow boundary[33]!
noncomputable def row34 : List Int := eval% decodedRow boundary[34]!
noncomputable def row35 : List Int := eval% decodedRow boundary[35]!
noncomputable def row36 : List Int := eval% decodedRow boundary[36]!
noncomputable def row37 : List Int := eval% decodedRow boundary[37]!
noncomputable def row38 : List Int := eval% decodedRow boundary[38]!
noncomputable def row39 : List Int := eval% decodedRow boundary[39]!
noncomputable def row40 : List Int := eval% decodedRow boundary[40]!
noncomputable def row41 : List Int := eval% decodedRow boundary[41]!
noncomputable def row42 : List Int := eval% decodedRow boundary[42]!
noncomputable def row43 : List Int := eval% decodedRow boundary[43]!
noncomputable def row44 : List Int := eval% decodedRow boundary[44]!
noncomputable def row45 : List Int := eval% decodedRow boundary[45]!
noncomputable def row46 : List Int := eval% decodedRow boundary[46]!
noncomputable def row47 : List Int := eval% decodedRow boundary[47]!
noncomputable def row48 : List Int := eval% decodedRow boundary[48]!
noncomputable def row49 : List Int := eval% decodedRow boundary[49]!
noncomputable def row50 : List Int := eval% decodedRow boundary[50]!
noncomputable def row51 : List Int := eval% decodedRow boundary[51]!
noncomputable def row52 : List Int := eval% decodedRow boundary[52]!
noncomputable def row53 : List Int := eval% decodedRow boundary[53]!
noncomputable def row54 : List Int := eval% decodedRow boundary[54]!
noncomputable def row55 : List Int := eval% decodedRow boundary[55]!
noncomputable def row56 : List Int := eval% decodedRow boundary[56]!
noncomputable def row57 : List Int := eval% decodedRow boundary[57]!
noncomputable def row58 : List Int := eval% decodedRow boundary[58]!
noncomputable def row59 : List Int := eval% decodedRow boundary[59]!
noncomputable def row60 : List Int := eval% decodedRow boundary[60]!
noncomputable def row61 : List Int := eval% decodedRow boundary[61]!
noncomputable def row62 : List Int := eval% decodedRow boundary[62]!
noncomputable def row63 : List Int := eval% decodedRow boundary[63]!
noncomputable def row64 : List Int := eval% decodedRow boundary[64]!
noncomputable def row65 : List Int := eval% decodedRow boundary[65]!
noncomputable def row66 : List Int := eval% decodedRow boundary[66]!
noncomputable def row67 : List Int := eval% decodedRow boundary[67]!
noncomputable def row68 : List Int := eval% decodedRow boundary[68]!
noncomputable def row69 : List Int := eval% decodedRow boundary[69]!
noncomputable def row70 : List Int := eval% decodedRow boundary[70]!
noncomputable def row71 : List Int := eval% decodedRow boundary[71]!
noncomputable def row72 : List Int := eval% decodedRow boundary[72]!
noncomputable def row73 : List Int := eval% decodedRow boundary[73]!
noncomputable def row74 : List Int := eval% decodedRow boundary[74]!
noncomputable def row75 : List Int := eval% decodedRow boundary[75]!
noncomputable def row76 : List Int := eval% decodedRow boundary[76]!
noncomputable def row77 : List Int := eval% decodedRow boundary[77]!
noncomputable def row78 : List Int := eval% decodedRow boundary[78]!
noncomputable def row79 : List Int := eval% decodedRow boundary[79]!
noncomputable def row80 : List Int := eval% decodedRow boundary[80]!
noncomputable def row81 : List Int := eval% decodedRow boundary[81]!
noncomputable def row82 : List Int := eval% decodedRow boundary[82]!
noncomputable def row83 : List Int := eval% decodedRow boundary[83]!
noncomputable def row84 : List Int := eval% decodedRow boundary[84]!
noncomputable def row85 : List Int := eval% decodedRow boundary[85]!
noncomputable def row86 : List Int := eval% decodedRow boundary[86]!
noncomputable def row87 : List Int := eval% decodedRow boundary[87]!
noncomputable def row88 : List Int := eval% decodedRow boundary[88]!
noncomputable def row89 : List Int := eval% decodedRow boundary[89]!
noncomputable def row90 : List Int := eval% decodedRow boundary[90]!
noncomputable def row91 : List Int := eval% decodedRow boundary[91]!
noncomputable def row92 : List Int := eval% decodedRow boundary[92]!
noncomputable def row93 : List Int := eval% decodedRow boundary[93]!
noncomputable def row94 : List Int := eval% decodedRow boundary[94]!
noncomputable def row95 : List Int := eval% decodedRow boundary[95]!
noncomputable def row96 : List Int := eval% decodedRow boundary[96]!
noncomputable def row97 : List Int := eval% decodedRow boundary[97]!
noncomputable def row98 : List Int := eval% decodedRow boundary[98]!
noncomputable def row99 : List Int := eval% decodedRow boundary[99]!
noncomputable def row100 : List Int := eval% decodedRow boundary[100]!
noncomputable def matrix : List (List Int) :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11,
   row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23,
   row24, row25, row26, row27, row28, row29, row30, row31, row32, row33, row34, row35,
   row36, row37, row38, row39, row40, row41, row42, row43, row44, row45, row46, row47,
   row48, row49, row50, row51, row52, row53, row54, row55, row56, row57, row58, row59,
   row60, row61, row62, row63, row64, row65, row66, row67, row68, row69, row70, row71,
   row72, row73, row74, row75, row76, row77, row78, row79, row80, row81, row82, row83,
   row84, row85, row86, row87, row88, row89, row90, row91, row92, row93, row94, row95,
   row96, row97, row98, row99, row100]

noncomputable def matchesRow (i : Nat) : Bool :=
  match matrix[i]?, boundary[i]? with
  | some row, some k => row == decodedRow k
  | _, _ => false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedRows : SwitchGraph.checkN matchesRow 0 101 = true := by
  refine SwitchGraph.chunks_tail matchesRow 4 25 1 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel

theorem matrix_eq : matrix = boundary.map decodedRow := by
  have height : matrix.length = 101 := rfl
  have keys : boundary.length = 101 := rfl
  apply List.ext_getElem (by simp only [List.length_map,height,keys])
  intro i hm hb
  have hk : i < boundary.length := by simpa only [List.length_map] using hb
  have check := SwitchGraph.checkN_sound _ _ _ checkedRows i (by simpa only [height] using hm)
  simp only [Nat.zero_add,matchesRow,List.getElem?_eq_getElem hm,List.getElem?_eq_getElem hk,
             beq_iff_eq] at check
  simpa only [List.getElem_map] using check

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def startValues : List Int := eval% boundary.map initialValue
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
noncomputable def start : {v : List Int // boundary.map initialValue = v} :=
  ⟨startValues, by decide +kernel⟩
def rawExpected : Int := -0x312353e04866cabf7b8d4f2801bca49afca149fa149421071b4d08abbadd586f3c3bd98e12b9ae934921f6a75e4c17814ab2378ced89a58bb28c163d7757164867c651f635ce2754301ba0efefe90371278b2ed17e6e2c93d656668b454ead5382f1da5a06ac1528f2beb1f142f3fb7ee1965c36483b76553627ac301bef4fa6d172e5fa130dc519e12ebdf540aefd6da117d68fbc86b246d5ca0512a1375fd72410f99c1405b5f9041c5904b8db5cdab22366477ef3790462a67fc870ce2f33b0de6e390d55974bd03d9c0f505471c8f51645960589b56871e958ec86976da0a2563a7bfde2e9b5c24cc64323d5191c2a17d6d6ed2ea00d584b388409cd4f92ca3b6383858f1679dabe55d0a0f2b134f11f8a79d1819b727c90453483c7c1884a319b5d80ff59afdc267f5728b9664e74a53a071a29dbeab499cd72133734490537ac86c864355b645c3a8174d15d368770c2b5c6236c8de233fa41a971df78aea88edbecd68a9ceec5e94cb50b269781ebc69b6d60840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
end Procedural

namespace CompDot

def prod (xs ys : List Int) := (List.zipWith (·*·) xs ys).sum

def accumulate : List Int → List Int → Int → Int
  | x::xs,y::ys,a => accumulate xs ys (Int.add a (Int.mul x y))
  | _,_,a => a

theorem accumulate_eq (xs ys : List Int) (a : Int) : accumulate xs ys a = a + prod xs ys := by
  induction xs generalizing ys a with
  | nil => simp [accumulate,prod]
  | cons x xs ih =>
    cases ys with
    | nil => simp [accumulate,prod]
    | cons y ys => simp only [accumulate,ih,prod,List.zipWith_cons_cons,List.sum_cons,
                                Int.add_def,Int.mul_def,add_assoc]

end CompDot

namespace CompUsual
open Procedural CompDot

noncomputable def usual : Nat → List Int
  | 0 => SwitchTransfer.Fast.boundary.map initialValue
  | n+1 => matrix.map (fun a => prod a (usual n))

def multiply (rows : List (List Int)) (v : List Int) : List Int := rows.map (fun row => accumulate row v 0)

noncomputable def cellOK (v w : List Int) (i : Nat) : Bool :=
  match matrix[i]?, w[i]? with
  | some a, some b => accumulate a v 0 == b
  | _, _ => false

theorem advance {n : Nat} {v w : List Int} (prev : usual n = v) (size : w.length = 101)
    (cells : SwitchGraph.checkN (cellOK v w) 0 101 = true) : usual (n+1) = w := by
  have height : matrix.length = 101 := rfl
  rw [usual,prev]
  apply List.ext_getElem (by simp only [List.length_map,height,size])
  intro i hi hj
  have hrow : i < matrix.length := by simpa only [List.length_map] using hi
  have cell := SwitchGraph.checkN_sound _ _ _ cells i (size ▸ hj)
  simp only [Nat.zero_add,cellOK,List.getElem?_eq_getElem hrow,List.getElem?_eq_getElem hj,
             beq_iff_eq,accumulate_eq,zero_add] at cell
  simpa only [List.getElem_map] using cell

theorem u0 : usual 0 = start.val := start.property

def evaluationRows : List (List Int) := SwitchTransfer.Fast.boundary.map Procedural.decodedRow

def v1 : List Int := eval% multiply evaluationRows startValues
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells1 : SwitchGraph.checkN (cellOK startValues v1) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK startValues v1) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u1 : usual 1 = v1 := advance (show usual 0 = startValues from u0) rfl checkedCells1

def v2 : List Int := eval% multiply evaluationRows v1
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells2 : SwitchGraph.checkN (cellOK v1 v2) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v1 v2) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u2 : usual 2 = v2 := advance u1 rfl checkedCells2

def v3 : List Int := eval% multiply evaluationRows v2
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells3 : SwitchGraph.checkN (cellOK v2 v3) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v2 v3) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u3 : usual 3 = v3 := advance u2 rfl checkedCells3

def v4 : List Int := eval% multiply evaluationRows v3
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells4 : SwitchGraph.checkN (cellOK v3 v4) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v3 v4) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u4 : usual 4 = v4 := advance u3 rfl checkedCells4

def v5 : List Int := eval% multiply evaluationRows v4
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells5 : SwitchGraph.checkN (cellOK v4 v5) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v4 v5) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u5 : usual 5 = v5 := advance u4 rfl checkedCells5

def v6 : List Int := eval% multiply evaluationRows v5
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells6 : SwitchGraph.checkN (cellOK v5 v6) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v5 v6) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u6 : usual 6 = v6 := advance u5 rfl checkedCells6

def v7 : List Int := eval% multiply evaluationRows v6
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells7 : SwitchGraph.checkN (cellOK v6 v7) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v6 v7) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u7 : usual 7 = v7 := advance u6 rfl checkedCells7

def v8 : List Int := eval% multiply evaluationRows v7
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells8 : SwitchGraph.checkN (cellOK v7 v8) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v7 v8) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u8 : usual 8 = v8 := advance u7 rfl checkedCells8

def v9 : List Int := eval% multiply evaluationRows v8
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells9 : SwitchGraph.checkN (cellOK v8 v9) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v8 v9) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u9 : usual 9 = v9 := advance u8 rfl checkedCells9

def v10 : List Int := eval% multiply evaluationRows v9
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells10 : SwitchGraph.checkN (cellOK v9 v10) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v9 v10) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u10 : usual 10 = v10 := advance u9 rfl checkedCells10

def v11 : List Int := eval% multiply evaluationRows v10
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells11 : SwitchGraph.checkN (cellOK v10 v11) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v10 v11) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u11 : usual 11 = v11 := advance u10 rfl checkedCells11

def v12 : List Int := eval% multiply evaluationRows v11
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells12 : SwitchGraph.checkN (cellOK v11 v12) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v11 v12) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u12 : usual 12 = v12 := advance u11 rfl checkedCells12

def v13 : List Int := eval% multiply evaluationRows v12
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells13 : SwitchGraph.checkN (cellOK v12 v13) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v12 v13) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u13 : usual 13 = v13 := advance u12 rfl checkedCells13

def v14 : List Int := eval% multiply evaluationRows v13
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells14 : SwitchGraph.checkN (cellOK v13 v14) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v13 v14) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u14 : usual 14 = v14 := advance u13 rfl checkedCells14

def v15 : List Int := eval% multiply evaluationRows v14
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells15 : SwitchGraph.checkN (cellOK v14 v15) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v14 v15) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u15 : usual 15 = v15 := advance u14 rfl checkedCells15

def v16 : List Int := eval% multiply evaluationRows v15
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells16 : SwitchGraph.checkN (cellOK v15 v16) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v15 v16) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u16 : usual 16 = v16 := advance u15 rfl checkedCells16

def v17 : List Int := eval% multiply evaluationRows v16
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells17 : SwitchGraph.checkN (cellOK v16 v17) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v16 v17) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u17 : usual 17 = v17 := advance u16 rfl checkedCells17

def v18 : List Int := eval% multiply evaluationRows v17
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells18 : SwitchGraph.checkN (cellOK v17 v18) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v17 v18) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u18 : usual 18 = v18 := advance u17 rfl checkedCells18

def v19 : List Int := eval% multiply evaluationRows v18
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells19 : SwitchGraph.checkN (cellOK v18 v19) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v18 v19) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u19 : usual 19 = v19 := advance u18 rfl checkedCells19

def v20 : List Int := eval% multiply evaluationRows v19
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells20 : SwitchGraph.checkN (cellOK v19 v20) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v19 v20) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u20 : usual 20 = v20 := advance u19 rfl checkedCells20

def v21 : List Int := eval% multiply evaluationRows v20
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells21 : SwitchGraph.checkN (cellOK v20 v21) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v20 v21) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u21 : usual 21 = v21 := advance u20 rfl checkedCells21

def v22 : List Int := eval% multiply evaluationRows v21
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells22 : SwitchGraph.checkN (cellOK v21 v22) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v21 v22) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u22 : usual 22 = v22 := advance u21 rfl checkedCells22

def v23 : List Int := eval% multiply evaluationRows v22
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells23 : SwitchGraph.checkN (cellOK v22 v23) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v22 v23) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u23 : usual 23 = v23 := advance u22 rfl checkedCells23

def v24 : List Int := eval% multiply evaluationRows v23
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells24 : SwitchGraph.checkN (cellOK v23 v24) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v23 v24) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u24 : usual 24 = v24 := advance u23 rfl checkedCells24

def v25 : List Int := eval% multiply evaluationRows v24
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells25 : SwitchGraph.checkN (cellOK v24 v25) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v24 v25) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u25 : usual 25 = v25 := advance u24 rfl checkedCells25

def v26 : List Int := eval% multiply evaluationRows v25
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells26 : SwitchGraph.checkN (cellOK v25 v26) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v25 v26) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u26 : usual 26 = v26 := advance u25 rfl checkedCells26

def v27 : List Int := eval% multiply evaluationRows v26
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells27 : SwitchGraph.checkN (cellOK v26 v27) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v26 v27) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u27 : usual 27 = v27 := advance u26 rfl checkedCells27

def v28 : List Int := eval% multiply evaluationRows v27
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells28 : SwitchGraph.checkN (cellOK v27 v28) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v27 v28) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u28 : usual 28 = v28 := advance u27 rfl checkedCells28

def v29 : List Int := eval% multiply evaluationRows v28
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells29 : SwitchGraph.checkN (cellOK v28 v29) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v28 v29) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u29 : usual 29 = v29 := advance u28 rfl checkedCells29

def v30 : List Int := eval% multiply evaluationRows v29
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells30 : SwitchGraph.checkN (cellOK v29 v30) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v29 v30) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u30 : usual 30 = v30 := advance u29 rfl checkedCells30

def v31 : List Int := eval% multiply evaluationRows v30
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells31 : SwitchGraph.checkN (cellOK v30 v31) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v30 v31) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u31 : usual 31 = v31 := advance u30 rfl checkedCells31

def v32 : List Int := eval% multiply evaluationRows v31
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells32 : SwitchGraph.checkN (cellOK v31 v32) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v31 v32) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u32 : usual 32 = v32 := advance u31 rfl checkedCells32

def v33 : List Int := eval% multiply evaluationRows v32
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells33 : SwitchGraph.checkN (cellOK v32 v33) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v32 v33) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u33 : usual 33 = v33 := advance u32 rfl checkedCells33

def v34 : List Int := eval% multiply evaluationRows v33
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells34 : SwitchGraph.checkN (cellOK v33 v34) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v33 v34) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u34 : usual 34 = v34 := advance u33 rfl checkedCells34

def v35 : List Int := eval% multiply evaluationRows v34
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells35 : SwitchGraph.checkN (cellOK v34 v35) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v34 v35) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u35 : usual 35 = v35 := advance u34 rfl checkedCells35

def v36 : List Int := eval% multiply evaluationRows v35
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells36 : SwitchGraph.checkN (cellOK v35 v36) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v35 v36) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u36 : usual 36 = v36 := advance u35 rfl checkedCells36

def v37 : List Int := eval% multiply evaluationRows v36
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells37 : SwitchGraph.checkN (cellOK v36 v37) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v36 v37) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u37 : usual 37 = v37 := advance u36 rfl checkedCells37

def v38 : List Int := eval% multiply evaluationRows v37
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells38 : SwitchGraph.checkN (cellOK v37 v38) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v37 v38) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u38 : usual 38 = v38 := advance u37 rfl checkedCells38

def v39 : List Int := eval% multiply evaluationRows v38
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells39 : SwitchGraph.checkN (cellOK v38 v39) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v38 v39) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u39 : usual 39 = v39 := advance u38 rfl checkedCells39

def v40 : List Int := eval% multiply evaluationRows v39
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells40 : SwitchGraph.checkN (cellOK v39 v40) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v39 v40) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u40 : usual 40 = v40 := advance u39 rfl checkedCells40

def v41 : List Int := eval% multiply evaluationRows v40
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells41 : SwitchGraph.checkN (cellOK v40 v41) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v40 v41) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u41 : usual 41 = v41 := advance u40 rfl checkedCells41

def v42 : List Int := eval% multiply evaluationRows v41
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells42 : SwitchGraph.checkN (cellOK v41 v42) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v41 v42) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u42 : usual 42 = v42 := advance u41 rfl checkedCells42

def v43 : List Int := eval% multiply evaluationRows v42
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells43 : SwitchGraph.checkN (cellOK v42 v43) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v42 v43) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u43 : usual 43 = v43 := advance u42 rfl checkedCells43

def v44 : List Int := eval% multiply evaluationRows v43
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells44 : SwitchGraph.checkN (cellOK v43 v44) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v43 v44) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u44 : usual 44 = v44 := advance u43 rfl checkedCells44

def v45 : List Int := eval% multiply evaluationRows v44
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells45 : SwitchGraph.checkN (cellOK v44 v45) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v44 v45) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u45 : usual 45 = v45 := advance u44 rfl checkedCells45

def v46 : List Int := eval% multiply evaluationRows v45
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells46 : SwitchGraph.checkN (cellOK v45 v46) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v45 v46) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u46 : usual 46 = v46 := advance u45 rfl checkedCells46

def v47 : List Int := eval% multiply evaluationRows v46
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells47 : SwitchGraph.checkN (cellOK v46 v47) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v46 v47) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u47 : usual 47 = v47 := advance u46 rfl checkedCells47

def v48 : List Int := eval% multiply evaluationRows v47
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checkedCells48 : SwitchGraph.checkN (cellOK v47 v48) 0 101 = true := by
  refine SwitchGraph.chunks_tail (cellOK v47 v48) 8 12 5 ?_ ?_
  · (repeat' apply And.intro) <;> first | exact True.intro | decide +kernel
  · decide +kernel
theorem u48 : usual 48 = v48 := advance u47 rfl checkedCells48

theorem endpoint : (usual 48)[80]? = some rawExpected := by
  rw [u48]
  decide +kernel
end CompUsual

namespace CompPlain
open SwitchTransfer SwitchTransfer.Fast Procedural
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def indicator (a k : Nat) : Int := if k = 16*a then 1 else 0
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem indexOrder : (List.range 101).reverse.map (fun j => Fast.boundary[100-j]?.getD 0) = Fast.boundary := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem distinctKeys : Fast.boundary.Nodup := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem units : (List.range 101).reverse.map scalarUnit = Fast.boundary.map indicator := by
  rw [← indexOrder, List.map_map]
  rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def lift (ks : List Nat) (f : Nat → Int) (k : Nat) : Int :=
  if k % 16 = 0 ∧ k/16 ∈ ks then f (k/16) else 0

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem lookupBasis (ks : List Nat) (f : Nat → Int) (hn : ks.Nodup) :
    applyBasis (ks.map indicator) (ks.map f) = lift ks f := by
  funext k
  induction ks with
  | nil => simp [applyBasis,lift]
  | cons a ks ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp hn
    have tail := ih ht
    simp only [List.map_cons,applyBasis,List.zipWith_cons_cons,List.sum_cons] at tail ⊢
    rw [tail]
    by_cases hk : k=16*a
    · subst k
      simp [indicator,lift,ha]
    · have missing : ¬ (k%16=0 ∧ k/16=a) := by omega
      simp only [indicator,if_neg hk,zero_mul,zero_add,lift,List.mem_cons]
      by_cases hr : k%16=0
      · have hne : k/16 ≠ a := fun h => missing ⟨hr,h⟩
        simp [hr,hne]
      · simp [hr]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def recur : Nat → Nat → Int
  | 0 => fcap6
  | n+1 => runSpokes 14 (lift Fast.boundary (recur n))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem boundaryPresent : boundary.all (fun k =>
    !Nat.beq k 0 && (store14.get k).isSome && (c6.find k).isSome) = true := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem snapshotRows : matrix = boundary.map decodedRow := matrix_eq

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem iterate_as_function (n : Nat) : CompUsual.usual n = boundary.map (recur n) := by
  induction n with
  | zero =>
    apply List.map_congr_left
    intro k hk
    have h := List.all_eq_true.mp boundaryPresent k hk
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨z,hz⟩ := h.2
    simpa only [initialValue,hz,Option.getD_some,recur] using cs6 k z hz
  | succ n ih =>
    rw [CompUsual.usual, ih, snapshotRows, List.map_map]
    apply List.map_congr_left
    intro k hk
    have h := List.all_eq_true.mp boundaryPresent k hk
    simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isSome_iff_exists] at h
    obtain ⟨z,hz⟩ := h.1.2
    have rowEq := scalarRow k z (Nat.ne_of_beq_eq_false h.1.1) hz
    change CompDot.prod (decodedRow k) _ = _
    rw [decodedRow,hz,Option.getD_some,rowEq]
    have unitRow : (List.range 101).reverse.map (fun j => runSpokes 14 (scalarUnit j) k) =
        (boundary.map indicator).map (fun f => runSpokes 14 f k) := by
      simp only [← units, List.map_map, Function.comp_def]
    rw [unitRow]
    exact (runBasis (boundary.map indicator) (boundary.map (recur n)) 14 k).symm.trans
      (congrFun (congrArg (runSpokes 14) (lookupBasis _ _ distinctKeys)) k)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem rootKey : boundary[80]? = some 12935430914 := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem rootFunction (n : Nat) : (CompUsual.usual n)[80]? = some (recur n 12935430914) := by
  rw [iterate_as_function,List.getElem?_map,rootKey]
  rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem scalar_endpoint : recur 48 12935430914 = Procedural.rawExpected :=
  Option.some.inj ((rootFunction 48).symm.trans CompUsual.endpoint)

end CompPlain

namespace CompScale

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem numerator_bound : (6 : Int) * Procedural.rawExpected < -(11^3 * 2^681) := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem negative_of_scale (s : ℝ)
    (scaled : (11^3 * 2^681 : ℝ)*s = 6*(Procedural.rawExpected : ℝ)) : s < -1 := by
  have small : (6 : ℝ) * (Procedural.rawExpected : ℝ) < -(11^3 * 2^681 : ℝ) := by
    exact_mod_cast numerator_bound
  by_contra! h
  have obstruct := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 11^3 * 2^681)
  rw [scaled,mul_neg_one] at obstruct
  exact (not_lt_of_ge obstruct) small

end CompScale


section
namespace MoharBridge
open SwitchTransfer
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def finishTable1 : Table := eval% capTable (capKeys 5) false baseTable
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private def finishRule1 := capCheck baseTable false
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem finishOK1 : finishTable1.all finishRule1 = true := by
  apply capChunks_sound finishTable1 finishRule1 4
  (repeat' apply And.intro) <;> (try simp only [CapChunks]) <;> decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem finishSound1 : CapSound finishTable1 (capSuffix 1) :=
  cap_sound _ _ _ false baseSound finishOK1
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def finishTable2 : Table := eval% capTable (capKeys 7) false finishTable1
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private def finishRule2 := capCheck finishTable1 false
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem finishOK2 : finishTable2.all finishRule2 = true := by
  apply capChunks_sound finishTable2 finishRule2 4
  (repeat' apply And.intro) <;> (try simp only [CapChunks]) <;> decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem finishSound2 : CapSound finishTable2 (capSuffix 2) :=
  cap_sound _ _ _ false finishSound1 finishOK2
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def finishTable3 : Table := eval% capTable (capKeys 9) false finishTable2
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private def finishRule3 := capCheck finishTable2 false
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem finishOK3 : finishTable3.all finishRule3 = true := by
  apply capChunks_sound finishTable3 finishRule3 4
  (repeat' apply And.intro) <;> (try simp only [CapChunks]) <;> decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem finishSound3 : CapSound finishTable3 (capSuffix 3) :=
  cap_sound _ _ _ false finishSound2 finishOK3
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def finishTable4 : Table := eval% capTable (capKeys 11) false finishTable3
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private def finishRule4 := capCheck finishTable3 false
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem finishOK4 : finishTable4.all finishRule4 = true := by
  apply capChunks_sound finishTable4 finishRule4 4
  (repeat' apply And.intro) <;> (try simp only [CapChunks]) <;> decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem finishSound4 : CapSound finishTable4 (capSuffix 4) :=
  cap_sound _ _ _ false finishSound3 finishOK4
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def finishTable5 : Table := eval% capTable (capKeys 13) false finishTable4
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private def finishRule5 := capCheck finishTable4 false
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem finishOK5 : finishTable5.all finishRule5 = true := by
  apply capChunks_sound finishTable5 finishRule5 4
  (repeat' apply And.intro) <;> (try simp only [CapChunks]) <;> decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem finishSound5 : CapSound finishTable5 (capSuffix 5) :=
  cap_sound _ _ _ false finishSound4 finishOK5
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def finishTable6 : Table := eval% capTable (Fast.boundary.map fun k => address (Fast.view 14 k)) true finishTable5
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private def finishRule6 := capCheck finishTable5 true
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem finishOK6 : finishTable6.all finishRule6 = true := by
  apply capChunks_sound finishTable6 finishRule6 4
  (repeat' apply And.intro) <;> (try simp only [CapChunks]) <;> decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem finishSound6 : CapSound finishTable6 (finish 11 2) :=
  cap_sound _ _ _ true finishSound5 finishOK6
end MoharBridge
namespace Procedural

open SwitchTransfer SwitchTransfer.Fast MoharBridge

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def capAgreement (k : Nat) : Bool :=
  let s := view 14 k
  let a := c6.find k
  (blocks 7 (address s) == s) && a.isSome &&
    (a == finishTable6.find (address s))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem capAgreement_all : Fast.boundary.all capAgreement = true := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem cap_agrees (k : Nat) (hk : k ∈ Fast.boundary) :
    finish 11 2 (view 14 k) = fcap6 k := by
  have holds := List.all_eq_true.mp capAgreement_all k hk
  change ((blocks 7 (address (view 14 k)) == view 14 k) && (c6.find k).isSome &&
    (c6.find k == finishTable6.find (address (view 14 k)))) = true at holds
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at holds
  obtain ⟨⟨decode,v,hv⟩, same⟩ := holds
  have sym := finishSound6 _ _ (same ▸ hv)
  rw [decode] at sym
  exact sym.symm.trans (cs6 _ _ hv)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def symbolicLayers (n : Nat) : State → Int := (layer 11 2)^[n] (finish 11 2)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem compact_recur (n : Nat) (k : Nat) (hk : k ∈ Fast.boundary) :
    symbolicLayers n (view 14 k) = CompPlain.recur n k := by
  induction n generalizing k with
  | zero => exact cap_agrees k hk
  | succ n ih =>
    have anchor : Anchor Fast.boundary (symbolicLayers n) (CompPlain.lift Fast.boundary (CompPlain.recur n)) := by
      intro a ha
      have div : (16*a)/16 = a := by omega
      have mod : (16*a)%16 = 0 := by omega
      rw [CompPlain.lift, div, mod, if_pos ⟨rfl,ha⟩]
      exact ih a ha
    have present := List.all_eq_true.mp CompPlain.boundaryPresent k hk
    simp only [Bool.and_eq_true,Bool.not_eq_true',Option.isSome_iff_exists] at present
    obtain ⟨v,hv⟩ := present.1.2
    change ((layer 11 2)^[n+1] (finish 11 2)) (view 14 k) =
      runSpokes 14 (CompPlain.lift Fast.boundary (CompPlain.recur n)) k
    rw [Function.iterate_succ_apply', ← suffix_layer]
    exact (certified14 k v (Nat.ne_of_beq_eq_false present.1.1) hv).2 _ _ anchor

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem raw_recur : (raw 11 2 48 : Int) = CompPlain.recur 48 12935430914 := by
  have atRoot : view 14 12935430914 = root := by decide +kernel
  have member : 12935430914 ∈ Fast.boundary := by decide +kernel
  have agree := compact_recur 48 _ member
  rw [atRoot] at agree
  exact agree

end Procedural

end

section
namespace SwitchProfile

section
variable {F L K : Type} [Fintype K] [DecidableEq K] [AddCommGroup K]

/-- The three labels traverse the base of a triangle, enter its apex and leave its apex. -/
abbrev Edges (F L : Type) (r : Nat) := F ⊕ (L × Fin r × Fin 3)

noncomputable def localLaws {r : Nat} (x : Edges F L r → K) (a : F → K) (t : L → K) : Prop :=
  (∀ e, x (.inl e) = a e) ∧ ∀ l i,
    let current (j : Fin 3) := x (.inr (l,i,j))
    current 0 ≠ 0 ∧ current 1 ≠ 0 ∧ current 2 = current 1 ∧ current 0 + current 1 = t l

noncomputable def options (t : K) := ((Finset.univ : Finset K).erase 0).erase t

theorem mem_options (t x : K) : x ∈ options t ↔ x ≠ 0 ∧ x ≠ t := by
  simp [options, and_comm]

theorem optionCount (t : K) : (options t).card =
    if t = 0 then Fintype.card K - 1 else Fintype.card K - 2 := by
  by_cases h : t = 0
  · subst t; simp [options]
  · have h' : t ∈ ((Finset.univ : Finset K).erase 0) := by simp [h]
    simp [options,h,Finset.card_erase_of_mem h',Nat.sub_sub]

noncomputable def coordinates {r : Nat} (a : F → K) (t : L → K) :
    {x : Edges F L r → K // localLaws x a t} ≃ ((l : L) → Fin r → ↥(options (t l))) where
  toFun f l i := ⟨f.val (.inr (l,i,0)), (mem_options ..).2
    ⟨(f.property.2 l i).1, by
      obtain ⟨_,h,_,eq⟩ := f.property.2 l i
      intro bad
      dsimp only at eq
      rw [bad] at eq
      exact h (add_eq_left.mp eq)⟩⟩
  invFun y :=
    ⟨(fun e => match e with
      | .inl i => a i
      | .inr (l,i,j) => if j = 0 then (y l i).val else t l - (y l i).val), by
      refine ⟨fun _ => rfl, fun l i => ?_⟩
      obtain ⟨hn,ht⟩ := (mem_options ..).1 (y l i).property
      simpa using And.intro hn (And.intro (sub_ne_zero.mpr (Ne.symm ht))
        (And.intro (rfl : t l - (y l i).val = t l - (y l i).val)
          (show (y l i).val + (t l - (y l i).val) = t l by abel)))⟩
  left_inv f := by
    apply Subtype.ext
    funext e
    rcases e with e | ⟨l,i,j⟩
    · exact (f.property.1 e).symm
    · obtain ⟨_,_,hap,hnet⟩ := f.property.2 l i
      have h : t l - f.val (.inr (l,i,0)) = f.val (.inr (l,i,1)) := by
        rw [← hnet, add_sub_cancel_left]
      fin_cases j
      · rfl
      · exact h
      · exact h.trans hap.symm
  right_inv y := by funext l i; apply Subtype.ext; rfl

/-- This counts all compatible currents on the actual labelled cells at once. -/
theorem fixedNetCount [Fintype L] (r : Nat) (a : F → K) (t : L → K) :
    Nat.card {x : Edges F L r → K // localLaws x a t} =
      ∏ l : L, (if t l = 0 then Fintype.card K-1 else Fintype.card K-2)^r := by
  classical
  rw [Nat.card_congr (coordinates a t), Nat.card_eq_fintype_card, Fintype.card_pi]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, optionCount]

end
section
variable {F L K : Type}

/-- Conservation at every junction propagates the net from the first segment to the last. -/
theorem net_constant {r : Nat} (net : Fin (r+1) → K)
    (junction : ∀ i : Fin r, net i.succ = net i.castSucc) (i : Fin (r+1)) :
    net i = net 0 := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => exact (junction i).trans ih

end
section
variable {F L K : Type} [Fintype K] [DecidableEq K] [AddCommGroup K]

variable {V : Type} [DecidableEq V]

noncomputable def flux (u v z : V) (t : K) : K :=
  (if u = z then t else 0) - (if v = z then t else 0)

end
section
variable {F L K : Type} [AddCommGroup K]
variable {V : Type} [DecidableEq V]

theorem triangleFlux (u v w z : V) (direct via t : K) (h : direct + via = t) :
    flux u v z direct + flux u w z via + flux w v z via = flux u v z t := by
  subst t
  by_cases hu : u=z <;> by_cases hv : v=z <;> by_cases hw : w=z <;> simp [flux, hu, hv, hw] <;> abel

end
section
variable {F L K : Type} [AddCommGroup K]
variable {V : Type} [DecidableEq V]

theorem chainFlux (joint : Nat → V) (z : V) (t : K) (r : Nat) :
    ∑ i ∈ Finset.range r, flux (joint i) (joint (i+1)) z t = flux (joint 0) (joint r) z t := by
  induction r with
  | zero => simp [flux]
  | succ r ih => rw [Finset.sum_range_succ,ih]; unfold flux; abel

end
section
variable {F L K : Type} [Fintype K] [DecidableEq K] [AddCommGroup K]
variable {V : Type} [DecidableEq V]

noncomputable def chainEnds {r : Nat} (fixed : F → V × V) (joint : L → Nat → V) (top : L → Fin r → V) :
    Edges F L r → V × V
  | .inl e => fixed e
  | .inr (l,i,j) =>
    if j = 0 then (joint l i.val,joint l (i.val+1)) else
    if j = 1 then (joint l i.val,top l i) else (top l i,joint l (i.val+1))

end
section
variable {F L K : Type} [AddCommGroup K]
variable {V : Type} [DecidableEq V]

theorem bankFlux [Fintype F] [Fintype L] (r : Nat) (fixed : F → V × V)
    (joint : L → Nat → V) (top : L → Fin r → V) (x : Edges F L r → K)
    (a : F → K) (t : L → K) (laws : localLaws x a t) (z : V) :
    (∑ e, flux (chainEnds fixed joint top e).1 (chainEnds fixed joint top e).2 z (x e)) =
    (∑ e, flux (fixed e).1 (fixed e).2 z (a e)) +
      ∑ l, flux (joint l 0) (joint l r) z (t l) := by
  rw [Fintype.sum_sum_type]
  simp only [chainEnds,laws.1,Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [← chainFlux (joint l) z (t l) r, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨_,_,hap,hnet⟩ := laws.2 l i
  simpa [Fin.sum_univ_succ,hap,add_assoc] using
    triangleFlux (joint l i) (joint l (i.val+1)) (top l i) z _ _ _ hnet

end
end SwitchProfile


namespace SwitchBound
open OMA.S_opg_half_integral_flow_polynomial_values

/-- Uniform bound directly from the pinned edge-subset polynomial. -/
theorem flowBound {V E : Type} [Fintype V] [Fintype E] (ends : E → Sym2 V) :
    |flowPoly ends (11/2)| ≤ (16:ℝ)^Fintype.card E := by
  classical
  let m := Fintype.card E
  have term (a : Finset E) :
      |(-1:ℝ)^(m-a.card) * (11/2)^(a.card + Nat.card (spanning ends a).ConnectedComponent - Fintype.card V)| ≤
        (8:ℝ)^m := by
    have hc : Nat.card (spanning ends a).ConnectedComponent ≤ Fintype.card V := by
      rw [← Nat.card_eq_fintype_card]
      apply Nat.card_le_card_of_surjective (spanning ends a).connectedComponentMk
      exact SimpleGraph.ConnectedComponent.forall.mpr (fun v => ⟨v,rfl⟩)
    have ha : a.card ≤ m := Finset.card_le_univ a
    have he : a.card + Nat.card (spanning ends a).ConnectedComponent - Fintype.card V ≤ m := by omega
    rw [abs_mul,abs_pow,abs_pow]
    norm_num only [abs_neg, abs_one, one_pow, one_mul]
    exact (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 11/2) (by norm_num : (11/2:ℝ) ≤ 8) _).trans
      (pow_le_pow_right₀ (by norm_num) he)
  unfold flowPoly
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ (Finset.univ : Finset E).powerset, (8:ℝ)^m :=
      Finset.sum_le_sum fun a _ => term a
    _ = _ := by simp [m,← mul_pow]; norm_num

noncomputable def repeats := 180000
noncomputable def y : ℝ := (7/9)^repeats

theorem tailBudget : (2:ℝ)^9604 * 16^12321 * y < 1 := by
  have h : (7/9:ℝ)^3 ≤ 1/2 := by norm_num
  have scaled : y ≤ (1/2:ℝ)^60000 := by
    change (7/9:ℝ)^(3*60000) ≤ _
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) h _
  have hp : (2:ℝ)^9604 * 16^12321 = 2^58888 := by
    rw [show (16:ℝ) = 2^4 by norm_num, ← pow_mul, ← pow_add]
  rw [hp]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left scaled (by positivity))
  rw [one_div,inv_pow,← div_eq_mul_inv,div_lt_one (by positivity)]
  exact pow_lt_pow_right₀ (by norm_num) (by decide)

/-- Bound the entire normalized positive-excess tail at once. -/
theorem supportTail {L : Type} [Fintype L] (size : Fintype.card L = 9604)
    (d : Nat) (v : Finset L → ℝ)
    (bound : ∀ s, |v s| ≤ (16:ℝ)^12321) :
    |∑ s ∈ ((Finset.univ : Finset L).powerset.filter fun s => d < s.card),
      y^(s.card-d) * v s| < 1 := by
  classical
  let S := (Finset.univ : Finset L).powerset.filter (fun s => d < s.card)
  have hy : 0 ≤ y := by unfold y; positivity
  have hy1 : y ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have localBound (s : Finset L) (hs : s ∈ S) :
      |y^(s.card-d) * v s| ≤ y*(16:ℝ)^12321 := by
    have hd : d < s.card := (Finset.mem_filter.mp hs).2
    have monot : y^(s.card-d) ≤ y^1 :=
      pow_le_pow_of_le_one hy hy1 (by omega)
    rw [abs_mul, abs_of_nonneg (pow_nonneg hy _)]
    exact mul_le_mul (by simpa using monot) (bound s) (abs_nonneg _) hy
  have hc : S.card ≤ 2^9604 := by
    calc
      _ ≤ (Finset.univ : Finset L).powerset.card := Finset.card_le_card (Finset.filter_subset ..)
      _ = _ := by simp [size]
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s ∈ S, y*(16:ℝ)^12321 := Finset.sum_le_sum localBound
    _ = (S.card : ℝ) * (y*16^12321) := by simp
    _ ≤ (2:ℝ)^9604 * (y*16^12321) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hy (by positivity))
      exact_mod_cast hc
    _ = (2:ℝ)^9604 * 16^12321 * y := by ring
    _ < 1 := tailBudget

theorem supportSign {L : Type} [Fintype L] (size : Fintype.card L = 9604)
    (d : Nat) (v : Finset L → ℝ) (bound : ∀ s, |v s| ≤ (16:ℝ)^12321)
    (low : ∀ s : Finset L, s.card < d → v s = 0)
    (lead : ∑ s ∈ ((Finset.univ : Finset L).powerset.filter fun s => s.card = d), v s < -1) :
    ∑ s ∈ (Finset.univ : Finset L).powerset, y^s.card * v s < 0 := by
  classical
  let all := (Finset.univ : Finset L).powerset
  have he : ∑ s ∈ all, y^s.card * v s = y^d *
      (∑ s ∈ all.filter (fun s => s.card = d), v s +
       ∑ s ∈ all.filter (fun s => d < s.card), y^(s.card-d) * v s) := by
    rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rcases lt_trichotomy s.card d with h | h | h
    · simp [low s h]
    · simp [h]
    · simp only [if_neg (Nat.ne_of_gt h), if_pos h, zero_add]
      rw [← mul_assoc,← pow_add,Nat.add_sub_of_le h.le]
  change ∑ s ∈ all, y^s.card * v s < 0
  rw [he]
  apply mul_neg_of_pos_of_neg (pow_pos (by unfold y; positivity) _)
  have ht := (abs_lt.mp (supportTail size d v bound)).2
  dsimp [all] at *
  linarith

theorem supportFlowBound {V E : Type} [Fintype V] [Fintype E] (ends : E → Sym2 V)
    (m : Fintype.card E ≤ 12321) : |flowPoly ends (11/2)| ≤ (16:ℝ)^12321 :=
  (flowBound ends).trans (pow_le_pow_right₀ (by norm_num) m)

end SwitchBound

namespace Mohar

/-- Edge labels distinguish parallel edges. Equal endpoints describe a loop. -/
structure Graph (V E : Type) where
  ends : E → V × V

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The simple graph used solely for reachability in the spanning subgraph on A. -/
noncomputable def Graph.spanning (G : Graph V E) (A : Finset E) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e ∈ A, G.ends e = (u, v) ∨ G.ends e = (v, u)
  symm := ⟨by
    rintro u v ⟨hne, e, he, h⟩
    exact ⟨hne.symm, e, he, h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable instance (G : Graph V E) (A : Finset E) : DecidableRel (G.spanning A).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧
    ∃ e ∈ A, G.ends e = (u, v) ∨ G.ends e = (v, u)))

/-- Cycle rank of the selected edges, counting isolated vertices among the components. -/
noncomputable def Graph.nullity (G : Graph V E) (A : Finset E) : ℕ :=
  A.card + Fintype.card (G.spanning A).ConnectedComponent - Fintype.card V

/-- The signed spanning-subgraph expansion evaluated in the coefficient ring. -/
noncomputable def flowPoly {R : Type} [CommRing R] (G : Graph V E) (q : R) : R :=
  ∑ A ∈ (Finset.univ : Finset E).powerset,
    (-1 : R) ^ (Fintype.card E - A.card) * q ^ G.nullity A


end Mohar
namespace MoharBridge
open Finset

section
variable {V E K : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  [AddCommGroup K] [Fintype K] [DecidableEq K]

/-- The listed orientation is used for both incidence sums, including loops. -/
noncomputable def conserved (g : Mohar.Graph V E) (x : E → K) : Prop :=
  ∀ v, (∑ e, if (g.ends e).1 = v then x e else 0) =
       (∑ e, if (g.ends e).2 = v then x e else 0)

noncomputable def flows (g : Mohar.Graph V E) : Finset (E → K) := by
  classical exact univ.filter (conserved g)

noncomputable def supportedCount (g : Mohar.Graph V E) (A : Finset E) : ℤ := by
  classical exact ∑ x ∈ flows (K := K) g, if ∀ e ∉ A, x e = 0 then 1 else 0

noncomputable def nonzeroCount (g : Mohar.Graph V E) : ℤ := by
  classical exact ∑ x ∈ flows (K := K) g, if ∀ e, x e ≠ 0 then 1 else 0

end
section
variable {V E K : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  [AddCommGroup K] [DecidableEq K]

private theorem support_expansion (x : E → K) :
    (if ∀ e, x e ≠ 0 then (1 : ℤ) else 0) =
      ∑ A ∈ (univ : Finset E).powerset, (-1 : ℤ)^(Fintype.card E - A.card) *
        (if ∀ e ∉ A, x e = 0 then 1 else 0) := by
  classical
  let z (e : E) : ℤ := if x e = 0 then 1 else 0
  have hz (e : E) : (if x e ≠ 0 then (1 : ℤ) else 0) = 1 + -z e := by
    by_cases h : x e = 0 <;> simp [z,h]
  rw [← Fintype.prod_boole, Finset.prod_congr rfl (fun e _ => hz e),
    Finset.prod_add]
  apply Finset.sum_congr rfl
  intro A hA
  simp only [prod_const_one, one_mul, prod_neg, z, Finset.prod_boole,
    card_sdiff_of_subset (mem_powerset.mp hA), card_univ, mem_sdiff, mem_univ, true_and]

end
section
variable {V E K : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
  [AddCommGroup K] [Fintype K] [DecidableEq K]

/-- Inclusion-exclusion restricts a conserved assignment to nonzero currents
on every edge. This step applies to the actual edge-labelled graph type. -/
theorem nonzero_eq_signed_supports (g : Mohar.Graph V E) :
    nonzeroCount (K := K) g = ∑ A ∈ (univ : Finset E).powerset,
      (-1 : ℤ)^(Fintype.card E - A.card) * supportedCount (K := K) g A := by
  classical
  unfold nonzeroCount supportedCount
  simp_rw [support_expansion (K := K)]
  rw [sum_comm]
  simp only [mul_sum]

end
section
variable {V E K : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  [AddCommGroup K] [Fintype K] [DecidableEq K]

theorem nonzero_eq_flowPoly_of_support_counts (g : Mohar.Graph V E)
    (rankCount : ∀ A, supportedCount (K := K) g A = (Fintype.card K : ℤ)^g.nullity A) :
    nonzeroCount (K := K) g = Mohar.flowPoly g (Fintype.card K : ℤ) := by
  rw [nonzero_eq_signed_supports]
  simp only [rankCount, Mohar.flowPoly]


end
end MoharBridge
namespace MoharBridge
section
open Finset
open scoped Classical



section
variable {I J L K : Type} [AddCommGroup K]

/-- Send each entry to its image index and add entries with the same image. -/
private noncomputable def push [Fintype I] [DecidableEq J] (f : I → J) : (I → K) →+ (J → K) where
  toFun x := ∑ i, (Pi.single (M := fun _ => _)) (f i) (x i)
  map_zero' := by simp
  map_add' x y := by simp [Pi.single_add, Finset.sum_add_distrib]

private theorem push_apply [Fintype I] [DecidableEq J] (f : I → J) (x : I → K) (j : J) :
    push f x j = ∑ i, if f i = j then x i else 0 := by
  change (∑ i, (Pi.single (M := fun _ => _)) (f i) (x i)) j = _
  simp only [Finset.sum_apply, Pi.single_apply, eq_comm]

private theorem push_single [Fintype I] [DecidableEq I] [DecidableEq J]
    (f : I → J) (i : I) (k : K) :
    push f ((Pi.single (M := fun _ => _)) i k) = (Pi.single (M := fun _ => _)) (f i) k := by
  change (∑ j, (Pi.single (M := fun _ => _)) (f j) ((Pi.single (M := fun _ => _)) i k j)) = _
  rw [Fintype.sum_eq_single i]
  · simp
  · intro j hj
    simp [Pi.single_eq_of_ne hj]

private theorem push_comp [Fintype I] [Fintype J] [DecidableEq J] [DecidableEq L]
    (f : J → L) (h : I → J) (x : I → K) :
    push f (push h x) = push (f ∘ h) x := by
  change push f (∑ i, (Pi.single (M := fun _ => _)) (h i) (x i)) = _
  rw [map_sum]
  simp only [push_single]
  rfl

variable {V E : Type} [DecidableEq V] [DecidableEq E] (g : Mohar.Graph V E) (A : Finset E)

private theorem extend_apply (x : A → K) (e : E) :
    push ((↑) : A → E) x e = if h : e ∈ A then x ⟨e, h⟩ else 0 := by
  rw [push_apply]
  by_cases h : e ∈ A
  · rw [dif_pos h, Fintype.sum_eq_single (⟨e, h⟩ : A)]
    · simp
    · exact fun i hi => if_neg (fun he => hi (Subtype.ext he))
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro i _
    exact if_neg (fun he : (i : E) = e => h (he ▸ i.property))

private noncomputable def incidence : (A → K) →+ (V → K) :=
  push (fun e : A => (g.ends e).1) - push (fun e : A => (g.ends e).2)

private theorem edge_mem (e : A) (k : K) :
    (Pi.single (M := fun _ => _)) (g.ends e).1 k - (Pi.single (M := fun _ => _)) (g.ends e).2 k ∈ (incidence g A).range := by
  refine ⟨(Pi.single (M := fun _ => _)) e k, ?_⟩
  simp [incidence, push_single]

private theorem path_mem {u v : V} (h : (g.spanning A).Reachable u v) (k : K) :
    (Pi.single (M := fun _ => _)) u k - (Pi.single (M := fun _ => _)) v k ∈ (incidence g A).range := by
  obtain ⟨walk⟩ := h
  induction walk with
  | nil => simp
  | @cons u w v adj _ ih =>
    have step : (Pi.single (M := fun _ => _)) u k - (Pi.single (M := fun _ => _)) w k ∈ (incidence g A).range := by
      obtain ⟨_, e, he, forward | backward⟩ := adj
      · simpa [forward] using edge_mem g A ⟨e, he⟩ k
      · simpa [backward] using (incidence (K := K) g A).range.neg_mem (edge_mem g A ⟨e, he⟩ k)
    simpa using (incidence (K := K) g A).range.add_mem step ih

end
section
variable {I J L K : Type} [AddCommGroup K]
variable {V E : Type} [DecidableEq V] (g : Mohar.Graph V E) (A : Finset E)

private theorem ends_component (e : A) :
    (g.spanning A).connectedComponentMk (g.ends e).1 =
      (g.spanning A).connectedComponentMk (g.ends e).2 := by
  by_cases h : (g.ends e).1 = (g.ends e).2
  · rw [h]
  · apply SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
    exact ⟨h, e, e.property, Or.inl rfl⟩

end
section
variable {I J L K : Type} [AddCommGroup K]
variable {V E : Type} [DecidableEq V] [DecidableEq E] (g : Mohar.Graph V E) (A : Finset E)

variable [Fintype V]

/-- Transport to one representative in each component realizes every demand
whose component sums vanish. -/
private theorem incidence_range :
    (incidence (K := K) g A).range = (push (g.spanning A).connectedComponentMk).ker := by
  let comp := (g.spanning A).connectedComponentMk
  let root : (g.spanning A).ConnectedComponent → V := Quot.out
  have section_eq (c : (g.spanning A).ConnectedComponent) : comp (root c) = c := Quot.out_eq _
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    change push comp (push (fun e : A => (g.ends e).1) x -
      push (fun e : A => (g.ends e).2) x) = 0
    rw [map_sub, push_comp, push_comp, sub_eq_zero]
    exact congrArg (fun f : A → _ => push f x) (funext (ends_component g A))
  · intro y hy
    have hy0 : push comp y = 0 := hy
    have hz : (∑ v, (Pi.single (M := fun _ => _)) (root (comp v)) (y v)) = 0 := by
      change push (root ∘ comp) y = 0
      rw [← push_comp, hy0, map_zero]
    have each (v : V) : (Pi.single (M := fun _ => _)) v (y v) - (Pi.single (M := fun _ => _)) (root (comp v)) (y v) ∈
        (incidence g A).range :=
      path_mem g A (SimpleGraph.ConnectedComponent.exact (section_eq (comp v)).symm) _
    simpa only [Finset.sum_sub_distrib, Finset.univ_sum_single, hz, sub_zero] using
      (incidence (K := K) g A).range.sum_mem (fun v (_ : v ∈ univ) => each v)

private theorem count_of_balance {q a v m : ℕ} (hq : 0 < q) (hm : 0 < m)
    (h : q ^ a = q ^ v * m) : m = q ^ (a - v) := by
  by_cases hv : v ≤ a
  · apply Nat.eq_of_mul_eq_mul_left (pow_pos hq v)
    rw [← h, ← pow_add, show v + (a - v) = a by omega]
  · have hl : q ^ v * m ≤ q ^ v * 1 := by
      rw [← h, mul_one]
      exact Nat.pow_le_pow_right hq (by omega)
    have hm' := Nat.le_of_mul_le_mul_left hl (pow_pos hq v)
    simp [show a - v = 0 by omega, show m = 1 by omega]

variable [Fintype E] [Fintype K]

private theorem kernel_card :
    Nat.card (incidence (K := K) g A).ker = (Fintype.card K) ^ g.nullity A := by
  let C := (g.spanning A).ConnectedComponent
  let comp := (g.spanning A).connectedComponentMk
  let root : C → V := Quot.out
  let D := incidence (K := K) g A
  let S := push (K := K) comp
  have onto : Function.Surjective S := by
    intro z
    refine ⟨push root z, ?_⟩
    change push comp (push root z) = z
    rw [push_comp, show comp ∘ root = id from funext (fun c => Quot.out_eq c)]
    exact Finset.univ_sum_single z
  have hD := D.ker.card_eq_card_quotient_mul_card_addSubgroup
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange D).toEquiv,
    show D.range = S.ker from incidence_range g A] at hD
  have hS := S.ker.card_eq_card_quotient_mul_card_addSubgroup
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective S onto).toEquiv] at hS
  have balance : Nat.card K ^ (A.card + Nat.card C) = Nat.card K ^ Nat.card V * Nat.card D.ker := calc
    _ = Nat.card (A → K) * Nat.card (C → K) := by
      rw [pow_add, Nat.card_fun, Nat.card_fun, Nat.card_eq_finsetCard]
    _ = Nat.card (V → K) * Nat.card D.ker := by rw [hD, hS]; ac_rfl
    _ = _ := by rw [Nat.card_fun]
  simpa only [Mohar.Graph.nullity, Nat.card_eq_fintype_card, C, D] using
    count_of_balance Nat.card_pos Nat.card_pos balance

end
section
variable {I J L K : Type} [AddCommGroup K]
variable {V E : Type} [DecidableEq V] [DecidableEq E] (g : Mohar.Graph V E) (A : Finset E)
variable [Fintype E]

private theorem conserved_extend (x : A → K) :
    conserved g (push ((↑) : A → E) x) ↔ x ∈ (incidence g A).ker := by
  have atEnds (y : E → K) : conserved g y ↔
      push (fun e => (g.ends e).1) y = push (fun e => (g.ends e).2) y := by
    simp only [funext_iff, push_apply, conserved]
  rw [atEnds, push_comp, push_comp]
  exact sub_eq_zero.symm

end
section
variable {I J L K : Type} [AddCommGroup K]
variable {V E : Type} [DecidableEq V] [DecidableEq E] (g : Mohar.Graph V E) (A : Finset E)
variable [Fintype E] [Fintype K]
variable [DecidableEq K]

private theorem count_eq_kernel :
    supportedCount (K := K) g A = (Nat.card (incidence (K := K) g A).ker : ℤ) := by
  let S := (flows (K := K) g).filter (fun x => ∀ e ∉ A, x e = 0)
  have memS (x : E → K) : x ∈ S ↔ conserved g x ∧ ∀ e ∉ A, x e = 0 := by
    simp [S, flows]
  let extend (x : (incidence (K := K) g A).ker) : S :=
    ⟨push ((↑) : A → E) x.val, (memS _).2
      ⟨(conserved_extend g A _).2 x.property, fun e he => by simp [extend_apply, he]⟩⟩
  have bij : Function.Bijective extend := by
    constructor
    · intro x y h
      apply Subtype.ext
      funext e
      have := congrArg (fun s : S => s.val e.val) h
      simpa [extend, extend_apply, e.property] using this
    · intro y
      obtain ⟨hy, hs⟩ := (memS _).1 y.property
      let x : A → K := fun e => y.val e
      have hext : push ((↑) : A → E) x = y.val := by
        funext e
        by_cases he : e ∈ A <;> simp [extend_apply, x, he, hs]
      exact ⟨⟨x, (conserved_extend g A x).1 (hext ▸ hy)⟩, Subtype.ext hext⟩
  have hc := (Nat.card_congr (Equiv.ofBijective extend bij)).trans (Nat.card_eq_finsetCard S)
  rw [supportedCount, Finset.sum_boole]
  exact_mod_cast hc.symm

end
section
variable {I J L K : Type} [AddCommGroup K]
variable {V E : Type} [DecidableEq V] [DecidableEq E] (g : Mohar.Graph V E) (A : Finset E)
variable [Fintype V]
variable [Fintype E] [Fintype K]
variable [DecidableEq K]

/-- The support count for any finite labelled graph and finite abelian current group. -/
theorem supportedCount_eq_card_pow_nullity :
    supportedCount (K := K) g A = (Fintype.card K : ℤ) ^ g.nullity A := by
  rw [count_eq_kernel, kernel_card, Nat.cast_pow]


end
end
end MoharBridge

namespace LeafFlow
open OMA.S_opg_half_integral_flow_polynomial_values
open scoped Polynomial

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

noncomputable def unordered (G : Mohar.Graph V E) (e : E) := s((G.ends e).1,(G.ends e).2)

theorem spanning_eq (G : Mohar.Graph V E) (a : Finset E) :
    spanning (unordered G) a = G.spanning a := by
  ext u v
  change (u ≠ v ∧ ((∃ e ∈ a, unordered G e = s(u,v)) ∨ (∃ e ∈ a, unordered G e = s(v,u)))) ↔ _
  rw [← Sym2.eq_swap (a:=u) (b:=v),or_self]
  have h (e : E) : unordered G e = s(u,v) ↔ G.ends e = (u,v) ∨ G.ends e = (v,u) :=
    Sym2.mk_eq_mk_iff (p := G.ends e) (q := (u,v))
  simp only [h,Mohar.Graph.spanning]

theorem value_eq (G : Mohar.Graph V E) (q : ℝ) :
    flowPoly (unordered G) q = Mohar.flowPoly G q := by
  simp only [flowPoly,Mohar.flowPoly,Mohar.Graph.nullity,spanning_eq,Nat.card_eq_fintype_card]

theorem counts {K : Type} [Fintype K] [DecidableEq K] [AddCommGroup K] (G : Mohar.Graph V E) :
    ((MoharBridge.nonzeroCount (K:=K) G : ℤ) : ℝ) = flowPoly (unordered G) (Fintype.card K) := by
  rw [MoharBridge.nonzero_eq_flowPoly_of_support_counts (K:=K) G
    (fun A => MoharBridge.supportedCount_eq_card_pow_nullity (K:=K) G A),value_eq]
  simp [Mohar.flowPoly]

end LeafFlow

namespace SwitchGraph
open Relation

abbrev Base := Fin 2728
abbrev Fixed := Fin 2717
abbrev Link := Fin 9604
abbrev Cell := Fin 180000
abbrev Vertex := Base ⊕ (Link × (Fin 179999 ⊕ Cell))
abbrev Edge := Fixed ⊕ (Link × Cell × Fin 3)
abbrev Skel := Fin 3403

noncomputable def vtx (i : Nat) : Base := Fin.ofNat _ i
noncomputable def port (s b j : Nat) := 1356 + (2*s+b)*14+j
noncomputable def contact (e : Fixed) : Nat × Nat :=
  let i := e.val
  if i < 672 then (2*i, 2*i+1)
  else if i < 1343 then (2*(i-672), 2*(i-672)+2)
  else if i = 1343 then (1342,1350)
  else if i < 2688 then
    let j := (i-1344)/2
    if i%2 = 0 then (port (j/14) 1 (j%14), 2*j+1)
    else (2*j+1, port (j/14+1) 0 (j%14))
  else if i < 2702 then (1344+(i-2688)/3, port 0 0 (i-2688))
  else if i = 2702 then (1348, 0)
  else if i = 2703 then (1350, port 48 1 0)
  else if i < 2714 then (1351+(i-2704)/2, port 48 1 (i-2703))
  else (1349, port 48 1 (i-2703))

noncomputable def fixedEnds (e : Fixed) : Base × Base := ((contact e).map vtx vtx)
noncomputable def start (l : Link) : Base := vtx (port (l.val/196) 0 (l.val%196/14))
noncomputable def finish (l : Link) : Base := vtx (port (l.val/196) 1 (l.val%14))
noncomputable def matched (j : Nat) : Link := Fin.ofNat _ ((j/14)*196 + 15*(j%14))

noncomputable def skel (e : Skel) : Base × Base :=
  if h : e.val < 2717 then fixedEnds ⟨e.val,h⟩ else
  let l := matched (e.val-2717)
  (start l,finish l)

noncomputable def joint (l : Link) (i : Nat) : Vertex :=
  if i = 0 then .inl (start l) else if h : i ≤ 179999 then
    .inr (l, .inl ⟨i-1, by omega⟩) else .inl (finish l)

noncomputable def apex (l : Link) (i : Cell) : Vertex := .inr (l,.inr i)
noncomputable def pair : Edge → Vertex × Vertex
  | .inl e => (fixedEnds e).map Sum.inl Sum.inl
  | .inr (l,i,j) =>
    if j.val = 0 then (joint l i, joint l (i+1)) else
    if j.val = 1 then (joint l i, apex l i) else (apex l i, joint l (i+1))
noncomputable def ends (e : Edge) : Sym2 Vertex := s((pair e).1, (pair e).2)

noncomputable def Oriented {V E : Type} (ar : E → V × V) (a b : V) := ∃ i, ar i = (a,b)
abbrev Path {V E : Type} (ar : E → V × V) := ReflTransGen (Oriented ar)

theorem towards {V E : Type} (ar : E → V × V) (root : V)
    (rank : V → Nat) (pick : V → E)
    (ok : ∀ v, v ≠ root → (ar (pick v)).1 = v ∧ rank (ar (pick v)).2 < rank v)
    (v : V) : Path ar v root := by
  induction h : rank v using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases hv : v = root
    · exact hv ▸ ReflTransGen.refl
    · obtain ⟨head, drop⟩ := ok v hv
      exact ReflTransGen.head ⟨pick v, Prod.ext head rfl⟩
        (ih _ (h ▸ drop) _ rfl)

theorem reversePath {V E : Type} (ar : E → V × V) {a b}
    (h : Path (fun i => (ar i).swap) a b) : Path ar b a := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨e, he⟩ := step
    exact .head ⟨e, by simpa using congrArg Prod.swap he⟩ ih

noncomputable def orient (e : Skel) : Base × Base :=
  if Nat.testBit 0x56abb555bffdaaadffed556fff6aab7ffb555bffdaaadffed556fff6aab7ffb555bffdaaadffed556fff6aab7ffb555bffdaaadffed556fff6aab7ffb555bffdaaadff6d576feb6afb7d5b5fdbaadbfedd56bff5db6aa552db5d9e6666e79ddddde7bbbbb9e7777779eeeeee79ddddde7bbbbb9e7777779eeeeee79ddddde7bbbbb9e7777779eeeeee79ddddde7bbbbb9e7777779eeeeee79ddddde7bbbbb9e7777779eeeeee79ddddde7bbbbb9e7777779eeeeee79ddddde7bbbbb9e7777779eeeeee79ddddde7bbbbb9e7777779eeeeee79ddddde7bbbbb9e7777679eeeede79dddb9e7bbb779e776ee79eeddde79dbbb9e7b77779e7eeee79bdddde67efbed9b56aab555b555aaadaaad556d556aab6aab555b555aaadaaad556d556aab6aab555b555aaadaaad556d556aab6aab555b555aaadaaad556d556aab6aab555b555aaadaa6d556d4b6aab695b555b2adaaaf557ab65ad556aab6aab555b555aaadaaad556d556aab6aab555b555aaadaaad556d556aab6aab555b555aaadaaad556d556aab6aab555b555aaadaaad556d556aab6aab555b54daaada96d556d2b6aab655b555aaad56ca e.val then (skel e).swap else skel e

private def hintBook : Nat := 0xff9022a00400308ffe02fff0200702006360060c00408ff4080030cff404004040082000c18006340011c002080020200102fff1c002040063a0063c00338070e002aa80a8e0012e0038e0054a8

private def unpackHints (codes literals : Nat) : Nat := Id.run do
  let mut data := #[]
  let mut rest := literals
  let mut word := 0
  for i in [:5456] do
    let c := (codes >>> (5*i)) &&& 31
    let entry := hintBook >>> (20*(c-1))
    let x := if c = 0 then rest &&& 4095 else
      (data[i-(entry &&& 255)]! + (entry >>> 8)) &&& 4095
    if c = 0 then rest := rest >>> 12
    data := data.push x
    word := word ||| (x <<< (12*i))
  return word

private noncomputable def outHints : Nat := eval% unpackHints 0x5a92a5a8255b16a0956a0956a0956a095600152f0142100a8508682086820840208642599210942158425084820848208482084820092208422014210888608886088860888608482084210942108486204862048620486088860882508422094822088220882208822048620425084210942120821208212082120882208210882508422218222182221822208212082108425084212188121881218812182221822094210882520882208822088221881218810942108425084820848208482208822088208422094210888608886088860848208482084210942108486204862048608886088860882508422094822088220882204862048620425084210942120821208212088220882208210882508422218222182220821208212082108425084212188121881218222182221822094210882520882208822188121881218810942108425084820848220882208822088208422094210888608886084820848208482084210942108486204860888608886088860882508422094822088220486204862048620425084210942120821208822088220882208210882508422218222082120821208212082108425084212188121822218222182221822094210882520882218812188121881218810942108425084822088220882208822088208422094210888608482084820848208482084210942108486088860888608886088860882508422094822048620486204862048620425084210942120882208822088220882208210882508422208212082120821208212082108425084212182221822218222182221822094210882521881218812188121881218810942108425208822088220882208822088208422094210848208482084820848208482084210942108886088860888608886088860882508422084862048620486204862048620425084210948220882208822088220882208210882509421208212082120821208212082108425084222182221822218222182221822094210842121881218812188121881218810942108825208822088220882208822088208422084250848208482084820848208482084210942108886088860888608886088860882509421084862048620486204862048620425084220948220882208822088220882208210842109421208212082120821208212082108825084222182221822218222182221822084250842121881218812188121881218810942108825208822088220882208822088209421084250848208482084820848208482084220942108886088860888608886088860842109421084862048620486204862048608825084220948220882208822088220882204250842109421208212082120821208212082108825084222182221822218222182220821084250842121881218812188121881218220942108825208822088220882208822188109421084250848208482084820848220882084220942108886088860888608886084820842109421084862048620486204860888608825084220948220882208822088220486204250842109421208212082120821208822082108825084222182221822218222082120821084250842121881218812188121822218220942108825208822088220882218812196109421084250848208482084822088220805084220942108886088860888608482085e508421094210848620486204860888608a2108825084220948220882208822048658481084250842109421208212082120882a14820942108825084222182221822208217942109421084250842121881218812182288422084220942108825208822088221961205e2084210942108425084820848220805208060882508422094210888608886085e508566204250842109421084862048608be1088022082108825084220948220882584817882120821084250842109421208210148201822218220942108825084222182279421598812188109421084250842121881f8422008822088208422094210882520882205e20848208482084210942108425085e020ac608886088860882508422094210962f0856620486204862042508421094215996108ac22088220882208210882508425c88027a8217a821788217e021084250856678961b3c25a3c228bc228bc250882109722cbe225856d584215b56158573780215cde05b561b168aa1425a2a850140a8bc25cab2f8b3855cdea5cdea5cdea5cde05b5737a9737d160a2a8fa2a2fa2a2fa2a2fcb32acbe2acbe315b56d5b56d5b56d5b56d5cd2a5cd205b560a2a8aa2a8aa2a8aa280c0292fca92fcb38a5cdf85b5737e16d5cde05b5737a9737d160e2bf80300afe00c02be00334a7ab4a680000000d0372d400000000d000000000cc03454151e0842509425d84020842509425098220882209822088220982208822098220882209822088220842208425094250842220882218822088221882208822188220882218822088221882084250942508422084250942509822088220982208822098220882209822088220982208822084220842509425084222088221882208822188220882218822088221882208822188208425094250842208425094250982208822098220882209822088220982208822098220882208422084250942508422208822188220882218822088221882208822188220882218820842509425084220842509425098220882209822088220982208822098220882209822088220842208425094250842220882218822088221882208822188220882218822088221882084250942508422084250942509822088220982208822098220882209822088220982208822084220842509425084222088221882208822188220882218822088221882208822188208425094250842208425094250982208822098220882209822088220982208822098220882208422084250942508422208822188220882218822088221882208822188220882218820842509425084220842509425098220882209822088220982208822098220882209822088220842208425094250842220882218822088221882208822188220882218822088221882084250942508422084250942509822088220982208822098220882209822088220982208822084220842509425084222088221882208822188220882218822088221882208822188208425094250842208425094250982208822098220882209822088220982208822098220882208422084250942508422208822188220882218822088221882208822188220882218820842509425084220842509425098220882209822088220982208822098220882209822088220842208425094250842220882218822088221882208822188220882218822088221882084250942508422084250942509822088220982208822098220882209822088220982208822084220842509425084222088221882208822188220882218822088221882208822188208425094250842208425094250982208822098220882209822088220982208822098220882208422084250942508422208822188220882218822088221882208822188220882218820842509425084220842509425098220882209822088220982208822098220882209822088220842208425094250842220882218822088221882208822188220882218822088221882084250942508422084250942509822088220982208822098220882209822088220982208822084220842509425084222088221882208822188220882218822088221882208822188208425094250842208425094250982208822098220882209822088220982208822098220882208422084250942508422208822188220882218822088221882208822188220882218820842509425084220842509425098220882209822088220982208822098220882209822088220842208425094250842220882218822088221882208822188220882218822088221882084250942508422084250942509822088220982208822098220882209822088220e02509425084220842509425084222088221882208822188220882218822088221882208820842208425094250842208425094250982208822098220882209822088220dc2509425084250942508422084250942508422208822188220882218822088221882208820842208822084220842509425084220842509425098220882209822088220802509425609be2188208425094250842208425094250842220882218822088221882208820842208822098220882208422084250942508422084250942509822088220c42509425609be2188220882218820842509425084220842509425084222088221882208820842208822098220882209822088220842208425094250842208425094250802509425609be2188220882218822088221882084250942508422084250942585e05616c508425094250dc250942509822088220c422094250842508425094258460539a0260a0a615beb46c5616c50842563aceb5ecc64812dc4053e20c09435862053c60c63a0eb02c563ace3c60c63a0e3de0c63a0e3de0c63a0e3e20c65615802153de0c63a0e3f60c63a0eb46cc63aceb46cc63ace85e0c63aceb5ecc65415d80153c50c63a0e3f50c63a0ed838c63beedc78c65415de015dc78c64815d8000b638c6540a639aeddc0c639bed834c60000 0xa8f7057057056e770870826d1b91cd1ce15f173174af10aeaccac90d80e1abf578aad55c08a093aa354002707503008aa86039a81003a9d703a996c16cda9070853f703a9b01f028a8b031a8803aa85004a7f7076545e80d50e059558108756709255d02407402d54f08900703603e542000000000
private noncomputable def inHints : Nat := eval% unpackHints 0x3956a41460389255a8625a8625a862400623850a404053852181461c1461014610146118862404e2495613886618866188661886619861414e148605384621846218462184621886618905584e2494e21886218862188621846218501914e1484e6184661846618466188621890138925584e2198621986219862184661850538521814e118861188611886119862198624156138925388621886218862188611886140645385213986119861198611886218862404e2495613886618866188661986119861414e148605384621846218462188661886618905584e2494e21886218862184621846218501914e1484e6184661846618862188621890138925584e2198621986218466184661850538521814e118861188611986219862198624156138925388621886218861188611886140645385213986119861188621886218862404e2495613886618866198611986119861414e148605384621846218866188661886618905584e2494e21886218462184621846218501914e1484e6184661886218862188621890138925584e2198621846618466184661850538521814e118861198621986219862198624156138925388621886118861188611886140645385213986118862188621886218862404e2495613886619861198611986119861414e148605384621886618866188661886618905584e2494e21846218462184621846218501914e1484e6188621886218862188621890138925584e2184661846618466184661850538521814e1198621986219862198621986241561389e5188611886118861188611886140645385a13886218862188621886218862404e2495213986119861198611986119861414e140605388661886618866188661886618905584e2384621846218462184621846218501914e1494e2188621886218862188621890138945484e6184661846618466184661850538501584e2198621986219862198621986249521814e1188611886118861188611886148645389253886218862188621886218862404e2385213986119861198611986119861d14e1495613886618866188661886618866189e548605384621846218462184621846218541584e2494e21886218862188621886218901914e1484e6184661846618466184661840538925584e2198621986219862198621986238521814e118861188611886118861188614156138925388621886218862188621886240645385213986119861198611986119861404e2495613886618866188661886618866414e148605384621846218462184621846218905584e2494e21886218862188621886218501914e1484e6184661846618466184661890138925584e2198621986219862198621850538521814e118861188611886118861198624156138925388621886218862188621886140645385213986119861198611986118862404e2495613886618866188661886619861414e148605384621846218462184621886618905584e2494e21886218862188621846218501914e1484e6184661846618466188621890138925584e2198621986219862184661850538521814e118861188611886119862198624156138925388621886218862188611886140645385213986119861198611886218925404e2495613886618866188661986119921414e148605384621846218462188661896118905584e2494e21886218862184621862518501914e1484e6184661846618862494624950138925584e2198621986218466484614850538521814e118861188611986248462584e2415613892538862188621886149461894e140645385213986119861189251886638925404e2495613886618866199211846238521414e148605384621846218921188e27896138905584e2494e21886218525184e6a862538501914e1484e61846649462198e2518e24950138925584e21986248461188e1488e14850538521814e11886148462389e238922584e24156138925388624946139b2139921d14e140645385213986118866389663896638925404e2495613952c18462385823864238521414e148605387aa188e2788e2508e2489613892548585488e2184e6c84e6504e6487453852191581498e15cce55cce2518e2580e54896139522598e2d28e1628e1508e1944e1487453852f808e1395ea395c53a9253946a580e54a9204b0e53b72d3b5cd3b52d3b52fd44ed4bd314b4e03a9737a97352973429606314a4cd2a581943cd8aa4dca54f4a44e516354f4a92f4a9a03a9ea3a98a428ea6290c3a9534a9207b0e03b7253b58d434ed6350d3cd0a4bd31034e07a9607b1ea581ec7a9607b1ea5cdea581f4fa818531aad614c6ab40531aa5a9aae00004b16d1b52d035e01800000000034001999d18505415a538465388e2414e538505188621846218862184621886218462188621846218862184623852241505385053a8e2398e218462198621846219862184621986218462198621846a415a538465388e2414e538505188621846218862184621886218462188621846218862184623852241505385053a8e2398e218462198621846219862184621986218462198621846a415a538465388e2414e538505188621846218862184621886218462188621846218862184623852241505385053a8e2398e218462198621846219862184621986218462198621846a415a538465388e2414e538505188621846218862184621886218462188621846218862184623852241505385053a8e2398e218462198621846219862184621986218462198621846a415a538465388e2414e538505188621846218862184621886218462188621846218862184623852241505385053a8e2398e218462198621846219862184621986218462198621846a415a538465388e2414e538505188621846218862184621886218462188621846218862184623852241505385053a8e2398e218462198621846219862184621986218462198621846a415a538465388e2414e538505188621846218862184621886218462188621846218862184623852241505385053a8e2398e218462198621846219862184621986218462198621846a415a538465388e2414e538505188621846218862184621886218462188621846218862184623852241505385053a8e2398e218462198621846219862184621986218462198621846a415a538465388e2414e538505188621846218862184621886218462188621846218862184623852241505385053a8e2398e218462198621846219862184621986218462198621846a415a538465388e2414e538505188621846218862184621886218462188621846218862184623852241505385053a8e2398e218462198621846219862184621986218462198621846a415a538465388e2414e538505188621846218862184621886218462188621846218862184623852241505385053a8e2398e218462198621846219862184621986218462198621846a415a538465388e2414e538505188621846218862184621886218462188621846218862184623852241505385053a8e2398e218462198621846219862184621986218462198621846a415a538465388e2414e538505188621846218862184621886218462188621846218862184623852241505385053a8e2398e218462198621846219862184621986218462198621846a415a538465388e2414e538505188621846218862184621886218462188621846218862184623852241505385053a8e2398e218462198621846219862184621986218462198621846a415a538465388e2414e538505188621846218862184621886218462188621846218862184623852241505385053a8e2398e2184621986218462198621846219862184621986218462415a538465388e2414e53850518862184621886218462188621846218862184621886e184623852241505385053a8e2398e2184621986218462198621846219862184721986218462415a538465388e2414e5385051886218462188621846218862184621886e184624150e186053852241505385053a8e2398e2184621986218462198621847219862184621846218462195a538545388e2414e538505188621846218862184621887e1846241505185051950e386053852241505385053a8e2398e218462198621847e19862184621846218862386023dcea195a538545388e2414e538505188621846218872184624150518505398e2384e2414e5384e53852241505385053a8e2398e218462198621846218462188623860238a02399023dd02195a538545388e2414e53850518862184624150518505398e2384e2398e2388e2414e5384e53852241505385053a8e2398e21846e18462188623856238a02385c240902399023dd02195a538545388e2414e5385051c91518505398e2384e23a8e2384e2380e2388e2414e5384e5385224150238505398e5384e51b90e38605395653de05609c538502409023a90539905415a5384ec615c53890239902384e53a8e5384e53a8fd3c4ec3b8ee380ec394e5454f53a8e53c50a4490e3a90e385b23c78c3b80e3c60c63a1d3ddcc4390e3dd0c4550e3a9153c5154390e3dd0c4490e3a90e3a9123f5ec63a0e8838c639dd3f4ec639aec000c655ce639ce3c5d24390e3dd0c639b2ddf8c6381ddc40c655d5639aedc40c601c0655b59e2755026c639aeddf4c603fe00000 0xa99a900d60d50d50735be59e59857958457a55d560aab00354155855254c542009aa3a9e006a800d3a8fa9c001a8e020a89017a8600e005a815dd5a300c57156901500602401b0072a6549001008540000000
noncomputable def hint (rev : Bool) (v : Base) : Nat :=
  ((if rev then outHints else inHints) >>> (24*v.val)) &&& 0xffffff

noncomputable def dir (rev : Bool) (e : Skel) := if rev then (orient e).swap else orient e
noncomputable def parent (rev : Bool) (v : Base) : Skel := Fin.ofNat _ (Nat.land (hint rev v) 4095)
noncomputable def rank (rev : Bool) (v : Base) := Nat.shiftRight (hint rev v) 12

noncomputable def vertexOK (rev : Bool) (v : Base) : Bool :=
  v == 0 || (let e := dir rev (parent rev v)
             e.1 == v && Nat.blt (rank rev e.2) (rank rev v))

/-- Each leaf covers a small consecutive interval. Internal nodes are conjunctions
of independently proved leaves, so reduction never builds the full table. -/
private noncomputable def Pages (test : Nat → Bool) (lo width : Nat) : Nat → Prop
  | 0 => checkN test lo width = true
  | d+1 => Pages test lo width d ∧ Pages test (lo + width * 2^d) width d

private theorem pages_sound {test : Nat → Bool} {lo width d : Nat} (h : Pages test lo width d)
    (i : Nat) (hi : i < width * 2^d) : test (lo+i) = true := by
  induction d generalizing lo i with
  | zero => exact checkN_sound _ _ _ h i (by simpa using hi)
  | succ d ih =>
    have size : i < width * 2^d + width * 2^d := by
      simpa only [pow_succ, Nat.mul_two, Nat.mul_add] using hi
    by_cases left : i < width * 2^d
    · exact ih h.1 i left
    · have right := ih h.2 (i - width * 2^d) (by omega)
      rwa [show lo + width * 2^d + (i - width * 2^d) = lo+i by omega] at right

private theorem checkN_of_forall (test : Nat → Bool) (lo n : Nat)
    (h : ∀ i < n, test (lo+i) = true) : checkN test lo n = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact Bool.and_eq_true_iff.mpr ⟨h n (by omega), ih (fun i hi => h i (by omega))⟩

noncomputable def both (i : Nat) := vertexOK false (vtx i) && vertexOK true (vtx i)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checked : checkN both 0 2728 = true := by
  have cert : Pages both 0 86 5 := by (repeat' apply And.intro) <;> simp only [Pages] <;> decide +kernel
  exact checkN_of_forall _ _ _ (fun i hi => pages_sound cert i (lt_of_lt_of_le hi (by decide)))

theorem strong (u v : Base) : Path orient u v := by
  have tree (rev : Bool) (a : Base) : Path (dir rev) a 0 := by
    apply towards _ _ (rank rev) (parent rev) _ a
    intro x hx
    have ht := checkN_sound both 0 2728 checked x.val x.isLt
    simp only [Nat.zero_add, both] at ht
    have hxv : vtx x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
    rw [hxv, Bool.and_eq_true] at ht
    have h : vertexOK rev x = true := by cases rev <;> tauto
    simpa [vertexOK, hx] using h
  exact (tree false u).trans (reversePath orient (tree true v))

abbrev Walk (p : Edge → Prop) := ReflTransGen (fun a b => ∃ e, p e ∧ ends e = s(a,b))

theorem flip {p a b} (w : Walk p a b) : Walk p b a := by
  induction w with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨e,he,hab⟩ := step
    exact .head ⟨e,he, hab.trans Sym2.eq_swap⟩ ih

theorem edgeWalk {p : Edge → Prop} (e : Edge) (he : p e) : Walk p (pair e).1 (pair e).2 :=
  .single ⟨e,he,rfl⟩

theorem along {p : Edge → Prop} (l : Link) (hp : ∀ i : Cell, p (.inr (l,i,0)))
    (n : Nat) (hn : n ≤ 180000) : Walk p (.inl (start l)) (joint l n) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    let i : Cell := ⟨n,by omega⟩
    exact (ih (by omega)).trans (edgeWalk (.inr (l,i,0)) (hp i))

theorem liftEdge {p : Edge → Prop} (i : Skel)
    (hf : ∀ h : i.val < 2717, p (.inl ⟨i.val,h⟩))
    (hl : ∀ l : Link, ∀ j : Cell, p (.inr (l,j,0))) :
    Walk p (.inl (orient i).1) (.inl (orient i).2) := by
  have w : Walk p (.inl (skel i).1) (.inl (skel i).2) := by
    by_cases h : i.val < 2717
    · simpa [skel,h,pair] using edgeWalk (.inl ⟨i.val,h⟩) (hf h)
    · simpa [skel,h,joint] using along (matched (i.val-2717)) (hl _) 180000 (by decide)
  unfold orient
  split
  · exact flip w
  · exact w

theorem baseConn (a b : Base) : Walk (fun _ => True) (.inl a) (.inl b) := by
  have h := strong a b
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨e,he⟩ := step
    have w := liftEdge (p := fun _ => True) e (fun _ => trivial) (fun _ _ => trivial)
    rw [he] at w
    exact ih.trans w

theorem baseBypass (e : Fixed) :
    Walk (· ≠ Sum.inl e) (.inl (fixedEnds e).1) (.inl (fixedEnds e).2) := by
  let i : Skel := ⟨e.val, by have := e.isLt; omega⟩
  let W (a b : Base) := Walk (· ≠ Sum.inl e) (.inl a) (.inl b)
  have cut {b : Base} (h : Path orient (orient i).2 b) :
      W (orient i).2 b ∨ W (orient i).2 (orient i).1 := by
    induction h with
    | refl => exact Or.inl .refl
    | tail _ step ih =>
      obtain h | h := ih
      · obtain ⟨j,hj⟩ := step
        by_cases eq : j = i
        · subst j
          exact Or.inr ((congrArg Prod.fst hj).symm ▸ h)
        · have w := liftEdge (p := (· ≠ Sum.inl e)) j (fun hjv he =>
            eq (Fin.ext (congrArg (fun z : Fixed => z.val) (Sum.inl.inj he)))) (fun _ _ => by simp)
          rw [hj] at w
          exact Or.inl (h.trans w)
      · exact Or.inr h
  have h := (cut (strong (orient i).2 (orient i).1)).elim id id
  change Walk _ (.inl (orient i).2) (.inl (orient i).1) at h
  unfold orient at h
  have hs : skel i = fixedEnds e := by simp [skel,i,e.isLt]
  split at h
  · simpa [hs] using h
  · simpa [hs] using flip h

theorem attach (v : Vertex) : ∃ a : Base, Walk (fun _ => True) (.inl a) v := by
  rcases v with a | ⟨l, i | i⟩
  · exact ⟨a,.refl⟩
  · refine ⟨start l, ?_⟩
    have h := along (p := fun _ => True) l (fun _ => trivial) (i.val+1) (by omega)
    simpa [joint, show i.val+1 ≤ 179999 by omega] using h
  · exact ⟨start l, (along (p := fun _ => True) l (fun _ => trivial) i.val (by omega)).trans
        (edgeWalk (.inr (l,i,1)) trivial)⟩

theorem distinct (l : Link) (i : Cell) {a b : Fin 3} (h : a ≠ b) :
    (Sum.inr (l,i,a) : Edge) ≠ .inr (l,i,b) :=
  fun he => h (congrArg (fun z : Link × Cell × Fin 3 => z.2.2) (Sum.inr.inj he))

theorem bypass (e : Edge) : Walk (· ≠ e) (pair e).1 (pair e).2 := by
  rcases e with e | ⟨l,i,j⟩
  · exact baseBypass e
  · fin_cases j
    · exact (edgeWalk (p := (· ≠ .inr (l,i,0))) (.inr (l,i,1))
        (distinct l i (a:=1) (b:=0) (by decide))).trans
        (edgeWalk (.inr (l,i,2)) (distinct l i (a:=2) (b:=0) (by decide)))
    · exact (edgeWalk (p := (· ≠ .inr (l,i,1))) (.inr (l,i,0))
        (distinct l i (a:=0) (b:=1) (by decide))).trans
        (flip (edgeWalk (.inr (l,i,2)) (distinct l i (a:=2) (b:=1) (by decide))))
    · exact (flip (edgeWalk (p := (· ≠ .inr (l,i,2))) (.inr (l,i,1))
        (distinct l i (a:=1) (b:=2) (by decide)))).trans
        (edgeWalk (.inr (l,i,0)) (distinct l i (a:=0) (b:=2) (by decide)))

theorem eligible : Nonempty Vertex ∧
    (∀ u v : Vertex, ReflTransGen (fun a b => ∃ e, ends e = s(a,b)) u v) ∧
    (∀ (e : Edge) (u v : Vertex), ends e = s(u,v) →
      ReflTransGen (fun a b => ∃ e', e' ≠ e ∧ ends e' = s(a,b)) u v) := by
  refine ⟨⟨.inl 0⟩, ?_, ?_⟩
  · intro u v
    obtain ⟨a,ha⟩ := attach u
    obtain ⟨b,hb⟩ := attach v
    have h := ((flip ha).trans (baseConn a b)).trans hb
    simpa only [true_and] using h
  · intro e u v h
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact bypass e
    · exact flip (bypass e)

end SwitchGraph


namespace SwitchResult
open SwitchGraph
open OMA.S_opg_half_integral_flow_polynomial_values

noncomputable def supportGraph (s : Finset Link) : Mohar.Graph Base (Fixed ⊕ ↥s) where
  ends
    | .inl e => fixedEnds e
    | .inr l => (start l.val,finish l.val)

noncomputable def supportEnds (s : Finset Link) := LeafFlow.unordered (supportGraph s)
noncomputable def value (s : Finset Link) := flowPoly (supportEnds s) (11/2)

end SwitchResult

namespace SwitchCurrent
open SwitchGraph SwitchProfile
variable {K : Type} [AddCommGroup K]

noncomputable def wire (x : Edge → K) (l : Link) (i : Cell) (j : Fin 3) := x (.inr (l,i,j))
noncomputable def outgoing (x : Edge → K) (l : Link) (i : Cell) := wire x l i 0 + wire x l i 1
noncomputable def incoming (x : Edge → K) (l : Link) (i : Cell) := wire x l i 0 + wire x l i 2
noncomputable def fixedVertex (e : Fixed) : Vertex × Vertex := (fixedEnds e).map Sum.inl Sum.inl
noncomputable def graph : Mohar.Graph Vertex Edge := ⟨pair⟩

noncomputable def imbalance (x : Edge → K) (z : Vertex) : K := ∑ e, flux (pair e).1 (pair e).2 z (x e)

theorem conserved_iff (x : Edge → K) : MoharBridge.conserved graph x ↔ ∀ z, imbalance x z = 0 := by
  simp only [MoharBridge.conserved,graph,imbalance,flux,Finset.sum_sub_distrib,sub_eq_zero]
  rfl

theorem three (u v w z : Vertex) (a b c : K) :
    flux u v z a + flux u w z b + flux w v z c =
      (if u = z then a+b else 0) - (if v = z then a+c else 0) +
        (if w = z then c-b else 0) := by
  by_cases hu : u = z <;> by_cases hv : v = z <;> by_cases hw : w = z <;>
    simp [flux,hu,hv,hw] <;> abel

theorem byCell (x : Edge → K) (z : Vertex) : imbalance x z =
    (∑ e : Fixed, flux (fixedVertex e).1 (fixedVertex e).2 z (x (.inl e))) +
    ∑ l : Link, ∑ i : Cell,
      ((if joint l i.val = z then outgoing x l i else 0) -
        (if joint l (i.val+1) = z then incoming x l i else 0) +
        (if apex l i = z then wire x l i 2 - wire x l i 1 else 0)) := by
  unfold imbalance
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type]
  apply congrArg₂ (· + ·)
  · rfl
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro i _
  simpa [Fin.sum_univ_succ,pair,wire,incoming,outgoing,add_assoc] using
    three (joint l i.val) (joint l (i.val+1)) (apex l i) z
      (wire x l i 0) (wire x l i 1) (wire x l i 2)

theorem joint_ne_apex (l : Link) (i : Nat) (l' : Link) (j : Cell) :
    joint l i ≠ apex l' j := by
  by_cases h0 : i=0 <;> by_cases hi : i≤179999 <;> simp [joint,apex,h0,hi]

theorem joint_interior (l l' : Link) (n : Nat) (j : Fin 179999) :
    joint l n = .inr (l',Sum.inl j) ↔ l = l' ∧ n = j.val+1 := by
  by_cases hz : n=0
  · simp [joint,hz]
  by_cases hn : n≤179999
  · simp only [joint,if_neg hz,dif_pos hn,Sum.inr.injEq,Prod.mk.injEq,Sum.inl.injEq,
      Fin.ext_iff]
    omega
  · simp only [joint,if_neg hz,dif_neg hn,Sum.inl_ne_inr,false_iff]
    have := j.isLt
    omega

theorem apexLaw (x : Edge → K) (cons : MoharBridge.conserved graph x) (l : Link) (i : Cell) :
    wire x l i 2 = wire x l i 1 := by
  have h := (conserved_iff x).1 cons (apex l i)
  rw [byCell] at h
  simp only [joint_ne_apex,if_false,sub_zero,zero_add] at h
  simpa [fixedVertex,flux,apex,ite_and,Finset.sum_ite_irrel,sub_eq_zero] using h

theorem junctionLaw (x : Edge → K) (cons : MoharBridge.conserved graph x)
    (l : Link) (j : Fin 179999) : outgoing x l j.succ = incoming x l j.castSucc := by
  have h := (conserved_iff x).1 cons (.inr (l,.inl j))
  rw [byCell] at h
  have forward (i : Cell) : (i.val = j.val+1) ↔ i = j.succ := by simp [Fin.ext_iff]
  have back (i : Cell) : (i.val+1 = j.val+1) ↔ i = j.castSucc := by simp [Fin.ext_iff]
  simp only [joint_interior,forward,back] at h
  simpa [fixedVertex,flux,apex,ite_and,Finset.sum_ite_irrel,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',sub_eq_zero] using h

noncomputable def net (x : Edge → K) (l : Link) := outgoing x l 0
noncomputable def old (x : Edge → K) (e : Fixed) := x (.inl e)

theorem actualLaws (x : Edge → K) (cons : MoharBridge.conserved graph x) (nz : ∀ e, x e ≠ 0) :
    localLaws x (old x) (net x) := by
  refine ⟨fun _ => rfl, fun l i => ⟨nz _, nz _, apexLaw x cons l i, ?_⟩⟩
  apply net_constant (outgoing x l) _ i
  intro j
  exact (junctionLaw x cons l j).trans (by simp only [incoming,outgoing,apexLaw x cons])

noncomputable def baseFlux (a : Fixed → K) (t : Link → K) (v : Base) :=
  (∑ e, flux (fixedEnds e).1 (fixedEnds e).2 v (a e)) +
    ∑ l, flux (start l) (finish l) v (t l)

theorem projected {x : Edge → K} {a : Fixed → K} {t : Link → K} (laws : localLaws x a t)
    (z : Vertex) : imbalance x z = z.elim (baseFlux a t) (fun _ => 0) := by
  have hp : chainEnds fixedVertex joint apex = pair := by
    funext e
    rcases e with e | ⟨l,i,j⟩
    · rfl
    · fin_cases j <;> rfl
  have h := bankFlux 180000 fixedVertex joint apex x a t laws z
  rw [hp] at h
  cases z <;> simpa [imbalance,baseFlux,fixedVertex,joint,flux] using h

abbrev Actual (K : Type) [AddCommGroup K] :=
  {x : Edge → K // MoharBridge.conserved graph x ∧ ∀ e, x e ≠ 0}
abbrev Summary (K : Type) [AddCommGroup K] :=
  {p : (Fixed → K) × (Link → K) // (∀ e, p.1 e ≠ 0) ∧ ∀ v, baseFlux p.1 p.2 v = 0}

noncomputable def summaryOf (f : Actual K) : Summary K :=
  ⟨(old f.val,net f.val),fun e => f.property.2 (.inl e),fun v =>
    (projected (actualLaws f.val f.property.1 f.property.2) (.inl v)).symm.trans
      ((conserved_iff _).1 f.property.1 (.inl v))⟩

theorem recover (s : Summary K) (x : Edge → K) (h : localLaws x s.val.1 s.val.2) :
    MoharBridge.conserved graph x ∧ ∀ e, x e ≠ 0 := by
  constructor
  · apply (conserved_iff _).2
    rintro (v|v)
    · exact (projected h (.inl v)).trans (s.property.2 v)
    · exact projected h (.inr v)
  · rintro (e|⟨l,i,j⟩)
    · rw [h.1 e]; exact s.property.1 e
    · obtain ⟨h0,h1,h2,_⟩ := h.2 l i
      fin_cases j
      · exact h0
      · exact h1
      · exact fun bad => h1 (h2.symm.trans bad)

noncomputable def fibreEquiv : Actual K ≃ (s : Summary K) × {x : Edge → K // localLaws x s.val.1 s.val.2} where
  toFun f := ⟨summaryOf f, f.val, actualLaws _ f.property.1 f.property.2⟩
  invFun f := ⟨f.2.val,recover f.1 f.2.val f.2.property⟩
  left_inv _ := rfl
  right_inv f := by
    rcases f with ⟨⟨⟨a,t⟩,valid⟩,⟨x,h⟩⟩
    have ha : old x = a := funext h.1
    have ht : net x = t := funext fun l => (h.2 l 0).2.2.2
    subst a
    subst t
    rfl

open scoped Classical in
theorem actualCount [Fintype K] [DecidableEq K] :
    Nat.card (Actual K) = ∑ s : Summary K, ∏ l : Link,
      (if s.val.2 l = 0 then Fintype.card K-1 else Fintype.card K-2)^180000 := by
  classical
  rw [Nat.card_congr (fibreEquiv (K:=K)),Nat.card_eq_fintype_card,Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Nat.card_eq_fintype_card]
  exact fixedNetCount _ _ _

end SwitchCurrent

namespace SwitchExpansion
open SwitchGraph SwitchCurrent SwitchResult SwitchProfile
open OMA.S_opg_half_integral_flow_polynomial_values
open scoped Polynomial

set_option maxRecDepth 4000 in
abbrev NZ {V E K : Type} [DecidableEq V] [Fintype E] [AddCommGroup K]
    (g : Mohar.Graph V E) := {x : E → K // MoharBridge.conserved g x ∧ ∀ e, x e ≠ 0}

set_option maxRecDepth 4000 in
theorem nzCard {V E K : Type} [Fintype V] [Fintype E] [Fintype K]
    [DecidableEq V] [DecidableEq E] [DecidableEq K] [AddCommGroup K] (g : Mohar.Graph V E) :
    (Nat.card (NZ (K:=K) g) : ℝ) = flowPoly (LeafFlow.unordered g) (Fintype.card K) := by
  classical
  rw [← LeafFlow.counts (K:=K) g]
  have eq : (Nat.card (NZ (K:=K) g) : ℤ) = MoharBridge.nonzeroCount (K:=K) g := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    simp [MoharBridge.nonzeroCount,MoharBridge.flows,Finset.sum_boole,Finset.filter_filter]
  exact_mod_cast eq

variable {K : Type} [AddCommGroup K] [DecidableEq K]

set_option maxRecDepth 4000 in
noncomputable def support (s : Summary K) : Finset Link := Finset.univ.filter fun l => s.val.2 l ≠ 0
set_option maxRecDepth 4000 in
noncomputable def restrictX (a : Fixed → K) (t : Link → K) (A : Finset Link) : Fixed ⊕ ↥A → K :=
  Sum.elim a (fun l => t l.val)
set_option maxRecDepth 4000 in
noncomputable def extendX (A : Finset Link) (x : Fixed ⊕ ↥A → K) (l : Link) : K :=
  if h : l ∈ A then x (.inr ⟨l,h⟩) else 0

set_option maxRecDepth 4000 in
theorem supportFlux (A : Finset Link) (x : Fixed ⊕ ↥A → K) :
    MoharBridge.conserved (supportGraph A) x ↔ ∀ v, baseFlux (fun e => x (.inl e)) (extendX A x) v = 0 := by
  have eq (v : Base) :
      (∑ l : Link, flux (start l) (finish l) v (extendX A x l)) =
        ∑ l : ↥A, flux (start l.val) (finish l.val) v (x (.inr l)) := by
    rw [← Finset.sum_subset A.subset_univ (f := fun l => flux (start l) (finish l) v (extendX A x l))
      (fun l _ hn => by simp [extendX,hn,flux])]
    rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro l _
    simp [extendX,l.property]
  simp only [baseFlux]
  simp_rw [eq]
  simp only [MoharBridge.conserved,Fintype.sum_sum_type,flux,Finset.sum_sub_distrib]
  apply forall_congr'
  intro v
  change (_ + _ = _ + _) ↔ _ - _ + (_ - _) = 0
  have bal (a b c d : K) : a+c=b+d ↔ (a-b)+(c-d)=0 := by
    rw [show (a-b)+(c-d)=(a+c)-(b+d) by abel,sub_eq_zero]
  exact bal _ _ _ _

set_option maxRecDepth 4000 in
noncomputable def bySupport (A : Finset Link) :
    {s : Summary K // support s = A} ≃ NZ (K:=K) (supportGraph A) where
  toFun f := by
    obtain ⟨s,h⟩ := f
    have good (l : Link) : l ∈ A ↔ s.val.2 l ≠ 0 := by simp [← h,support]
    let x := restrictX s.val.1 s.val.2 A
    have extEq : extendX A x = s.val.2 := by
      funext l
      by_cases hl : l ∈ A
      · simp [extendX,x,restrictX,hl]
      · simpa [extendX,hl] using (not_ne_iff.mp (hl ∘ (good l).2)).symm
    refine ⟨x,(supportFlux A x).2 ?_,?_⟩
    · rw [extEq]; exact s.property.2
    · rintro (e|l)
      · exact s.property.1 e
      · exact (good l.val).1 l.property
  invFun f := by
    let s : Summary K := ⟨(fun e => f.val (.inl e),extendX A f.val),
      fun e => f.property.2 (.inl e),(supportFlux A f.val).1 f.property.1⟩
    refine ⟨s,?_⟩
    ext l
    by_cases hl : l ∈ A <;> simp [s,support,extendX,hl,f.property.2]
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext l
      change extendX A (restrictX f.val.val.1 f.val.val.2 A) l = _
      by_cases hl : l ∈ A
      · simp [extendX,restrictX,hl]
      · have hz : f.val.val.2 l = 0 := by simpa [← f.property,support] using hl
        simp [extendX,hl,hz]
  right_inv f := by
    apply Subtype.ext
    funext e
    rcases e with e|l
    · rfl
    · change extendX A f.val l.val = _
      simp [extendX,l.property]

set_option maxRecDepth 4000 in
noncomputable def weight {R : Type} [CommRing R] (A : Finset Link) (q : R) :=
  (q-1)^(180000*(9604-A.card)) * (q-2)^(180000*A.card)

set_option maxRecDepth 4000 in
theorem countSupport [Fintype K] (s : Summary K) (n : Nat) (hn : Fintype.card K = n+3) :
    (∏ l : Link, (if s.val.2 l = 0 then Fintype.card K-1 else Fintype.card K-2)^180000 : Nat) =
      (n+2)^(180000*(9604-(support s).card)) * (n+1)^(180000*(support s).card) := by
  classical
  rw [← Finset.prod_sdiff (support s).subset_univ]
  apply congrArg₂ (· * ·)
  · have hc : (Finset.univ \ support s).card = 9604-(support s).card := by simp [Finset.card_sdiff_of_subset]
    rw [← hc,pow_mul,← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro l hl
    have hz : s.val.2 l = 0 := by simpa [support] using (Finset.mem_sdiff.mp hl).2
    simp [hz,hn]
  · rw [pow_mul,← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro l hl
    have hz : s.val.2 l ≠ 0 := by simpa [support] using hl
    simp [hz,hn]

set_option maxRecDepth 4000 in
theorem finiteExpansion (n : Nat) :
    flowPoly ends (n+3) = ∑ A : Finset Link,
      weight A ((n:ℝ)+3) * flowPoly (supportEnds A) (n+3) := by
  classical
  let K := ZMod (n+3)
  have hc : Fintype.card K = n+3 := ZMod.card _
  have hg := nzCard (K:=K) graph
  change (Nat.card (Actual K) : ℝ) = flowPoly ends (Fintype.card K) at hg
  rw [hc,Nat.cast_add,Nat.cast_ofNat] at hg
  rw [← hg,actualCount,Nat.cast_sum]
  let w (A : Finset Link) := weight A ((n:ℝ)+3)
  have hw (s : Summary K) :
      ((∏ l : Link, (if s.val.2 l = 0 then Fintype.card K-1 else Fintype.card K-2)^180000 : Nat) : ℝ) =
      w (support s) := by
    rw [countSupport s n hc]
    push_cast
    simp [w,weight,show (n:ℝ)+3-1=n+2 by ring,show (n:ℝ)+3-2=n+1 by ring]
  simp_rw [hw]
  rw [← Finset.sum_fiberwise' Finset.univ support w]
  apply Finset.sum_congr rfl
  intro A _
  have ha := nzCard (K:=K) (supportGraph A)
  change _ = flowPoly (supportEnds A) _ at ha
  rw [hc,Nat.cast_add,Nat.cast_ofNat] at ha
  rw [← ha,← Nat.card_congr (bySupport (K:=K) A),Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp only [Finset.sum_const,nsmul_eq_mul]
  exact mul_comm _ _

set_option maxRecDepth 4000 in
noncomputable def P : ℝ[X] := Mohar.flowPoly graph Polynomial.X
set_option maxRecDepth 4000 in
noncomputable def Q : ℝ[X] := ∑ A : Finset Link, weight A Polynomial.X * Mohar.flowPoly (supportGraph A) Polynomial.X
set_option maxRecDepth 4000 in
theorem evalFlow {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Mohar.Graph V E) (t : ℝ) : (Mohar.flowPoly G (Polynomial.X : ℝ[X])).eval t =
      flowPoly (LeafFlow.unordered G) t := by
  rw [LeafFlow.value_eq]
  change Polynomial.evalRingHom t (Mohar.flowPoly G Polynomial.X) = _
  simp [Mohar.flowPoly]
set_option maxRecDepth 4000 in
theorem ep (t : ℝ) : P.eval t = flowPoly ends t := evalFlow graph t
set_option maxRecDepth 4000 in
theorem evalQ (t : ℝ) : Q.eval t = ∑ A : Finset Link, weight A t * flowPoly (supportEnds A) t := by
    change Polynomial.evalRingHom t _ = _
    have g (A : Finset Link) : (Mohar.flowPoly (supportGraph A) (Polynomial.X : ℝ[X])).eval t =
        flowPoly (supportEnds A) t := by
      exact evalFlow (supportGraph A) t
    simp only [Q,weight,map_sum,map_mul,map_pow,map_sub,map_one,map_ofNat,Polynomial.eval_X,
      Polynomial.coe_evalRingHom,g]
set_option maxRecDepth 4000 in
theorem continuePoly (f g : ℝ[X]) (h : ∀ n : Nat, f.eval ((n:ℝ)+3) = g.eval ((n:ℝ)+3)) : f = g := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hinj : Function.Injective (fun n : Nat => (n : ℝ)+3) := by
      intro m n h; exact_mod_cast add_right_cancel h
    apply (Set.infinite_range_of_injective hinj).mono
    rintro _ ⟨n,rfl⟩
    exact h n

set_option maxRecDepth 4000 in
theorem realExpansion (q : ℝ) :
    flowPoly ends q = ∑ A : Finset Link, weight A q * flowPoly (supportEnds A) q := by
  have h := continuePoly P Q (fun n => (ep _).trans ((finiteExpansion n).trans (evalQ _).symm))
  exact (ep q).symm.trans ((congrArg (Polynomial.eval q) h).trans (evalQ q))

set_option maxRecDepth 4000 in
theorem normalized :
    flowPoly ends (11/2) = (9/2:ℝ)^(180000*9604) *
      ∑ A ∈ (Finset.univ : Finset Link).powerset, SwitchBound.y^A.card * value A := by
  classical
  have algebra (n k r : Nat) (hk : k ≤ n) :
      (9/2:ℝ)^(r*(n-k)) * (7/2:ℝ)^(r*k) =
        (9/2:ℝ)^(r*n) * ((7/9:ℝ)^r)^k := by
    have w : (7/2:ℝ)^r = (9/2:ℝ)^r * (7/9:ℝ)^r := by
      rw [← mul_pow]; norm_num
    calc
      _ = ((9/2:ℝ)^r)^(n-k) * (((9/2:ℝ)^r)^k * ((7/9:ℝ)^r)^k) := by
        rw [pow_mul,pow_mul,w,mul_pow]
      _ = _ := by rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hk,pow_mul]
  rw [realExpansion,Finset.mul_sum]
  have hu : (Finset.univ : Finset Link).powerset = Finset.univ := by ext; simp
  rw [hu]
  apply Finset.sum_congr rfl
  intro A _
  rw [← mul_assoc]
  apply congrArg (· * value A)
  simpa only [weight,SwitchBound.y,SwitchBound.repeats,show (11/2:ℝ)-1=9/2 by norm_num,show (11/2:ℝ)-2=7/2 by norm_num] using
    algebra 9604 A.card 180000 (by simpa only [Fintype.card_fin] using Finset.card_le_univ A)

end SwitchExpansion

namespace SwitchResult
open OMA.S_opg_half_integral_flow_polynomial_values SwitchGraph

noncomputable def leadingSum :=
  ∑ s ∈ ((Finset.univ : Finset Link).powerset.filter fun s => s.card = 686), value s

theorem absoluteBound (s : Finset Link) : |value s| ≤ (16:ℝ)^12321 := by
  apply SwitchBound.supportFlowBound
  have h := Finset.card_le_univ s
  simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe] at *
  omega

end SwitchResult

open Finset (univ sum_congr mul_sum mem_univ mem_filter sum_sub_distrib sum_add_distrib sum_comm sum_mul sum_filter card_univ)
open List (finRange perm_cons_erase map_congr_left mem_cons_of_mem nodup_flatten get_mem mem_flatten nodup_cons mem_toFinset count_cons perm_iff_count mem_cons_self)
open Function (Injective Embedding iterate_succ_apply')
open Fintype (sum_prod_type sum_sum_type sum_eq_single card_fin)
open Polynomial (evalRingHom)

namespace SwitchSupport

open Finset

theorem polynomialContinuation (p q : Polynomial ℚ) (start : ℕ)
    (count : ∀ n : ℕ, p.eval ((n : ℚ) + start) = q.eval ((n : ℚ) + start)) : p = q := by
  have injective : Injective (fun n : ℕ => (n : ℚ) + start) := by
    intro a b h
    exact_mod_cast add_right_cancel h
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective injective).mono
  rintro _ ⟨n, rfl⟩
  exact count n

end SwitchSupport

namespace SwitchGraph

variable {B F L K : Type} [Fintype F] [Fintype L] [DecidableEq B] [DecidableEq L]
  [AddCommGroup K]

noncomputable def contribution {V : Type} [DecidableEq V] (w v : V) (a : K) : K :=
  if w = v then a else 0

noncomputable def edgeBalance {V : Type} [DecidableEq V] (v : V) (edge : V × V) (a : K) : K :=
  contribution edge.1 v a - contribution edge.2 v a

noncomputable def balance {V E : Type} [DecidableEq V] [Fintype E] (ends : E → V × V)
    (x : E → K) (v : V) : K :=
  ∑ e, edgeBalance v (ends e) (x e)

noncomputable def supportEnds (fixed : F → B × B) (link : L → B × B) (A : Finset L) :
    F ⊕ ↥A → B × B := Sum.elim fixed (link ∘ Subtype.val)

open MoharBridge

variable {B F L : Type} [Fintype B] [Fintype F] [Fintype L]
  [DecidableEq B] [DecidableEq F] [DecidableEq L]

theorem flowCard {V E K : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    [Fintype K] [DecidableEq K] [AddCommGroup K] (ends : E → V × V) :
    (Nat.card {x : E → K // (∀ v, balance ends x v = 0) ∧ ∀ e, x e ≠ 0} : ℤ) =
      Mohar.flowPoly ⟨ends⟩ (Fintype.card K : ℤ) := by
  classical
  let g : Mohar.Graph V E := ⟨ends⟩
  have eq (x : E → K) : (∀ v, balance ends x v = 0) ↔ conserved g x := by
    simp [balance, edgeBalance, contribution, g, conserved, sum_sub_distrib, sub_eq_zero]
  rw [← nonzero_eq_flowPoly_of_support_counts g (fun A => supportedCount_eq_card_pow_nullity g A)]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [eq, nonzeroCount, flows, Finset.sum_boole, Finset.filter_filter]

theorem map_flowPoly {V E R S : Type} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] [CommRing R] [CommRing S] (φ : R →+* S) (g : Mohar.Graph V E) (q : R) :
    φ (Mohar.flowPoly g q) = Mohar.flowPoly g (φ q) := by
  simp only [Mohar.flowPoly, map_sum, map_mul, map_pow, map_neg, map_one]

end SwitchGraph

namespace SwitchGraph.Witness
open Relation

abbrev B := Fin 2728
abbrev F := Fin 2717
abbrev L := Fin 9604

noncomputable def port (switch bank j : Nat) : B :=
  Fin.ofNat 2728 (1356 + (2*switch + bank)*14 + j)

noncomputable def shape : F → B × B := SwitchGraph.fixedEnds

noncomputable def linkEnds (l : L) : B × B :=
  (port (l.val / 196) 0 (l.val / 14 % 14), port (l.val / 196) 1 (l.val % 14))

end SwitchGraph.Witness

namespace SwitchGraph.Witness

open Relation

abbrev LeftIndex := Fin 686

noncomputable def leftPort (i : LeftIndex) : B := port (i.val/14) 0 (i.val%14)

private noncomputable def bankCode (bank : Nat) (v : B) : Nat :=
  if Nat.ble 1356 v.val && ((v.val-1356)/14)%2 == bank then
    14*((v.val-1356)/28) + (v.val-1356)%14 + 1
  else 0

noncomputable def portCode := bankCode 0

private theorem bankCode_port (k s bank j : Nat) (hs : s < 49) (hb : bank < 2) (hj : j < 14) :
    bankCode k (port s bank j) = if bank = k then s*14+j+1 else 0 := by
  have val : (port s bank j).val = 1356+(2*s+bank)*14+j := Nat.mod_eq_of_lt (by omega)
  unfold bankCode
  rw [val, Nat.ble_eq.mpr (by omega : 1356 ≤ 1356+(2*s+bank)*14+j),
    show ((1356+(2*s+bank)*14+j-1356)/14)%2 = bank by omega,
    show 14*((1356+(2*s+bank)*14+j-1356)/28)+(1356+(2*s+bank)*14+j-1356)%14+1 = s*14+j+1 by omega]
  simp

private theorem bankCode_links (e : L) (k : Nat) :
    bankCode k (linkEnds e).1 = (if 0 = k then e.val/14+1 else 0) ∧
    bankCode k (linkEnds e).2 = (if 1 = k then e.val/196*14+e.val%14+1 else 0) := by
  have hs : e.val/196 < 49 := by have := e.isLt; omega
  have idx : e.val/196*14 + e.val/14%14 = e.val/14 := by omega
  exact ⟨(bankCode_port k _ 0 _ hs (by decide) (Nat.mod_lt _ (by decide))).trans (by rw [idx]),
    bankCode_port k _ 1 _ hs (by decide) (Nat.mod_lt _ (by decide))⟩

noncomputable def incident (i : Nat) : F :=
  Fin.ofNat 2717 (if i < 14 then 2688+i else 1344+2*(i-14)+1)

private theorem checkFin {n : Nat} [NeZero n] {p : Fin n → Prop} [DecidablePred p]
    (width d : Nat) (size : n ≤ width * 2^d)
    (cert : SwitchGraph.Pages (fun i => decide (p (Fin.ofNat n i))) 0 width d) : ∀ i, p i := by
  intro i
  have h := SwitchGraph.pages_sound cert i.val (lt_of_lt_of_le i.isLt size)
  have idx : Fin.ofNat n i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simpa only [Nat.zero_add, idx, decide_eq_true_eq] using h

set_option maxHeartbeats 0 in
theorem leftFacts : ∀ i : LeftIndex,
    portCode (leftPort i) = i.val+1 ∧ (shape (incident i.val)).2 = leftPort i := checkFin 86 3 (by decide) (by (repeat' apply And.intro) <;> simp only [Pages] <;> decide +kernel)

set_option maxHeartbeats 0 in
theorem fixedFacts : ∀ e : F,
    portCode (shape e).1 = 0 ∧
      (portCode (shape e).2 = 0 ∨
        (incident (portCode (shape e).2-1)).val = e.val) := checkFin 85 5 (by decide) (by (repeat' apply And.intro) <;> simp only [Pages] <;> decide +kernel)

theorem linkFacts (e : L) :
    portCode (linkEnds e).1 = e.val/14+1 ∧ portCode (linkEnds e).2 = 0 :=
  bankCode_links e 0

noncomputable def leftIndex (e : L) : LeftIndex := ⟨e.val/14, by have := e.isLt; omega⟩

abbrev SupportEdge (A : Finset L) := F ⊕ ↥A

noncomputable def supportShape (A : Finset L) : SupportEdge A → B × B := supportEnds shape linkEnds A

theorem portHead (A : Finset L) (i : LeftIndex) :
    (supportShape A (.inl (incident i.val))).2 = leftPort i :=
  (leftFacts i).2

theorem portNoTail (A : Finset L) (i : LeftIndex) (uncovered : i ∉ A.image leftIndex) :
    ∀ e : SupportEdge A, (supportShape A e).1 ≠ leftPort i := by
  rintro (e | e) eq
  · have code := congrArg portCode eq
    change portCode (shape e).1 = portCode (leftPort i) at code
    rw [(fixedFacts e).1, (leftFacts i).1] at code
    omega
  · have code := congrArg portCode eq
    change portCode (linkEnds e.val).1 = portCode (leftPort i) at code
    rw [(linkFacts e.val).1, (leftFacts i).1] at code
    have hit : leftIndex e.val = i := Fin.ext (by change e.val.val/14 = i.val; omega)
    exact uncovered (Finset.mem_image.mpr ⟨e.val, e.property, hit⟩)

theorem portUniqueHead (A : Finset L) (i : LeftIndex) :
    ∀ e : SupportEdge A, e ≠ .inl (incident i.val) → (supportShape A e).2 ≠ leftPort i := by
  rintro (e | e) different eq
  · have code := congrArg portCode eq
    change portCode (shape e).2 = portCode (leftPort i) at code
    rw [(leftFacts i).1] at code
    obtain zero | same := (fixedFacts e).2
    · omega
    · rw [code, Nat.add_sub_cancel] at same
      exact different (congrArg Sum.inl (Fin.ext same.symm))
  · have code := congrArg portCode eq
    change portCode (linkEnds e.val).2 = portCode (leftPort i) at code
    rw [(linkFacts e.val).2, (leftFacts i).1] at code
    omega

private theorem valueZeroOfEmpty (A : Finset L)
    (emptyFlows : ∀ n : Nat, IsEmpty {x : SupportEdge A → ZMod (n+1) //
      (∀ v, balance (supportShape A) x v = 0) ∧ ∀ e, x e ≠ 0}) (q : ℚ) :
    Mohar.flowPoly ⟨supportShape A⟩ q = 0 := by
  let p : Polynomial ℚ := Mohar.flowPoly ⟨supportShape A⟩ Polynomial.X
  have eval (a : ℚ) : p.eval a = Mohar.flowPoly ⟨supportShape A⟩ a := by
    change (evalRingHom a) _ = _
    have hx : (evalRingHom a) (Polynomial.X : Polynomial ℚ) = a := Polynomial.eval_X
    rw [map_flowPoly, hx]
  have zero : p = 0 := SwitchSupport.polynomialContinuation p 0 1 (by
    intro n
    rw [eval, Polynomial.eval_zero]
    letI := emptyFlows n
    have h := flowCard (K := ZMod (n+1)) (supportShape A)
    rw [Nat.card_of_isEmpty, ZMod.card] at h
    simpa only [Nat.cast_zero, map_zero, map_flowPoly, map_add, map_natCast, map_one,
      Nat.cast_add, Nat.cast_one] using congrArg (Int.castRingHom ℚ) h.symm)
  rw [← eval, zero, Polynomial.eval_zero]

theorem supportValueZero (A : Finset L) (uncovered : ∃ i : LeftIndex, i ∉ A.image leftIndex)
    (q : ℚ) : Mohar.flowPoly ⟨supportShape A⟩ q = 0 := by
  obtain ⟨i, hi⟩ := uncovered
  apply valueZeroOfEmpty
  intro n
  let K := ZMod (n+1)
  let edge : SupportEdge A := .inl (incident i.val)
  let Nonzero := {x : SupportEdge A → K //
    (∀ v, balance (supportShape A) x v = 0) ∧ ∀ e, x e ≠ 0}
  exact (show IsEmpty Nonzero from ⟨fun flow => by
    have h := flow.property.1 (leftPort i)
    have term (e : SupportEdge A) :
        edgeBalance (leftPort i) (supportShape A e) (flow.val e) =
          -(if (supportShape A e).2 = leftPort i then flow.val e else 0) := by
      simp [edgeBalance, contribution, portNoTail A i hi]
    simp only [balance, term, Finset.sum_neg_distrib, neg_eq_zero] at h
    rw [sum_eq_single edge] at h
    · have meets := portHead A i
      change (supportShape A edge).2 = leftPort i at meets
      exact flow.property.2 edge (by simpa [meets] using h)
    · intro e ne
      simp [portUniqueHead A i e ne]⟩)

end SwitchGraph.Witness
namespace SwitchGraph.Witness

open Relation

noncomputable def coefficient (A : Finset L) : ℝ :=
  Mohar.flowPoly ⟨supportShape A⟩ (11/2)

noncomputable def leading : ℝ :=
  ∑ A ∈ (univ : Finset L).powerset.filter (fun A => A.card = 686), coefficient A

end SwitchGraph.Witness
namespace SwitchMatching

variable {S W : Type} [Fintype S] [Fintype W] [DecidableEq S] [DecidableEq W]

abbrev Link (S W : Type) := S × W × W

noncomputable def left (e : Link S W) : S × W := (e.1, e.2.1)
noncomputable def right (e : Link S W) : S × W := (e.1, e.2.2)

noncomputable def matchingEdges (p : S → Equiv.Perm W) : Finset (Link S W) :=
  univ.image (fun a : S × W => (a.1, a.2, p a.1 a.2))

theorem mem_matches (p : S → Equiv.Perm W) (s : S) (u v : W) :
    (s, u, v) ∈ matchingEdges p ↔ v = p s u := by
  constructor
  · intro h
    obtain ⟨⟨s', u'⟩, _, eq⟩ := Finset.mem_image.mp h
    cases eq
    rfl
  · rintro rfl
    exact Finset.mem_image.mpr ⟨(s, u), mem_univ _, rfl⟩

theorem card_matches (p : S → Equiv.Perm W) :
    (matchingEdges p).card = Fintype.card S * Fintype.card W := by
  rw [matchingEdges, Finset.card_image_of_injective, card_univ, Fintype.card_prod]
  intro a b h
  exact Prod.ext (congrArg (fun x : Link S W => x.1) h)
    (congrArg (fun x : Link S W => x.2.1) h)

theorem minimum_eq_matching (A : Finset (Link S W))
    (coverL : ∀ s u, ∃ v, (s, u, v) ∈ A) (coverR : ∀ s v, ∃ u, (s, u, v) ∈ A)
    (hcard : A.card = Fintype.card S * Fintype.card W) :
    ∃! p : S → Equiv.Perm W, matchingEdges p = A := by
  classical
  have allL : (A.image left) = univ := by
    apply Finset.eq_univ_of_forall
    rintro ⟨s, u⟩
    obtain ⟨v, hv⟩ := coverL s u
    exact Finset.mem_image.mpr ⟨(s, u, v), hv, rfl⟩
  have allR : (A.image right) = univ := by
    apply Finset.eq_univ_of_forall
    rintro ⟨s, v⟩
    obtain ⟨u, hu⟩ := coverR s v
    exact Finset.mem_image.mpr ⟨(s, u, v), hu, rfl⟩
  have injL :=
    Finset.injOn_of_card_image_eq (by rw [allL, hcard, card_univ, Fintype.card_prod])
  have injR :=
    Finset.injOn_of_card_image_eq (by rw [allR, hcard, card_univ, Fintype.card_prod])
  let f (s : S) (u : W) := (coverL s u).choose
  have member (s : S) (u : W) := (coverL s u).choose_spec
  have inj (s : S) : Injective (f s) := by
    intro u v eq
    have h := injR (member s u) (member s v) (congrArg (Prod.mk s) eq)
    exact congrArg (fun x => x.2.1) h
  let p (s : S) : Equiv.Perm W := Equiv.ofBijective (f s) ⟨inj s, Finite.surjective_of_injective (inj s)⟩
  have hp : matchingEdges p = A := by
    ext x
    obtain ⟨s, u, v⟩ := x
    rw [mem_matches]
    change v = f s u ↔ (s, u, v) ∈ A
    constructor
    · rintro rfl
      exact member s u
    · intro h
      exact congrArg (fun x => x.2.2) (injL h (member s u) rfl)
  refine ⟨p, hp, ?_⟩
  intro q hq
  funext s
  ext u
  have hm := (mem_matches q s u _).2 rfl
  rw [hq, ← hp] at hm
  exact (mem_matches p s u _).1 hm

end SwitchMatching

namespace SwitchGraph.Witness

abbrev Switch := Fin 49
abbrev Wire := Fin 14
abbrev SwitchOrders := Switch → Equiv.Perm Wire

noncomputable def rightPort (i : LeftIndex) : B := port (i.val/14) 1 (i.val%14)

noncomputable def rightCode := bankCode 1

noncomputable def rightIncident (i : Nat) : F :=
  Fin.ofNat 2717 (if i < 672 then 1344+2*i else 2703+(i-672))

set_option maxHeartbeats 0 in
theorem rightFacts : ∀ i : LeftIndex,
    rightCode (rightPort i) = i.val+1 ∧
      (((shape (rightIncident i.val)).1 = rightPort i ∧
        (shape (rightIncident i.val)).2 ≠ rightPort i) ∨
       ((shape (rightIncident i.val)).2 = rightPort i ∧
        (shape (rightIncident i.val)).1 ≠ rightPort i)) := checkFin 86 3 (by decide) (by (repeat' apply And.intro) <;> simp only [Pages] <;> decide +kernel)

set_option maxHeartbeats 0 in
theorem rightFixedFacts : ∀ e : F,
    (rightCode (shape e).1 = 0 ∨ (rightIncident (rightCode (shape e).1-1)).val = e.val) ∧
    (rightCode (shape e).2 = 0 ∨ (rightIncident (rightCode (shape e).2-1)).val = e.val) := checkFin 85 5 (by decide) (by (repeat' apply And.intro) <;> simp only [Pages] <;> decide +kernel)

theorem rightLinkFacts (e : L) :
    rightCode (linkEnds e).1 = 0 ∧ rightCode (linkEnds e).2 = (e.val/196)*14+e.val%14+1 :=
  bankCode_links e 1

noncomputable def rightIndex (e : L) : LeftIndex := ⟨(e.val/196)*14 + e.val%14, by have := e.isLt; omega⟩

theorem rightOnlyEdge (A : Finset L) (i : LeftIndex) (miss : i ∉ A.image rightIndex)
    (e : SupportEdge A) (ne : e ≠ .inl (rightIncident i.val)) :
    (supportShape A e).1 ≠ rightPort i ∧ (supportShape A e).2 ≠ rightPort i := by
  have fixed (f : F) (v : B) (hv : rightCode v = 0 ∨ (rightIncident (rightCode v-1)).val = f.val)
      (hne : (.inl f : SupportEdge A) ≠ .inl (rightIncident i.val)) : v ≠ rightPort i := by
    intro eq
    subst v
    rw [(rightFacts i).1] at hv
    rcases hv with h | h
    · omega
    · rw [Nat.add_sub_cancel] at h
      exact hne (congrArg Sum.inl (Fin.ext h.symm))
  rcases e with f | l
  · exact ⟨fixed f _ (rightFixedFacts f).1 ne, fixed f _ (rightFixedFacts f).2 ne⟩
  · constructor <;> intro eq
    · have code := congrArg rightCode eq
      change rightCode (linkEnds l.val).1 = rightCode (rightPort i) at code
      rw [(rightLinkFacts l.val).1, (rightFacts i).1] at code
      omega
    · have code := congrArg rightCode eq
      change rightCode (linkEnds l.val).2 = rightCode (rightPort i) at code
      rw [(rightLinkFacts l.val).2, (rightFacts i).1, Nat.add_right_cancel_iff] at code
      exact miss (Finset.mem_image.mpr ⟨l.val, l.property, Fin.ext code⟩)

theorem rightFlowEmpty {K : Type} [AddCommGroup K] (A : Finset L) (i : LeftIndex)
    (miss : i ∉ A.image rightIndex) :
    IsEmpty {x : SupportEdge A → K // (∀ v, balance (supportShape A) x v = 0) ∧ ∀ e, x e ≠ 0} := by
  refine ⟨fun x => ?_⟩
  let e : SupportEdge A := .inl (rightIncident i.val)
  have bal := x.property.1 (rightPort i)
  unfold balance at bal
  rw [sum_eq_single e] at bal
  · change edgeBalance (rightPort i) (shape (rightIncident i.val)) (x.val e) = 0 at bal
    rcases (rightFacts i).2 with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact x.property.2 e (by simpa [edgeBalance, contribution, ha, hb] using bal)
    · exact x.property.2 e (by simpa [edgeBalance, contribution, ha, hb] using bal)
  · intro f ne
    obtain ⟨a, b⟩ := rightOnlyEdge A i miss f ne
    simp [edgeBalance, contribution, a, b]

theorem rightValueZero (A : Finset L) (i : LeftIndex) (miss : i ∉ A.image rightIndex)
    (q : ℚ) : Mohar.flowPoly ⟨supportShape A⟩ q = 0 :=
  valueZeroOfEmpty A (fun _ => rightFlowEmpty A i miss) q

noncomputable def decodeLink (e : L) : SwitchMatching.Link Switch Wire :=
  (⟨e.val/196, by have := e.isLt; omega⟩, ⟨e.val/14%14, Nat.mod_lt _ (by decide)⟩,
    ⟨e.val%14, Nat.mod_lt _ (by decide)⟩)

noncomputable def encodeLink (x : SwitchMatching.Link Switch Wire) : L :=
  ⟨196*x.1.val+14*x.2.1.val+x.2.2.val, by
    have := x.1.isLt; have := x.2.1.isLt; have := x.2.2.isLt; omega⟩

theorem encode_decode (e : L) : encodeLink (decodeLink e) = e := by
  apply Fin.ext
  change 196*(e.val/196) + 14*(e.val/14%14) + e.val%14 = e.val
  omega

theorem decode_encode (x : SwitchMatching.Link Switch Wire) : decodeLink (encodeLink x) = x := by
  obtain ⟨s, u, v⟩ := x
  have hs := s.isLt
  have hu := u.isLt
  have hv := v.isLt
  apply Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;>
    simp only [decodeLink, encodeLink] <;> omega

noncomputable def linkCoding : L ≃ SwitchMatching.Link Switch Wire where
  toFun := decodeLink
  invFun := encodeLink
  left_inv := encode_decode
  right_inv := decode_encode

noncomputable def matchingSupport (p : SwitchOrders) : Finset L :=
  (SwitchMatching.matchingEdges p).map linkCoding.symm.toEmbedding

theorem matchingSupport_card (p : SwitchOrders) : (matchingSupport p).card = 686 := by
  rw [matchingSupport, Finset.card_map, SwitchMatching.card_matches, card_fin, card_fin]

theorem matchingSupport_injective : Injective matchingSupport := by
  intro p q h
  have e :=
    Finset.map_injective _ h
  funext s
  apply Equiv.ext
  intro u
  have m := (SwitchMatching.mem_matches p s u (p s u)).2 rfl
  rw [e] at m
  exact (SwitchMatching.mem_matches q s u _).1 m

theorem hitLeft (A : Finset L) (h : ∀ i : LeftIndex, i ∈ A.image leftIndex) (s : Switch) (u : Wire) :
    ∃ v : Wire, (s, u, v) ∈ A.map linkCoding.toEmbedding := by
  have hi : 14*s.val+u.val < 686 := by have := s.isLt; have := u.isLt; omega
  obtain ⟨e, he, eq⟩ := Finset.mem_image.mp (h ⟨14*s.val+u.val, hi⟩)
  have val : e.val/14 = 14*s.val+u.val := congrArg Fin.val eq
  have hu := u.isLt
  refine ⟨(decodeLink e).2.2, Finset.mem_map.mpr ⟨e, he, ?_⟩⟩
  exact Prod.ext (Fin.ext (by change e.val/196 = s.val; omega))
    (Prod.ext (Fin.ext (by change e.val/14%14 = u.val; omega)) rfl)

theorem hitRight (A : Finset L) (h : ∀ i : LeftIndex, i ∈ A.image rightIndex) (s : Switch) (v : Wire) :
    ∃ u : Wire, (s, u, v) ∈ A.map linkCoding.toEmbedding := by
  have hi : 14*s.val+v.val < 686 := by have := s.isLt; have := v.isLt; omega
  obtain ⟨e, he, eq⟩ := Finset.mem_image.mp (h ⟨14*s.val+v.val, hi⟩)
  have val : (e.val/196)*14+e.val%14 = 14*s.val+v.val := congrArg Fin.val eq
  have hv := v.isLt
  refine ⟨(decodeLink e).2.1, Finset.mem_map.mpr ⟨e, he, ?_⟩⟩
  exact Prod.ext (Fin.ext (by change e.val/196 = s.val; omega))
    (Prod.ext rfl (Fin.ext (by change e.val%14 = v.val; omega)))

theorem isMatching (A : Finset L) (degree : A.card = 686)
    (left : ∀ i : LeftIndex, i ∈ A.image leftIndex)
    (right : ∀ i : LeftIndex, i ∈ A.image rightIndex) :
    ∃ p, matchingSupport p = A := by
  let D := A.map linkCoding.toEmbedding
  have cardD : D.card = Fintype.card Switch * Fintype.card Wire := by
    rw [card_fin, card_fin, show D.card = A.card from Finset.card_map _, degree]
  obtain ⟨p, hp, _⟩ := SwitchMatching.minimum_eq_matching D (hitLeft A left) (hitRight A right) cardD
  refine ⟨p, ?_⟩
  rw [matchingSupport, hp, show D = A.map linkCoding.toEmbedding from rfl, Finset.map_map]
  have comp : linkCoding.toEmbedding.trans linkCoding.symm.toEmbedding = Embedding.refl L := by
    apply Embedding.ext
    intro e
    exact linkCoding.symm_apply_apply e
  rw [comp, Finset.map_refl]

noncomputable def leadingAt {R : Type} [CommRing R] (q : R) : R :=
  ∑ A ∈ (univ : Finset L).powerset.filter (fun A => A.card = 686),
    Mohar.flowPoly ⟨supportShape A⟩ q

private theorem sum_supported {A I R : Type} [Fintype I] [AddCommMonoid R]
    (all : Finset A) (embed : I ↪ A) (value : A → R)
    (mem : ∀ i, embed i ∈ all)
    (zero : ∀ a ∈ all, (∀ i, embed i ≠ a) → value a = 0) :
    (∑ a ∈ all, value a) = ∑ i, value (embed i) := by
  classical
  let good := univ.map embed
  have sub : good ⊆ all := by
    intro a h
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h
    exact mem i
  rw [← Finset.sum_subset sub, Finset.sum_map]
  intro a h bad
  exact zero a h fun i eq => bad (Finset.mem_map.mpr ⟨i, mem_univ _, eq⟩)

theorem leadingAt_eq_matchingSum (q : ℚ) :
    leadingAt q = ∑ p : SwitchOrders,
      Mohar.flowPoly ⟨supportShape (matchingSupport p)⟩ q := by
  classical
  unfold leadingAt
  apply sum_supported _ (⟨matchingSupport, matchingSupport_injective⟩ :
    (SwitchOrders) ↪ Finset L)
  · intro p
    exact mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), matchingSupport_card p⟩
  · intro A h bad
    by_cases hl : ∀ i : LeftIndex, i ∈ A.image leftIndex
    · by_cases hr : ∀ i : LeftIndex, i ∈ A.image rightIndex
      · obtain ⟨p, hp⟩ := isMatching A (mem_filter.mp h).2 hl hr
        exact (bad p hp).elim
      · push Not at hr
        obtain ⟨i, hi⟩ := hr
        exact rightValueZero A i hi q
    · push Not at hl
      exact supportValueZero A hl q

end SwitchGraph.Witness

namespace SwitchGraph.Witness

private theorem flowCard_rat {V E K : Type} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] [Fintype K] [DecidableEq K] [AddCommGroup K] (ends : E → V × V) :
    ((Nat.card {x : E → K // (∀ v, balance ends x v = 0) ∧ ∀ e, x e ≠ 0} : ℤ) : ℚ) =
      Mohar.flowPoly ⟨ends⟩ (Fintype.card K : ℚ) := by
  have h := congrArg (Int.castRingHom ℚ) (flowCard (K := K) ends)
  simpa only [map_flowPoly, map_natCast, Int.coe_castRingHom, Int.cast_natCast] using h

noncomputable def matchingCountAt (K : Type) [AddCommGroup K] : ℤ :=
  ∑ p : SwitchOrders,
    (Nat.card {x : SupportEdge (matchingSupport p) → K //
      (∀ v, balance (supportShape (matchingSupport p)) x v = 0) ∧ ∀ e, x e ≠ 0} : ℤ)

theorem leadingAt_eq_count (n : Nat) :
    leadingAt ((n : ℚ)+1) = (matchingCountAt (ZMod (n+1)) : ℚ) := by
  have term (p : SwitchOrders) :
      Mohar.flowPoly ⟨supportShape (matchingSupport p)⟩ ((n : ℚ)+1) =
        ((Nat.card {x : SupportEdge (matchingSupport p) → ZMod (n+1) //
          (∀ v, balance (supportShape (matchingSupport p)) x v = 0) ∧
          ∀ e, x e ≠ 0} : ℤ) : ℚ) := by
    rw [flowCard_rat, ZMod.card, Nat.cast_add, Nat.cast_one]
  rw [leadingAt_eq_matchingSum, matchingCountAt, Int.cast_sum]
  simp only [term]

theorem map_leadingAt {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (q : R) :
    f (leadingAt q) = leadingAt (f q) := by
  simp only [leadingAt, map_sum, map_flowPoly]

theorem leading_as_cast : (Rat.castHom ℝ) (leadingAt (11/2 : ℚ)) = leading := by
  rw [map_leadingAt, show (Rat.castHom ℝ) (11/2 : ℚ) = (11/2 : ℝ) by norm_num]
  rfl

noncomputable def scale {R : Type} [CommRing R] (q : R) : R := (2*q)^3 * 2^681

theorem map_scale {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (q : R) :
    f (scale q) = scale (f q) := by
  simp only [scale, map_mul, map_pow, map_ofNat]

theorem eval_scaledLeading (q : ℚ) :
    (leadingAt (Polynomial.X : Polynomial ℚ) * scale Polynomial.X).eval q =
      leadingAt q * scale q := by
  change (evalRingHom q) _ = _
  rw [map_mul, map_leadingAt, map_scale, show (evalRingHom q)
    (Polynomial.X : Polynomial ℚ) = q from Polynomial.eval_X]

theorem scaled_leading_of_counts (transfer : Polynomial ℚ) (raw : ℤ)
    (atHalf : transfer.eval (11/2) = raw)
    (atOrders : ∀ n : Nat, let q : ℚ := n+1
      (matchingCountAt (ZMod (n+1)) : ℚ) * scale q = 6 * transfer.eval q) :
    leading * (11^3 * 2^681) = 6 * (raw : ℝ) := by
  let p := leadingAt (Polynomial.X : Polynomial ℚ) * scale Polynomial.X
  have eq := SwitchSupport.polynomialContinuation p (6*transfer) 1 (by
    intro n
    change (leadingAt (Polynomial.X : Polynomial ℚ) * scale Polynomial.X).eval _ = _
    rw [eval_scaledLeading, Nat.cast_one, leadingAt_eq_count, Polynomial.eval_mul]
    simpa only [Polynomial.eval_ofNat] using atOrders n)
  have half := congrArg (Polynomial.eval (11/2 : ℚ)) eq
  change (leadingAt (Polynomial.X : Polynomial ℚ) * scale Polynomial.X).eval _ = _ at half
  rw [eval_scaledLeading, Polynomial.eval_mul, Polynomial.eval_ofNat, atHalf] at half
  have cast := congrArg (Rat.castHom ℝ) half
  rw [map_mul, map_mul, leading_as_cast, map_scale, map_ofNat, map_intCast,
    show (Rat.castHom ℝ) (11/2 : ℚ) = (11/2 : ℝ) by norm_num] at cast
  have h : scale (11/2 : ℝ) = (11^3 * 2^681 : ℝ) := by
    rw [scale, show (2 : ℝ) * (11/2) = 11 by norm_num]
  rw [h] at cast
  exact cast
end SwitchGraph.Witness

namespace SwitchGraph.Subdivision

variable {V E P K : Type} [DecidableEq V] [DecidableEq P] [Fintype E] [Fintype P]
  [AddCommGroup K]

abbrev Currents {V E : Type} [DecidableEq V] [Fintype E] (ends : E → V × V) (K : Type)
    [AddCommGroup K] :=
  {x : E → K // (∀ v, balance ends x v = 0) ∧ ∀ e, x e ≠ 0}

abbrev Ports (V P : Type) := V ⊕ (P ⊕ P)
abbrev Segments (E P : Type) := E ⊕ (P × Fin 3)

noncomputable def ends (fixed : E → V × V) (wire : P → V × V) : Segments E P → Ports V P × Ports V P
  | .inl e => (.inl (fixed e).1, .inl (fixed e).2)
  | .inr (p, i) =>
    if i = 0 then (.inl (wire p).1, .inr (.inl p))
    else if i = 1 then (.inr (.inl p), .inr (.inr p))
    else (.inr (.inr p), .inl (wire p).2)

noncomputable def expand (x : E ⊕ P → K) : Segments E P → K
  | .inl e => x (.inl e)
  | .inr (p, _) => x (.inr p)

noncomputable def read (x : Segments E P → K) : E ⊕ P → K
  | .inl e => x (.inl e)
  | .inr p => x (.inr (p, 1))

theorem balance_left (fixed : E → V × V) (wire : P → V × V)
    (x : Segments E P → K) (p : P) :
    balance (ends fixed wire) x (.inr (.inl p)) = x (.inr (p, 1)) - x (.inr (p, 0)) := by
  simp only [balance, sum_sum_type, sum_prod_type, Fin.sum_univ_three]
  have fixedZero (e : E) : edgeBalance (.inr (.inl p)) (ends fixed wire (.inl e)) (x (.inl e)) = 0 := by
    simp [ends, edgeBalance, contribution]
  simp only [fixedZero, Finset.sum_const_zero, zero_add]
  rw [sum_eq_single p]
  · simp [ends, edgeBalance, contribution, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
    abel
  · intro q ne
    simp [ends, edgeBalance, contribution, ne, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

theorem balance_right (fixed : E → V × V) (wire : P → V × V)
    (x : Segments E P → K) (p : P) :
    balance (ends fixed wire) x (.inr (.inr p)) = x (.inr (p, 2)) - x (.inr (p, 1)) := by
  simp only [balance, sum_sum_type, sum_prod_type, Fin.sum_univ_three]
  have fixedZero (e : E) : edgeBalance (.inr (.inr p)) (ends fixed wire (.inl e)) (x (.inl e)) = 0 := by
    simp [ends, edgeBalance, contribution]
  simp only [fixedZero, Finset.sum_const_zero, zero_add]
  rw [sum_eq_single p]
  · simp [ends, edgeBalance, contribution, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
    abel
  · intro q ne
    simp [ends, edgeBalance, contribution, ne, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

theorem balance_expand (fixed : E → V × V) (wire : P → V × V) (x : E ⊕ P → K) (v : V) :
    balance (ends fixed wire) (expand x) (.inl v) = balance (Sum.elim fixed wire) x v := by
  simp only [balance, sum_sum_type, sum_prod_type, Fin.sum_univ_three]
  congr 1
  · apply sum_congr rfl
    intro e _
    simp [ends, edgeBalance, contribution, expand] <;> split_ifs <;> simp_all
  · apply sum_congr rfl
    intro p _
    simp [ends, edgeBalance, contribution, expand, sub_eq_add_neg, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide] <;> split_ifs <;> simp_all

theorem expand_read (fixed : E → V × V) (wire : P → V × V) (x : Segments E P → K)
    (h : ∀ v, balance (ends fixed wire) x v = 0) : expand (read x) = x := by
  funext label
  rcases label with e | ⟨p,i⟩
  · rfl
  · have left := h (.inr (.inl p))
    have right := h (.inr (.inr p))
    rw [balance_left] at left
    rw [balance_right] at right
    fin_cases i
    · exact sub_eq_zero.mp left
    · rfl
    · exact (sub_eq_zero.mp right).symm

noncomputable def suppress (fixed : E → V × V) (wire : P → V × V) :
    Currents (ends fixed wire) K ≃ Currents (Sum.elim fixed wire) K where
  toFun x := ⟨read x.val, fun v => by
    rw [← balance_expand fixed wire, expand_read fixed wire x.val x.property.1]
    exact x.property.1 (.inl v), fun e => by cases e <;> exact x.property.2 _⟩
  invFun x := ⟨expand x.val, fun v => by
    rcases v with a | (p | p)
    · rw [balance_expand]; exact x.property.1 a
    · rw [balance_left]; exact sub_self _
    · rw [balance_right]; exact sub_self _, fun e => by
    rcases e with e | ⟨p,i⟩ <;> exact x.property.2 _⟩
  left_inv x := Subtype.ext (expand_read fixed wire x.val x.property.1)
  right_inv x := Subtype.ext (funext fun e => by cases e <;> rfl)

section Relabel

variable {V' E' : Type} [DecidableEq V'] [Fintype E']

noncomputable def orient (reverse : Bool) (a : K) : K := if reverse then -a else a

theorem orient_twice (b : Bool) (a : K) : orient b (orient b a) = a := by
  cases b <;> simp [orient]

theorem orient_ne_zero (b : Bool) (a : K) : orient b a ≠ 0 ↔ a ≠ 0 := by
  cases b <;> simp [orient]

theorem orient_balance (v : V ≃ V') (reverse : Bool) (p : V × V) (a : K) (i : V) :
    edgeBalance (v i) (if reverse then (Prod.map v v p).swap else Prod.map v v p)
      (orient reverse a) = edgeBalance i p a := by
  rcases p with ⟨x,y⟩
  cases reverse <;> simp [edgeBalance, contribution, orient] <;> split_ifs <;> simp_all

theorem relabel_balance (v : V ≃ V') (e : E ≃ E') (rev : E → Bool)
    (ends : E → V × V) (ends' : E' → V' × V')
    (shape : ∀ i, ends' (e i) = if rev i then (Prod.map v v (ends i)).swap else Prod.map v v (ends i))
    (x : E → K) (i : V) :
    balance ends' (fun j => orient (rev (e.symm j)) (x (e.symm j))) (v i) = balance ends x i := by
  unfold balance
  rw [← e.sum_comp (fun j => edgeBalance (v i) (ends' j)
    (orient (rev (e.symm j)) (x (e.symm j))))]
  apply sum_congr rfl
  intro j _
  rw [e.symm_apply_apply, shape, orient_balance]

noncomputable def relabel (v : V ≃ V') (e : E ≃ E') (rev : E → Bool)
    (ends : E → V × V) (ends' : E' → V' × V')
    (shape : ∀ i, ends' (e i) = if rev i then (Prod.map v v (ends i)).swap else Prod.map v v (ends i)) :
    Currents ends K ≃ Currents ends' K where
  toFun x := ⟨fun j => orient (rev (e.symm j)) (x.val (e.symm j)), by
    constructor
    · intro w
      obtain ⟨i, rfl⟩ := v.surjective w
      rw [relabel_balance v e rev ends ends' shape, x.property.1]
    · intro j
      exact (orient_ne_zero _ _).2 (x.property.2 _)⟩
  invFun y := ⟨fun j => orient (rev j) (y.val (e j)), by
    constructor
    · intro i
      rw [← relabel_balance v e rev ends ends' shape]
      simp_rw [orient_twice, e.apply_symm_apply]
      exact y.property.1 _
    · intro j
      exact (orient_ne_zero _ _).2 (y.property.2 _)⟩
  left_inv x := by
    apply Subtype.ext
    funext j
    simp only [e.symm_apply_apply, orient_twice]
  right_inv y := by
    apply Subtype.ext
    funext j
    simp only [orient_twice, e.apply_symm_apply]

end Relabel

end SwitchGraph.Subdivision

namespace SwitchGraph.Witness

open Subdivision

abbrev CoreVertex := Fin 1356
abbrev CoreEdge := Fin 1345
abbrev Route := Switch × Wire

noncomputable def index : Route ≃ LeftIndex := finProdFinEquiv

noncomputable def permuteRoute (p : SwitchOrders) : Equiv.Perm Route where
  toFun r := (r.1, p r.1 r.2)
  invFun r := (r.1, (p r.1).symm r.2)
  left_inv r := by simp
  right_inv r := by simp

noncomputable def coreVertex (v : CoreVertex) : B := ⟨v.val, v.isLt.trans (by decide)⟩

noncomputable def vertexLabel : Ports CoreVertex LeftIndex → B
  | .inl v => coreVertex v
  | .inr (.inl i) => leftPort i
  | .inr (.inr i) => rightPort i

set_option maxHeartbeats 0 in
theorem leftPort_val (i : LeftIndex) : (leftPort i).val = 1356 + 28*(i.val/14) + i.val%14 := by
  have hi := i.isLt
  simp [leftPort, port, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega :
    1356 + (2*(i.val/14)+0)*14+i.val%14 < 2728)]
  omega

set_option maxHeartbeats 0 in
theorem rightPort_val (i : LeftIndex) : (rightPort i).val = 1370 + 28*(i.val/14) + i.val%14 := by
  have hi := i.isLt
  simp [rightPort, port, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega :
    1356 + (2*(i.val/14)+1)*14+i.val%14 < 2728)]
  omega

theorem vertexLabel_inj : Injective vertexLabel := by
  rintro (a | (a | a)) (b | (b | b)) eq <;> have h := congrArg Fin.val eq <;>
    simp only [vertexLabel, coreVertex, leftPort_val, rightPort_val] at h
  all_goals have ha := a.isLt; have hb := b.isLt
  all_goals first | exact False.elim (by omega) | (have eqAB : a = b := Fin.ext (by omega); subst b; rfl)

noncomputable def vertexEquiv : Ports CoreVertex LeftIndex ≃ B :=
  Equiv.ofBijective vertexLabel ((Fintype.bijective_iff_injective_and_card _).2
    ⟨vertexLabel_inj, by simp [Ports, CoreVertex, B]⟩)

noncomputable def routedVertex (p : SwitchOrders) : Ports CoreVertex Route ≃ B :=
  ((Equiv.refl CoreVertex).sumCongr (index.sumCongr ((permuteRoute p).trans index))).trans vertexEquiv

noncomputable def coreLabel (i : CoreEdge) : F := ⟨if i.val < 1344 then i.val else 2702, by split <;> omega⟩

theorem coreLabel_val (i : CoreEdge) : (coreLabel i).val = if i.val < 1344 then i.val else 2702 := rfl

set_option maxHeartbeats 0 in
theorem incident_val (i : LeftIndex) : (incident i.val).val =
    if i.val < 14 then 2688+i.val else 1344+2*(i.val-14)+1 := by
  have hi := i.isLt
  unfold incident
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt]
  split <;> omega

set_option maxHeartbeats 0 in
theorem rightIncident_val (i : LeftIndex) : (rightIncident i.val).val =
    if i.val < 672 then 1344+2*i.val else 2703+(i.val-672) := by
  have hi := i.isLt
  unfold rightIncident
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt]
  split <;> omega

noncomputable def fixedLabel : CoreEdge ⊕ (LeftIndex ⊕ LeftIndex) → F
  | .inl i => coreLabel i
  | .inr (.inl i) => incident i.val
  | .inr (.inr i) => rightIncident i.val

theorem fixedLabel_inj : Injective fixedLabel := by
  rintro (a | (a | a)) (b | (b | b)) eq <;> have h := congrArg Fin.val eq <;>
    simp only [fixedLabel, coreLabel_val, incident_val, rightIncident_val] at h
  all_goals have ha := a.isLt; have hb := b.isLt
  all_goals split_ifs at h <;>
    first | exact False.elim (by omega) | (have eqAB : a = b := Fin.ext (by omega); subst b; rfl)

noncomputable def fixedEquiv : CoreEdge ⊕ (LeftIndex ⊕ LeftIndex) ≃ F :=
  Equiv.ofBijective fixedLabel ((Fintype.bijective_iff_injective_and_card _).2
    ⟨fixedLabel_inj, by simp [CoreEdge, F]⟩)

theorem memberRoute (p : SwitchOrders) (k : SwitchMatching.Link Switch Wire) :
    encodeLink k ∈ matchingSupport p ↔ k.2.2 = p k.1 k.2.1 := by
  change linkCoding.symm k ∈ Finset.map linkCoding.symm.toEmbedding (SwitchMatching.matchingEdges p) ↔ _
  rw [Finset.mem_map_equiv]
  obtain ⟨s,u,v⟩ := k
  simp [SwitchMatching.mem_matches]

noncomputable def linkLabel (p : SwitchOrders) (i : Route) : ↥(matchingSupport p) :=
  ⟨encodeLink (i.1,i.2,p i.1 i.2), (memberRoute p _).2 rfl⟩

theorem linkLabel_inj (p : SwitchOrders) : Injective (linkLabel p) := by
  intro a b h
  have he := congrArg (fun x => decodeLink x.val) h
  simp only [linkLabel, decode_encode] at he
  exact Prod.ext (congrArg (fun x : SwitchMatching.Link Switch Wire => x.1) he)
    (congrArg (fun x : SwitchMatching.Link Switch Wire => x.2.1) he)

noncomputable def linkEquiv (p : SwitchOrders) : Route ≃ ↥(matchingSupport p) :=
  Equiv.ofBijective (linkLabel p) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨linkLabel_inj p, by simp [Route, matchingSupport_card]⟩)

noncomputable def edgeLabel (p : SwitchOrders) : Segments CoreEdge Route → SupportEdge (matchingSupport p)
  | .inl i => .inl (coreLabel i)
  | .inr (r, j) =>
    if j = 0 then .inl (incident (index r).val)
    else if j = 1 then .inr (linkLabel p r)
    else .inl (rightIncident (index (permuteRoute p r)).val)

noncomputable def splitSegments : Segments CoreEdge Route ≃ (CoreEdge ⊕ (Route ⊕ Route)) ⊕ Route where
  toFun
    | .inl e => .inl (.inl e)
    | .inr (r,j) => if j = 0 then .inl (.inr (.inl r))
        else if j = 1 then .inr r else .inl (.inr (.inr r))
  invFun
    | .inl (.inl e) => .inl e
    | .inl (.inr (.inl r)) => .inr (r,0)
    | .inl (.inr (.inr r)) => .inr (r,2)
    | .inr r => .inr (r,1)
  left_inv := by
    rintro (i | ⟨r,j⟩)
    · rfl
    · fin_cases j <;> rfl
  right_inv := by rintro ((i | (r | r)) | r) <;> rfl

noncomputable def edgeEquiv (p : SwitchOrders) : Segments CoreEdge Route ≃ SupportEdge (matchingSupport p) :=
  let fixed := (Equiv.refl CoreEdge).sumCongr (index.sumCongr ((permuteRoute p).trans index))
  splitSegments.trans ((fixed.trans fixedEquiv).sumCongr (linkEquiv p))

theorem edgeEquiv_apply (p : SwitchOrders) (e : Segments CoreEdge Route) :
    edgeEquiv p e = edgeLabel p e := by
  rcases e with i | ⟨r,j⟩
  · rfl
  · fin_cases j <;> rfl

noncomputable def coreEnds (i : CoreEdge) : CoreVertex × CoreVertex :=
  let v := Fin.ofNat 1356
  if i.val < 672 then (v (2*i.val), v (2*i.val+1))
  else if i.val < 1343 then (v (2*(i.val-672)), v (2*(i.val-672)+2))
  else if i.val = 1343 then (v 1342, v 1350)
  else (v 1348, v 0)

noncomputable def routeStart (i : LeftIndex) : CoreVertex :=
  Fin.ofNat 1356 (if i.val < 14 then 1344+i.val/3 else 2*(i.val-14)+1)

noncomputable def routeFinish (i : LeftIndex) : CoreVertex :=
  let j := i.val - 672
  Fin.ofNat 1356 (if i.val < 672 then 2*i.val+1
    else if j = 0 then 1350 else if j < 11 then 1351+(j-1)/2 else 1349)

noncomputable def routeEnds (p : SwitchOrders) (r : Route) : CoreVertex × CoreVertex :=
  (routeStart (index r), routeFinish (index (permuteRoute p r)))

set_option maxHeartbeats 0 in
theorem coreEnds_check : ∀ e : CoreEdge, shape (coreLabel e) = Prod.map coreVertex coreVertex (coreEnds e) := checkFin 85 4 (by decide) (by (repeat' apply And.intro) <;> simp only [Pages] <;> decide +kernel)

set_option maxHeartbeats 0 in
theorem routeStart_check : ∀ i : LeftIndex, shape (incident i.val) = (coreVertex (routeStart i), leftPort i) := checkFin 86 3 (by decide) (by (repeat' apply And.intro) <;> simp only [Pages] <;> decide +kernel)

set_option maxHeartbeats 0 in
theorem routeFinish_check : ∀ i : LeftIndex, shape (rightIncident i.val) =
    if i.val < 672 then (rightPort i, coreVertex (routeFinish i)) else (coreVertex (routeFinish i), rightPort i) := checkFin 86 3 (by decide) (by (repeat' apply And.intro) <;> simp only [Pages] <;> decide +kernel)

theorem routeLink_check (p : SwitchOrders) (r : Route) : linkEnds (linkLabel p r).val =
    (leftPort (index r), rightPort (index (permuteRoute p r))) := by
  obtain ⟨s,u⟩ := r
  have hs := s.isLt
  have hu := u.isLt
  have hv := (p s u).isLt
  unfold linkEnds linkLabel leftPort rightPort
  simp only [Subtype.coe_mk, encodeLink, Prod.fst, Prod.snd, permuteRoute, Equiv.coe_fn_mk, index,
    finProdFinEquiv_apply_val]
  change (port ((196*s.val+14*u.val+(p s u).val)/196) 0 ((196*s.val+14*u.val+(p s u).val)/14%14),
      port ((196*s.val+14*u.val+(p s u).val)/196) 1 ((196*s.val+14*u.val+(p s u).val)%14)) =
    (port ((u.val+14*s.val)/14) 0 ((u.val+14*s.val)%14),
      port (((p s u).val+14*s.val)/14) 1 (((p s u).val+14*s.val)%14))
  congr 2 <;> omega

noncomputable def reverseRoute (p : SwitchOrders) : Segments CoreEdge Route → Bool
  | .inl _ => false
  | .inr (r,j) => j == 2 && !(Nat.blt (index (permuteRoute p r)).val 672)

theorem routedShape (p : SwitchOrders) (e : Segments CoreEdge Route) :
    supportShape (matchingSupport p) (edgeEquiv p e) =
      if reverseRoute p e then
        (Prod.map (routedVertex p) (routedVertex p) (Subdivision.ends coreEnds (routeEnds p) e)).swap
      else Prod.map (routedVertex p) (routedVertex p) (Subdivision.ends coreEnds (routeEnds p) e) := by
  rw [edgeEquiv_apply]
  rcases e with e | ⟨r,j⟩
  · exact coreEnds_check e
  · fin_cases j
    · exact routeStart_check (index r)
    · exact routeLink_check p r
    · let i := index (permuteRoute p r)
      let q := (rightPort i, coreVertex (routeFinish i))
      change shape (rightIncident i.val) = if !Nat.blt i.val 672 then q.swap else q
      rw [routeFinish_check]
      by_cases lt : i.val < 672 <;> simp [lt, q, Nat.blt_eq]

set_option maxRecDepth 4000 in
noncomputable def matchingFlowEquiv (p : SwitchOrders) (K : Type) [AddCommGroup K] :
    Currents (supportShape (matchingSupport p)) K ≃ Currents (Sum.elim coreEnds (routeEnds p)) K :=
  (Subdivision.relabel (routedVertex p) (edgeEquiv p) (reverseRoute p) (Subdivision.ends coreEnds (routeEnds p))
    (supportShape (matchingSupport p)) (routedShape p)).symm.trans (suppress coreEnds (routeEnds p))

end SwitchGraph.Witness

namespace FinalSwitch

variable {W : Type} [Fintype W] [DecidableEq W]

noncomputable def restrict (n : Nat) (p : Fin (n+1) ↪ W) : Fin n ↪ W := Fin.castSuccEmb.trans p

noncomputable def split (n : Nat) : (Fin (n+1) ↪ W) ≃ Σ p : Fin n ↪ W, ↥(Set.range p)ᶜ :=
  (Equiv.embeddingCongr finSuccEquivLast (Equiv.refl _)).trans
    (Embedding.optionEmbeddingEquiv _ _)

theorem restrict_split (n : Nat) (p : Fin n ↪ W) (w : ↥(Set.range p)ᶜ) :
    restrict n ((split n).symm ⟨p, w⟩) = p := by
  apply Embedding.ext
  intro j
  change Option.elim' w.val p (finSuccEquivLast j.castSucc) = p j
  simp

theorem sum_restrict {R : Type} [CommSemiring R] (n : Nat) (f : (Fin n ↪ W) → R) :
    (∑ p : Fin (n+1) ↪ W, f (restrict n p)) =
      ((Fintype.card W - n : Nat) : R) * ∑ p : Fin n ↪ W, f p := by
  classical
  rw [← (split n).symm.sum_comp, Fintype.sum_sigma, mul_sum]
  apply sum_congr rfl
  intro p _
  simp only [restrict_split, Finset.sum_const, card_univ, nsmul_eq_mul,
    Fintype.card_compl_set, Fintype.card_range, card_fin]

noncomputable def selected (p : Equiv.Perm (Fin 14)) : Fin 11 ↪ Fin 14 :=
  restrict 11 (restrict 12 (restrict 13 p.toEmbedding))

theorem sum_selected {R : Type} [CommSemiring R] (f : (Fin 11 ↪ Fin 14) → R) :
    (∑ p : Equiv.Perm (Fin 14), f (selected p)) = 6 * ∑ a : Fin 11 ↪ Fin 14, f a := by
  classical
  have reindex : (∑ p : Equiv.Perm (Fin 14), f (selected p)) =
      ∑ p : Fin 14 ↪ Fin 14, f (restrict 11 (restrict 12 (restrict 13 p))) :=
    (Equiv.embeddingEquivOfFinite (Fin 14)).symm.sum_comp
      (fun p => f (restrict 11 (restrict 12 (restrict 13 p))))
  rw [reindex]
  rw [sum_restrict 13 (fun p => f (restrict 11 (restrict 12 p))),
      sum_restrict 12 (fun p => f (restrict 11 p)), sum_restrict 11 f]
  simp only [card_fin]
  calc
    _ = (((14-13 : Nat) : R) * ((14-12 : Nat) : R) * ((14-11 : Nat) : R)) * ∑ a, f a := by
      rw [mul_assoc, mul_assoc]
    _ = _ := by norm_num

theorem sum_selected_inverse {R : Type} [CommSemiring R] (f : (Fin 11 ↪ Fin 14) → R) :
    (∑ p : Equiv.Perm (Fin 14), f (selected p.symm)) = 6 * ∑ a : Fin 11 ↪ Fin 14, f a :=
  ((Equiv.symmEquiv (Fin 14) (Fin 14)).sum_comp (f ∘ selected)).trans (sum_selected f)

noncomputable def positions {n : Nat} (s : Fin (n+1) → Equiv.Perm W) (i : Fin (n+1)) : Equiv.Perm W :=
  Fin.induction (motive := fun _ => Equiv.Perm W) (s 0) (fun j prev => prev.trans (s j.succ)) i

noncomputable def steps {n : Nat} (p : Fin (n+1) → Equiv.Perm W) : Fin (n+1) → Equiv.Perm W :=
  Fin.cases (p 0) (fun j => (p j.castSucc).symm.trans (p j.succ))

theorem positions_succ {n : Nat} (s : Fin (n+1) → Equiv.Perm W) (i : Fin n) :
    positions s i.succ = (positions s i.castSucc).trans (s i.succ) := by simp [positions]

theorem positions_steps {n : Nat} (p : Fin (n+1) → Equiv.Perm W) : positions (steps p) = p := by
  funext i
  induction i using Fin.induction with
  | zero => simp [positions, steps]
  | succ i ih =>
    rw [positions_succ, ih, steps, Fin.cases_succ]
    exact Equiv.ext fun x => by simp

theorem steps_positions {n : Nat} (s : Fin (n+1) → Equiv.Perm W) : steps (positions s) = s := by
  funext i
  induction i using Fin.cases with
  | zero => simp [steps, positions]
  | succ i =>
    rw [steps, Fin.cases_succ, positions_succ]
    exact Equiv.ext fun x => by simp

noncomputable def routingEquiv (n : Nat) : (Fin (n+1) → Equiv.Perm W) ≃ (Fin (n+1) → Equiv.Perm W) :=
  ⟨positions, steps, steps_positions, positions_steps⟩

end FinalSwitch

namespace SwitchGraph.Witness

open Subdivision

abbrev Slice := Fin 48
abbrev PathEdge := Fin 673
abbrev SpokeEdge := Slice × Wire
abbrev TracedEdge := (PathEdge ⊕ SpokeEdge) ⊕ Route

noncomputable def spokeSlot (i : SpokeEdge) : Fin 672 := finProdFinEquiv i

noncomputable def spineLabel (e : PathEdge ⊕ SpokeEdge) : CoreEdge :=
  match e with
  | .inl k => ⟨if k.val = 0 then 1344 else k.val+671, by have := k.isLt; split <;> omega⟩
  | .inr i => ⟨(spokeSlot i).val, (spokeSlot i).isLt.trans (by decide)⟩

theorem spineLabel_inj : Injective spineLabel := by
  rintro (a | a) (b | b) h
  · have eq : (if a.val = 0 then 1344 else a.val+671) = (if b.val = 0 then 1344 else b.val+671) :=
      congrArg Fin.val h
    have ha := a.isLt
    have hb := b.isLt
    have e : a = b := Fin.ext (by split_ifs at eq <;> omega)
    exact congrArg Sum.inl e
  · have eq : (if a.val = 0 then 1344 else a.val+671) = (spokeSlot b).val := congrArg Fin.val h
    have hb := (spokeSlot b).isLt
    split_ifs at eq <;> omega
  · have eq : (spokeSlot a).val = (if b.val = 0 then 1344 else b.val+671) := congrArg Fin.val h
    have ha := (spokeSlot a).isLt
    split_ifs at eq <;> omega
  · have eq : (spokeSlot a).val = (spokeSlot b).val := congrArg (fun f : CoreEdge => f.val) h
    exact congrArg Sum.inr (finProdFinEquiv.injective (Fin.ext eq))

noncomputable def spineEquiv : PathEdge ⊕ SpokeEdge ≃ CoreEdge :=
  Equiv.ofBijective spineLabel ((Fintype.bijective_iff_injective_and_card _).2
    ⟨spineLabel_inj, by simp [PathEdge, SpokeEdge, Slice, CoreEdge]⟩)

noncomputable def before (p : SwitchOrders) : SwitchOrders :=
  Fin.cases (Equiv.refl Wire) (fun i => FinalSwitch.positions p i.castSucc)

theorem steps_from_before (p : SwitchOrders) (s : Switch) :
    (before p s).trans (p s) = FinalSwitch.positions p s := by
  induction s using Fin.cases with
  | zero => simp [before, FinalSwitch.positions]
  | succ i => rw [FinalSwitch.positions_succ, before, Fin.cases_succ]

noncomputable def beforeEquiv (p : SwitchOrders) : Equiv.Perm Route := permuteRoute (before p)

noncomputable def tracedEnds (p : SwitchOrders) : TracedEdge → CoreVertex × CoreVertex
  | .inl e => coreEnds (spineLabel e)
  | .inr (s,w) => (routeStart (index (s, before p s w)),
      routeFinish (index (s, FinalSwitch.positions p s w)))

theorem tracedEnds_eq (p : SwitchOrders) (e : TracedEdge) :
    Sum.elim coreEnds (routeEnds p) ((spineEquiv.sumCongr (beforeEquiv p)) e) = tracedEnds p e := by
  rcases e with e | ⟨s,w⟩
  · rfl
  · change (routeStart (index (s, before p s w)), routeFinish (index (s, p s (before p s w)))) = _
    have h := congrArg (fun σ : Equiv.Perm Wire => σ w) (steps_from_before p s)
    rw [Equiv.trans_apply] at h
    rw [h]
    rfl

set_option maxRecDepth 4000 in
noncomputable def tracedFlowEquiv (p : SwitchOrders) (K : Type) [AddCommGroup K] :
    Currents (supportShape (matchingSupport p)) K ≃ Currents (tracedEnds p) K :=
  (matchingFlowEquiv p K).trans ((Subdivision.relabel (Equiv.refl CoreVertex)
    (spineEquiv.sumCongr (beforeEquiv p)) (fun _ => false) (tracedEnds p)
    (Sum.elim coreEnds (routeEnds p)) (fun e => by
      rw [tracedEnds_eq]
      rcases tracedEnds p e with ⟨a,b⟩
      rfl)).symm)

end SwitchGraph.Witness

namespace SwitchGraph.Witness


set_option maxRecDepth 4000 in
noncomputable def hubVertex (t : Fin 672) : CoreVertex := ⟨2*t.val, by have := t.isLt; omega⟩
set_option maxRecDepth 4000 in
noncomputable def wireVertex (t : Fin 672) : CoreVertex := ⟨2*t.val+1, by have := t.isLt; omega⟩

set_option maxRecDepth 4000 in
noncomputable def leftCap (j : Wire) : CoreVertex := ⟨1344+j.val/3, by have := j.isLt; omega⟩

set_option maxRecDepth 4000 in
noncomputable def rightCap (j : Wire) : CoreVertex :=
  ⟨if j.val = 0 then 1350 else if j.val < 11 then 1351+(j.val-1)/2 else 1349, by
    have := j.isLt
    split
    · decide
    · split <;> omega⟩

set_option maxRecDepth 4000 in
noncomputable def rowWiring (p : SwitchOrders) (i : Slice) : Equiv.Perm Wire :=
  FinalSwitch.positions p i.castSucc

set_option maxRecDepth 4000 in
noncomputable def farWiring (p : SwitchOrders) : Equiv.Perm Wire :=
  FinalSwitch.positions p (Fin.last 48)

set_option maxRecDepth 4000 in
noncomputable def wireInRow (p : SwitchOrders) (i : Slice) (w : Wire) : CoreVertex :=
  wireVertex (spokeSlot (i, rowWiring p i w))

set_option maxRecDepth 4000 in
theorem traced_spoke (p : SwitchOrders) (i : SpokeEdge) :
    tracedEnds p (.inl (.inr i)) = (hubVertex (spokeSlot i), wireVertex (spokeSlot i)) := by
  have h := (spokeSlot i).isLt
  change coreEnds (spineLabel (.inr i)) = _
  simp only [coreEnds, spineLabel, h, if_true]
  exact Prod.ext (Fin.ext (Nat.mod_eq_of_lt (by omega))) (Fin.ext (Nat.mod_eq_of_lt (by omega)))

set_option maxRecDepth 4000 in
theorem traced_path_first (p : SwitchOrders) :
    tracedEnds p (.inl (.inl 0)) = (leftCap 13, hubVertex 0) := rfl

set_option maxRecDepth 4000 in
theorem traced_path_last (p : SwitchOrders) :
    tracedEnds p (.inl (.inl (Fin.last 672))) = (hubVertex (Fin.last 671), rightCap 0) := rfl

set_option maxRecDepth 4000 in
theorem traced_path_inner (p : SwitchOrders) (t : Fin 671) :
    tracedEnds p (.inl (.inl t.succ.castSucc)) = (hubVertex t.castSucc, hubVertex t.succ) := by
  have h := t.isLt
  change coreEnds (spineLabel (.inl t.succ.castSucc)) = _
  simp only [spineLabel, Fin.val_succ, Fin.val_castSucc, Nat.add_one_ne_zero, if_false, coreEnds]
  have lo : ¬ t.val + 1 + 671 < 672 := by omega
  have hi : t.val + 1 + 671 < 1343 := by omega
  rw [if_neg lo, if_pos hi]
  apply Prod.ext <;> apply Fin.ext <;> simp only [Fin.val_ofNat, hubVertex, Fin.val_castSucc, Fin.val_succ]
  all_goals rw [Nat.mod_eq_of_lt (by omega)]; omega

set_option maxRecDepth 4000 in
set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem routeStart_val (i : LeftIndex) : (routeStart i).val =
    if i.val < 14 then 1344+i.val/3 else 2*(i.val-14)+1 := by
  have h := i.isLt
  change (if i.val < 14 then 1344+i.val/3 else 2*(i.val-14)+1)%1356 = _
  apply Nat.mod_eq_of_lt
  split <;> omega

private theorem routeFinish_val (i : LeftIndex) : (routeFinish i).val =
    if i.val < 672 then 2*i.val+1
    else if i.val-672 = 0 then 1350 else if i.val-672 < 11 then 1351+(i.val-672-1)/2 else 1349 := by
  have h := i.isLt
  change (if i.val < 672 then 2*i.val+1
    else if i.val-672 = 0 then 1350 else if i.val-672 < 11 then 1351+(i.val-672-1)/2 else 1349)%1356 = _
  apply Nat.mod_eq_of_lt
  split
  · omega
  · split
    · decide
    · split <;> omega

private theorem wire_first_pair (a b : Wire) :
    (routeStart (index (0,a)), routeFinish (index (0,b))) =
      (leftCap a, wireVertex (spokeSlot (0,b))) := by
  have ha := a.isLt
  have hb : b.val < 672 := b.isLt.trans (by decide)
  apply Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · change (routeStart (index (0,a))).val = 1344+a.val/3
    rw [routeStart_val, show (index (0,a)).val = a.val from rfl, if_pos ha]
  · change (routeFinish (index (0,b))).val = 2*b.val+1
    rw [routeFinish_val, show (index (0,b)).val = b.val from rfl, if_pos hb]

private theorem wire_last_pair (a b : Wire) :
    (routeStart (index (Fin.last 48,a)), routeFinish (index (Fin.last 48,b))) =
      (wireVertex (spokeSlot (Fin.last 47,a)), rightCap b) := by
  have ha := a.isLt
  have hb := b.isLt
  apply Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · change (routeStart (index (Fin.last 48,a))).val = 2*(a.val+658)+1
    rw [routeStart_val, show (index (Fin.last 48,a)).val = a.val+672 from rfl, if_neg (by omega)]
    omega
  · change (routeFinish (index (Fin.last 48,b))).val =
      if b.val = 0 then 1350 else if b.val < 11 then 1351+(b.val-1)/2 else 1349
    rw [routeFinish_val, show (index (Fin.last 48,b)).val = b.val+672 from rfl,
      if_neg (by omega), Nat.add_sub_cancel]

private theorem wire_inner_pair (i : Fin 47) (a b : Wire) :
    (routeStart (index (i.succ.castSucc,a)), routeFinish (index (i.succ.castSucc,b))) =
      (wireVertex (spokeSlot (i.castSucc,a)), wireVertex (spokeSlot (i.succ,b))) := by
  have hi := i.isLt
  have ha := a.isLt
  have hb := b.isLt
  apply Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · change (routeStart (index (i.succ.castSucc,a))).val = 2*(a.val+14*i.val)+1
    rw [routeStart_val, show (index (i.succ.castSucc,a)).val = a.val+14*(i.val+1) from rfl,
      if_neg (by omega)]
    omega
  · change (routeFinish (index (i.succ.castSucc,b))).val = 2*(b.val+14*(i.val+1))+1
    rw [routeFinish_val, show (index (i.succ.castSucc,b)).val = b.val+14*(i.val+1) from rfl,
      if_pos (by omega)]

set_option maxRecDepth 4000 in
theorem traced_wire_first (p : SwitchOrders) (w : Wire) :
    tracedEnds p (.inr (0,w)) = (leftCap w, wireInRow p 0 w) :=
  wire_first_pair w (rowWiring p 0 w)

set_option maxRecDepth 4000 in
theorem traced_wire_last (p : SwitchOrders) (w : Wire) :
    tracedEnds p (.inr (Fin.last 48,w)) = (wireInRow p (Fin.last 47) w, rightCap (farWiring p w)) :=
  wire_last_pair (rowWiring p (Fin.last 47) w) (farWiring p w)

set_option maxRecDepth 4000 in
theorem traced_wire_inner (p : SwitchOrders) (i : Fin 47) (w : Wire) :
    tracedEnds p (.inr (i.succ.castSucc,w)) = (wireInRow p i.castSucc w, wireInRow p i.succ w) :=
  wire_inner_pair i (rowWiring p i.castSucc w) (rowWiring p i.succ w)

end SwitchGraph.Witness

namespace SwitchGraph.Witness


variable {G : Type} [AddCommGroup G]

set_option maxRecDepth 4000 in
noncomputable def weightedEdge (d : CoreVertex → G →+ G) (e : CoreVertex × CoreVertex) (x : G) : G :=
  d e.1 x - d e.2 x

set_option maxRecDepth 4000 in
theorem path_contributions (p : SwitchOrders) (f : PathEdge → G)
    (d : CoreVertex → G →+ G) :
    (∑ k, weightedEdge d (tracedEnds p (.inl (.inl k))) (f k)) =
      d (leftCap 13) (f 0) - d (rightCap 0) (f (Fin.last 672)) +
      ∑ k : Fin 672, d (hubVertex k) (f k.succ - f k.castSucc) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (n := 671)]
  simp only [Fin.succ_castSucc, traced_path_first, traced_path_last, traced_path_inner, weightedEdge, map_sub,
    Fin.succ_last, sum_sub_distrib]
  rw [Fin.sum_univ_castSucc (fun k : Fin 672 => d (hubVertex k) (f k.succ)),
    Fin.sum_univ_succ (fun k : Fin 672 => d (hubVertex k) (f k.castSucc))]
  simp only [Fin.succ_castSucc, Fin.succ_last, Fin.castSucc_zero]
  abel

set_option maxRecDepth 4000 in
theorem wire_contributions (p : SwitchOrders) (w : Wire) (f : Switch → G)
    (d : CoreVertex → G →+ G) :
    (∑ k, weightedEdge d (tracedEnds p (.inr (k, w))) (f k)) =
      d (leftCap w) (f 0) - d (rightCap (farWiring p w)) (f (Fin.last 48)) +
      ∑ i : Slice, d (wireInRow p i w) (f i.succ - f i.castSucc) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (n := 47)]
  simp only [Fin.succ_castSucc, traced_wire_first, traced_wire_last, traced_wire_inner, weightedEdge, map_sub,
    Fin.succ_last, sum_sub_distrib]
  rw [Fin.sum_univ_castSucc (fun i : Slice => d (wireInRow p i w) (f i.succ)),
    Fin.sum_univ_succ (fun i : Slice => d (wireInRow p i w) (f i.castSucc))]
  simp only [Fin.succ_castSucc, Fin.succ_last, Fin.castSucc_zero]
  abel

set_option maxRecDepth 4000 in
noncomputable def spineCurrent (x : TracedEdge → G) (k : PathEdge) := x (.inl (.inl k))
set_option maxRecDepth 4000 in
noncomputable def spokeCurrent (x : TracedEdge → G) (i : Slice) (j : Wire) := x (.inl (.inr (i,j)))
set_option maxRecDepth 4000 in
noncomputable def strandCurrent (x : TracedEdge → G) (k : Switch) (w : Wire) := x (.inr (k,w))

set_option maxRecDepth 4000 in
theorem weighted_incidence (p : SwitchOrders) (x : TracedEdge → G)
    (d : CoreVertex → G →+ G) :
    (∑ e, weightedEdge d (tracedEnds p e) (x e)) =
      (d (leftCap 13) (spineCurrent x 0) + ∑ w, d (leftCap w) (strandCurrent x 0 w)) -
      (d (rightCap 0) (spineCurrent x (Fin.last 672)) +
        ∑ j, d (rightCap j) (strandCurrent x (Fin.last 48) ((farWiring p).symm j))) +
      (∑ i : Slice, ∑ j : Wire, d (hubVertex (spokeSlot (i,j)))
        (spineCurrent x (spokeSlot (i,j)).succ - spineCurrent x (spokeSlot (i,j)).castSucc +
          spokeCurrent x i j)) +
      (∑ i : Slice, ∑ w : Wire, d (wireInRow p i w)
        (strandCurrent x i.succ w - strandCurrent x i.castSucc w - spokeCurrent x i (rowWiring p i w))) := by
  simp only [sum_sum_type, sum_prod_type]
  change (∑ k, weightedEdge d (tracedEnds p (.inl (.inl k))) (spineCurrent x k)) +
      (∑ i, ∑ j, weightedEdge d (tracedEnds p (.inl (.inr (i,j)))) (spokeCurrent x i j)) +
      (∑ k, ∑ w, weightedEdge d (tracedEnds p (.inr (k,w))) (strandCurrent x k w)) = _
  rw [path_contributions, sum_comm (s := (univ : Finset Switch))]
  simp_rw [wire_contributions, traced_spoke, weightedEdge, sum_add_distrib, sum_sub_distrib]
  have hubs (f : Fin 672 → G) : (∑ k, f k) = ∑ i : Slice, ∑ j : Wire, f (spokeSlot (i,j)) := by
    have h := Equiv.sum_comp (finProdFinEquiv (m := 48) (n := 14)) f
    simpa only [sum_prod_type, spokeSlot] using h.symm
  rw [hubs (fun k => d (hubVertex k) (spineCurrent x k.succ - spineCurrent x k.castSucc))]
  have right : (∑ w, d (rightCap (farWiring p w)) (strandCurrent x (Fin.last 48) w)) =
      ∑ j, d (rightCap j) (strandCurrent x (Fin.last 48) ((farWiring p).symm j)) := by
    rw [← Equiv.sum_comp (farWiring p).symm (fun w => d (rightCap (farWiring p w))
      (strandCurrent x (Fin.last 48) w))]
    simp only [Equiv.apply_symm_apply]
  have spokes : (∑ i : Slice, ∑ j : Wire, d (wireVertex (spokeSlot (i,j))) (spokeCurrent x i j)) =
      ∑ i : Slice, ∑ w : Wire, d (wireInRow p i w) (spokeCurrent x i (rowWiring p i w)) := by
    apply sum_congr rfl
    intro i _
    exact (Equiv.sum_comp (rowWiring p i) (fun j => d (wireVertex (spokeSlot (i,j))) (spokeCurrent x i j))).symm
  rw [right, spokes, sum_comm (s := (univ : Finset Wire))]
  simp only [map_add, map_sub, sum_add_distrib, sum_sub_distrib]
  abel

end SwitchGraph.Witness

namespace MoharBridge

section Transport

variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)

private theorem mapIf (p : Prop) [Decidable p] (u v : R) :
    φ (if p then u else v) = if p then φ u else φ v := by split <;> rfl

private theorem mapReplace (f : State → R) (g : State → S)
    (hf : ∀ s, φ (f s) = g s) (rest more : State) (r : Nat → Nat) :
    φ (replaceBlocks rest more r f) = replaceBlocks rest more r g := by
  simp only [replaceBlocks, mapIf, map_zero, hf]

theorem map_phase (a b : R) (f : State → R) (g : State → S)
    (hf : ∀ s, φ (f s) = g s) (j : Fin 14) (s : State) :
    φ (phase a b j f s) = phase (φ a) (φ b) j g s := by
  simp only [phase, selectedBlock, map_list_sum, List.map_map, Function.comp_def,
    mapIf, map_zero, map_mul, map_add, map_sub, map_ofNat, map_natCast, mapReplace φ f g hf]

theorem map_closePair (a b : R) (f : State → R) (g : State → S)
    (hf : ∀ s, φ (f s) = g s) (hubFirst : Bool) (s : State) :
    φ (closePair hubFirst a b f s) = closePair hubFirst (φ a) (φ b) g s := by
  simp only [closePair, map_list_sum, List.map_map, Function.comp_def,
    mapIf, map_zero, map_mul, map_sub, map_natCast, mapReplace φ f g hf]

theorem map_cap (a b : R) (s : State) : φ (cap a b s) = cap (φ a) (φ b) s := by
  simp only [cap, map_mul, map_pow, map_list_prod, List.map_map, Function.comp_def,
    map_add, map_sub, map_neg, map_one]

theorem map_layer (a b : R) (f : State → R) (g : State → S)
    (hf : ∀ s, φ (f s) = g s) (s : State) :
    φ (layer a b f s) = layer (φ a) (φ b) g s := by
  unfold layer
  generalize finRange 14 = js
  induction js generalizing s with
  | nil => exact hf s
  | cons j js ih => exact map_phase φ a b _ _ ih j s

private theorem mapIter (op : (State → R) → State → R) (op' : (State → S) → State → S)
    (hop : ∀ f g, (∀ s, φ (f s) = g s) → ∀ s, φ (op f s) = op' g s)
    (f : State → R) (g : State → S) (hf : ∀ s, φ (f s) = g s) (n : Nat) (s : State) :
    φ (op^[n] f s) = op'^[n] g s := by
  induction n generalizing s with
  | zero => exact hf s
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    exact hop _ _ ih s

theorem map_raw (a b : R) (n : Nat) : φ (raw a b n) = raw (φ a) (φ b) n :=
  mapIter φ _ _ (map_layer φ a b) _ _
    (map_closePair φ a b _ _
      (mapIter φ _ _ (fun _ _ h => map_closePair φ a b _ _ h false)
        _ _ (map_cap φ a b) 5) true) n root

end Transport

end MoharBridge

namespace MoharBridge

noncomputable def flag (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

section
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem spoke_same (x y : G) (hx : x ≠ 0) (hy : y ≠ 0) :
    (∑ z : G, flag (z ≠ 0 ∧ z ≠ x+y ∧ z ≠ x)) =
      (Fintype.card G : ℤ) - 3 + flag (x+y = 0) := by
  have hxy : x+y ≠ x := by simpa using hy
  by_cases ht : x+y = 0
  · have point (z : G) : flag (z ≠ 0 ∧ z ≠ x+y ∧ z ≠ x) =
        1 - flag (z=0) - flag (z=x) := by
      by_cases hz : z=0 <;> by_cases h : z=x <;> simp_all [flag]
    simp only [point, sum_sub_distrib]
    simp [flag, ht]
    ring
  · have point (z : G) : flag (z ≠ 0 ∧ z ≠ x+y ∧ z ≠ x) =
        1 - flag (z=0) - flag (z=x+y) - flag (z=x) := by
      by_cases hz : z=0 <;> by_cases h : z=x <;> by_cases k : z=x+y <;> simp_all [flag]
    simp only [point, sum_sub_distrib]
    simp [flag, ht]
    ring

end
section
variable {G : Type*} [AddCommGroup G] [DecidableEq G]


theorem spoke_distinct (x y u v : G) (hx : x ≠ 0) (hy : y ≠ 0) :
    flag (u+v=x+y ∧ u≠0 ∧ v≠0 ∧ u≠x) =
      flag (u+v=x+y) - flag (u=x ∧ v=y) - flag (u=0 ∧ v=x+y) -
      flag (u=x+y ∧ v=0) + flag (u=0 ∧ v=0 ∧ x+y=0) := by
  unfold flag
  split_ifs <;> grind

end
section
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

noncomputable def spokeKernel (F : G → G → ℤ) (x y : G) : ℤ :=
  ∑ z : G, flag (z ≠ 0 ∧ z ≠ x+y ∧ z ≠ x) * F z (x+y-z)

theorem kernel_same (x y t : G) (hx : x ≠ 0) (hy : y ≠ 0) :
    spokeKernel (fun u v => flag (u+v=t)) x y =
      ((Fintype.card G : ℤ)-3) * flag (x+y=t) + flag (x+y=0 ∧ t=0) := by
  have h (z : G) : z + (x+y-z) = x+y := by rw [add_comm z, sub_add_cancel]
  simp only [spokeKernel, h, ← sum_mul, spoke_same x y hx hy, add_mul]
  by_cases a : x+y=0 <;> by_cases b : x+y=t <;> simp_all [flag]
  exact Ne.symm b

theorem kernel_distinct (x y u v : G) (hx : x ≠ 0) (hy : y ≠ 0) :
    spokeKernel (fun z w => flag (z=u ∧ w=v)) x y =
      flag (u+v=x+y) - flag (u=x ∧ v=y) - flag (u=0 ∧ v=x+y) -
      flag (u=x+y ∧ v=0) + flag (u=0 ∧ v=0 ∧ x+y=0) := by
  rw [← spoke_distinct x y u v hx hy]
  unfold spokeKernel
  rw [Finset.sum_eq_single u]
  · unfold flag
    split_ifs <;> grind
  · intro z _ h
    simp [flag, h]
  · simp

theorem closure_same :
    (∑ z : G, flag (z ≠ 0)) = (Fintype.card G : ℤ) - 1 := by
  have h (z : G) : flag (z≠0) = 1 - flag (z=0) := by by_cases z=0 <;> simp [flag, *]
  simp only [h, sum_sub_distrib]
  simp [flag]

theorem closure_distinct (u v : G) :
    (∑ z : G, if z = u then flag (z ≠ 0 ∧ -z = v) else 0) =
      flag (u+v=0) - flag (u=0 ∧ v=0) := by
  simp only [Finset.sum_ite_eq', mem_univ, if_true]
  unfold flag
  split_ifs <;> grind

noncomputable def wordsWithSum : Nat → G → ℤ
  | 0, s => flag (s=0)
  | n+1, s => ∑ z ∈ univ.erase (0 : G), wordsWithSum n (s-z)

theorem words_formula (r : Nat) (s : G) :
    (Fintype.card G : ℤ) * wordsWithSum r s =
      (Fintype.card G - 1 : ℤ)^r + ((Fintype.card G : ℤ)*flag (s=0)-1)*(-1)^r := by
  let q : ℤ := Fintype.card G
  change q * wordsWithSum r s = (q-1)^r + (q*flag (s=0)-1)*(-1)^r
  have hc : (((univ.erase (0 : G)).card : Nat) : ℤ) = q-1 := by
    rw [Finset.card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub]
    · rfl
    · exact Fintype.card_pos
  induction r generalizing s with
  | zero => simp [wordsWithSum]
  | succ n ih =>
    have hits : (∑ z ∈ univ.erase (0 : G), flag (s-z=0)) = flag (s≠0) := by
      simp [flag, sub_eq_zero]
    rw [wordsWithSum, mul_sum]
    simp only [ih, sum_add_distrib,
      ← sum_mul, sum_sub_distrib, ← mul_sum, hits,
      Finset.sum_const, nsmul_eq_mul, hc, pow_succ]
    by_cases hs : s=0 <;> simp [flag, hs] <;> ring

end
end MoharBridge
namespace MoharBridge

inductive BoundaryEnd
  | hub
  | wire (w : Fin 14)
  deriving DecidableEq

noncomputable def boundaryNames : Option (Fin 14) ≃ BoundaryEnd where
  toFun
    | none => .hub
    | some w => .wire w
  invFun
    | .hub => none
    | .wire w => some w
  left_inv := by intro w; cases w <;> rfl
  right_inv := by intro e; cases e <;> rfl

noncomputable instance : Fintype BoundaryEnd := Fintype.ofEquiv (Option (Fin 14)) boundaryNames

noncomputable def initialBlocks : List (List BoundaryEnd) :=
  ((finRange 4).map fun i => (finRange 3).map fun j =>
    .wire ⟨3*i.val+j.val, by have := i.isLt; have := j.isLt; omega⟩) ++
    [[.wire 12, .wire 13, .hub]]

noncomputable def pack (visited : Fin 14 → Bool) (p : List BoundaryEnd) : Nat :=
  (p.map fun e => match e with
    | .hub => 16
    | .wire w => if visited w then 32 else 1).sum

theorem initial_packing : (initialBlocks.map (pack fun _ => false)).mergeSort = root := by
  have h : initialBlocks.map (pack fun _ => false) = root := rfl
  rw [h]
  exact List.mergeSort_eq_self (r := (· ≤ ·)) (by decide : root.Pairwise (· ≤ ·))

end MoharBridge

namespace MoharBridge
open scoped Classical
section

abbrev Prefix (n : Nat) := Fin n ↪ Fin 14

noncomputable def splitLast (n : Nat) : Prefix (n+1) ≃ Σ p : Prefix n, ↥(Set.range p)ᶜ :=
  (Equiv.embeddingCongr finSuccEquivLast (Equiv.refl _)).trans
    (Embedding.optionEmbeddingEquiv _ _)

theorem append_old {n : Nat} (p : Prefix n) (w : ↥(Set.range p)ᶜ) (i : Fin n) :
    (splitLast n).symm ⟨p,w⟩ i.castSucc = p i := by
  change Option.elim' w.val p (finSuccEquivLast i.castSucc) = p i
  rw [finSuccEquivLast_castSucc]
  rfl

theorem append_last {n : Nat} (p : Prefix n) (w : ↥(Set.range p)ᶜ) :
    (splitLast n).symm ⟨p,w⟩ (Fin.last n) = w.val := by
  change Option.elim' w.val p (finSuccEquivLast (Fin.last n)) = w.val
  rw [finSuccEquivLast_last]
  rfl

noncomputable def chooseNames : (n : Nat) → (Prefix n → ℤ) → ℤ
  | 0, f => f Embedding.ofIsEmpty
  | n+1, f => chooseNames n fun p => ∑ w : ↥(Set.range p)ᶜ, f ((splitLast n).symm ⟨p,w⟩)

theorem chooseNames_eq (n : Nat) (f : Prefix n → ℤ) : chooseNames n f = ∑ p, f p := by
  induction n with
  | zero =>
    rw [Fintype.sum_unique]
    exact congrArg f (Subsingleton.elim Embedding.ofIsEmpty _)
  | succ n ih =>
    rw [chooseNames, ih, ← Fintype.sum_sigma']
    exact (splitLast n).symm.sum_comp f

theorem layer_orders (f : Equiv.Perm (Fin 14) → ℤ) :
    chooseNames 14 (fun p => f ((Equiv.embeddingEquivOfFinite _) p).symm) = ∑ σ, f σ := by
  rw [chooseNames_eq]
  exact ((Equiv.embeddingEquivOfFinite (Fin 14)).trans (Equiv.symmEquiv _ _)).sum_comp f

end
end MoharBridge

namespace MoharInvariant
open MoharBridge

abbrev Block := List BoundaryEnd
abbrev Blocks := List Block
abbrev Seen := Fin 14 → Bool

structure Boundary where
  seen : Seen
  blocks : Blocks

noncomputable def Boundary.packed (S : Boundary) : State := (S.blocks.map (pack S.seen)).mergeSort

noncomputable def initial : Boundary := ⟨fun _ => false, initialBlocks⟩

theorem packed_initial : initial.packed = root := initial_packing

noncomputable def multiplicity (v : Seen) (b : Block) (k : Nat) :=
  b.countP fun e => pack v [e] == k

noncomputable def Fits (v : Seen) (b : Block) : Prop :=
  multiplicity v b 1 < 16 ∧ multiplicity v b 16 < 2 ∧ multiplicity v b 32 < 16

@[simp] theorem pack_append (v : Seen) (p r : Block) :
    pack v (p ++ r) = pack v p + pack v r := by simp [pack]

theorem pack_cons (v : Seen) (e : BoundaryEnd) (p : Block) :
    pack v (e :: p) = pack v [e] + pack v p := by simp [pack]

theorem pack_digits (v : Seen) (b : Block) :
    pack v b = multiplicity v b 1 + 16 * multiplicity v b 16 + 32 * multiplicity v b 32 ∧
    b.length = multiplicity v b 1 + multiplicity v b 16 + multiplicity v b 32 := by
  induction b with
  | nil => simp [pack, multiplicity]
  | cons e b ih =>
    cases e with
    | wire w => cases h : v w <;> simp [multiplicity, pack, h] at ih ⊢ <;> omega
    | hub => simp [multiplicity, pack] at ih ⊢; omega

theorem decode (v : Seen) (b : Block) (h : Fits v b) :
    digit (pack v b) 1 = multiplicity v b 1 ∧
    digit (pack v b) 16 = multiplicity v b 16 ∧
    digit (pack v b) 32 = multiplicity v b 32 := by
  obtain ⟨_, _, _⟩ := h
  have := (pack_digits v b).1
  simp only [digit, if_pos, if_neg (by decide : (1 : Nat) ≠ 16), if_neg (by decide : (32 : Nat) ≠ 16)]
  omega

theorem block_size (v : Seen) (b : Block) (h : Fits v b) :
    blockSize (pack v b) = b.length := by
  obtain ⟨a,d,c⟩ := decode v b h
  simp only [blockSize, a, d, c, (pack_digits v b).2]

theorem empty_code (v : Seen) (b : Block) : pack v b = 0 ↔ b = [] := by
  have := pack_digits v b
  rw [← List.length_eq_zero_iff]
  omega

theorem singleton_code (v : Seen) (b : Block) (h : Fits v b) :
    [1,16,32].contains (pack v b) = true ↔ b.length = 1 := by
  have hs := block_size v b h
  constructor
  · simp only [List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h | h) <;> rw [h] at hs <;> exact hs.symm
  · intro h₁
    obtain ⟨e, rfl⟩ := List.length_eq_one_iff.mp h₁
    cases e with
    | wire w => cases h : v w <;> simp [pack, h]
    | hub => simp [pack]

theorem reset_code (v : Seen) (b : Block) (h : Fits v b) :
    pack (fun _ => false) b = pack v b - digit (pack v b) 32 * 32 + digit (pack v b) 32 := by
  have step : pack (fun _ => false) b + 31 * multiplicity v b 32 = pack v b := by
    clear h
    induction b with
    | nil => simp [pack, multiplicity]
    | cons e b ih =>
      cases e with
      | wire w => cases h : v w <;> simp [multiplicity, pack, h] at ih ⊢ <;> omega
      | hub => simp [multiplicity, pack] at ih ⊢; omega
  rw [(decode v b h).2.2]
  have := (pack_digits v b).1
  omega

noncomputable def indicator {G : Type*} [AddCommGroup G] [DecidableEq G]
    (bs : Blocks) (x : BoundaryEnd → G) : ℤ :=
  (bs.map fun p => flag ((p.map x).sum = 0)).prod

end MoharInvariant

namespace MoharInvariant
open MoharBridge

private theorem mem_initial (e : BoundaryEnd) : e ∈ initialBlocks.flatten := by
  cases e with
  | hub => decide
  | wire w => exact (by decide : ∀ j : Fin 14, BoundaryEnd.wire j ∈ initialBlocks.flatten) w

private noncomputable def kind : BoundaryEnd → Nat
  | .wire _ => 1
  | .hub => 16

theorem fits_of_nodup (v : Seen) {b : Block} (hb : b.Nodup) : Fits v b := by
  obtain ⟨l, perm, subl⟩ := List.subperm_of_subset hb (fun e _ => mem_initial e)
  have bound (k : Nat) (hk : k ∈ [1,16,32]) : multiplicity v b k < (if k = 16 then 2 else 16) := by
    let t := if k = 32 then 1 else k
    have incl : b.countP (fun e => pack v [e] == k) ≤ b.countP (fun e => kind e == t) := by
      apply List.countP_mono_left
      intro e _ he
      cases e with
      | wire w => cases h : v w <;> simp_all [pack, kind, t]
      | hub => simp_all [pack, kind, t]; omega
    have le : b.countP (fun e => kind e == t) ≤ initialBlocks.flatten.countP (fun e => kind e == t) := by
      rw [← perm.countP_eq]
      exact subl.countP_le
    apply lt_of_le_of_lt (incl.trans le)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with h | h | h <;> subst k <;> decide
  exact ⟨bound 1 (by decide), bound 16 (by decide), bound 32 (by decide)⟩

noncomputable def selectedEnds (v : Seen) (p : Block) (k : Nat) : List BoundaryEnd :=
  p.filter (fun e => pack v [e] == k)

theorem selected_mem (v : Seen) (p : Block) (k : Nat) (e : BoundaryEnd) :
    e ∈ selectedEnds v p k ↔ e ∈ p ∧ pack v [e] = k := by simp [selectedEnds]

theorem selected_count (v : Seen) (p : Block) (h : p.Nodup) (k : Nat) (hk : k = 1 ∨ k = 16) :
    (selectedEnds v p k).length = digit (pack v p) k := by
  change (p.filter _).length = _
  rw [← List.countP_eq_length_filter]
  have hd := decode v p (fits_of_nodup v h)
  rcases hk with rfl | rfl
  · exact hd.1.symm
  · exact hd.2.1.symm

private noncomputable def wireIndex : BoundaryEnd → Fin 14
  | .hub => 0
  | .wire w => w

noncomputable def selectable (v : Seen) (p : Block) := (selectedEnds v p 1).map wireIndex

theorem mem_selectable (v : Seen) (p : Block) (w : Fin 14) :
    w ∈ selectable v p ↔ BoundaryEnd.wire w ∈ p ∧ v w = false := by
  simp only [selectable, List.mem_map, selected_mem]
  constructor
  · rintro ⟨e, ⟨he,hk⟩, rfl⟩
    cases e with
    | hub => simp [pack] at hk
    | wire w => cases hw : v w <;> simp_all [pack,wireIndex]
  · rintro ⟨hw,hv⟩
    exact ⟨.wire w, ⟨hw, by simp [pack,hv]⟩, rfl⟩

theorem phase_named {R : Type*} [CommRing R] (a b : R) (j : Fin 14) (f : State → R)
    (S : Boundary) (nd : ∀ p ∈ S.blocks, p.Nodup) :
    phase a b j f S.packed =
      (S.blocks.map fun p => ((selectable S.seen p).map fun _ =>
        selectedBlock a b j f S.packed (pack S.seen p)).sum).sum := by
  let k := selectedBlock a b j f S.packed
  let term := fun z => if digit z 1 == 0 then 0 else (digit z 1 : R) * k z
  change (S.packed.map term).sum = _
  have hp : S.packed.Perm (S.blocks.map (pack S.seen)) := List.mergeSort_perm _ _
  rw [(hp.map term).sum_eq, List.map_map]
  congr 1
  apply map_congr_left
  intro p hp
  have hd := selected_count S.seen p (nd p hp) 1 (.inl rfl)
  simp only [Function.comp_apply, term, List.map_const', List.sum_replicate,
    nsmul_eq_mul, selectable, List.length_map, hd]
  by_cases h : digit (pack S.seen p) 1 = 0 <;> simp [h, k]

end MoharInvariant

namespace MoharInvariant
open MoharBridge

inductive Focus
  | same (p : Block) (rest : Blocks)
  | apart (p h : Block) (rest : Blocks)

noncomputable def Focus.glueSource (left right : BoundaryEnd) : Focus → Blocks
  | .same p r => (left :: right :: p) :: r
  | .apart p h r => (left :: p) :: (right :: h) :: r

noncomputable abbrev Focus.source (w : Fin 14) := Focus.glueSource (.wire w) .hub

noncomputable def Focus.residual : Focus → Blocks
  | .same p r => p :: r
  | .apart p h r => p :: h :: r

noncomputable def Untouched (w : Fin 14) (b : Block) := .wire w ∉ b ∧ BoundaryEnd.hub ∉ b

noncomputable def Focus.visit {R : Type*} [CommRing R] (a b : R) (w : Fin 14)
    (f : Blocks → R) : Focus → R
  | .same p r =>
    (a - 3*b) * f ((.wire w :: .hub :: p) :: r) +
      b * f (p :: [.wire w, .hub] :: r)
  | .apart p h r =>
    b * (f ((.wire w :: .hub :: (p ++ h)) :: r) -
      f ((.wire w :: p) :: (.hub :: h) :: r) -
      f (p :: (.wire w :: .hub :: h) :: r) -
      f ((.wire w :: .hub :: p) :: h :: r) +
      f (p :: h :: [.wire w, .hub] :: r))

section
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

noncomputable def oldCurrents (x : BoundaryEnd → G) (w : Fin 14) (u v : G) (e : BoundaryEnd) : G :=
  if e = .wire w then u else if e = .hub then v else x e

end
section
variable {G : Type*}

private theorem residual_sum {w : Fin 14} (x : BoundaryEnd → G) (u v : G)
    {p : Block} (h : Untouched w p) :
    p.map (oldCurrents x w u v) = p.map x := by
  apply map_congr_left
  intro e he
  have hw : e ≠ .wire w := fun eq => h.1 (eq ▸ he)
  have hh : e ≠ .hub := fun eq => h.2 (eq ▸ he)
  simp [oldCurrents, hw, hh]

end
section
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private theorem residual_indicator {w : Fin 14} (x : BoundaryEnd → G) (u v : G)
    {r : Blocks} (h : ∀ p ∈ r, Untouched w p) :
    indicator r (oldCurrents x w u v) = indicator r x := by
  unfold indicator
  congr 1
  exact map_congr_left fun p hp => by rw [residual_sum x u v (h p hp)]

end
section
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

@[simp] theorem indicator_cons (p : Block) (r : Blocks) (x : BoundaryEnd → G) :
    indicator (p :: r) x = flag ((p.map x).sum = 0) * indicator r x := rfl

end
section
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

private theorem flag_mul (P Q : Prop) [Decidable P] [Decidable Q] :
    flag P * flag Q = flag (P ∧ Q) := by by_cases P <;> by_cases Q <;> simp [flag, *]

private theorem kernel_factor (F : G → G → ℤ) (k : ℤ) (x y : G) :
    spokeKernel (fun u v => F u v * k) x y = spokeKernel F x y * k := by
  simp only [spokeKernel, sum_mul, mul_assoc]

theorem visit_currents (w : Fin 14) (d : Focus) (x : BoundaryEnd → G)
    (fresh : ∀ p ∈ d.residual, Untouched w p) (nz : ∀ e, x e ≠ 0) :
    2 * spokeKernel (fun u v => indicator (d.source w) (oldCurrents x w u v))
        (x (.wire w)) (x .hub) =
      d.visit (2 * (Fintype.card G : ℤ)) 2 w (fun bs => indicator bs x) := by
  let X := x (.wire w)
  let Y := x .hub
  cases d with
  | same p r =>
    have hp := fresh p (by simp [Focus.residual])
    have hr : ∀ t ∈ r, Untouched w t := fun t ht => fresh t (by simp [Focus.residual, ht])
    let P := (p.map x).sum
    have old (u v : G) : indicator ((.wire w :: .hub :: p) :: r) (oldCurrents x w u v) =
        flag (u + v = -P) * indicator r x := by
      simp only [indicator_cons, List.map_cons, List.sum_cons, residual_sum x u v hp,
        residual_indicator x u v hr]
      simp [oldCurrents, P, ← add_assoc, eq_neg_iff_add_eq_zero]
    simp only [Focus.source, Focus.glueSource, old, kernel_factor, kernel_same _ _ _ (nz _) (nz _)]
    simp only [Focus.visit, indicator_cons, List.map_cons, List.sum_cons, List.map_nil,
      List.sum_nil, add_zero]
    change 2 * (((_ - 3) * flag (X + Y = -P) + flag (X + Y = 0 ∧ -P = 0)) * _) = _
    simp only [eq_neg_iff_add_eq_zero, neg_eq_zero, ← add_assoc, P, X, Y]
    rw [← flag_mul]
    ring
  | apart p h r =>
    have hp := fresh p (by simp [Focus.residual])
    have hh := fresh h (by simp [Focus.residual])
    have hr : ∀ t ∈ r, Untouched w t := fun t ht => fresh t (by simp [Focus.residual, ht])
    let P := (p.map x).sum
    let H := (h.map x).sum
    have old (u v : G) : indicator ((.wire w :: p) :: (.hub :: h) :: r)
        (oldCurrents x w u v) = flag (u = -P ∧ v = -H) * indicator r x := by
      simp only [indicator_cons, List.map_cons, List.sum_cons, residual_sum x u v hp,
        residual_sum x u v hh, residual_indicator x u v hr]
      simp [oldCurrents, P, H, ← mul_assoc, flag_mul, eq_neg_iff_add_eq_zero]
    simp only [Focus.source, Focus.glueSource, old, kernel_factor, kernel_distinct _ _ _ _ (nz _) (nz _)]
    simp only [Focus.visit, indicator_cons, List.map_cons, List.sum_cons, List.map_append,
      List.sum_append, List.map_nil, List.sum_nil, add_zero]
    change 2 * ((_ - _ - _ - _ + _) * _) =
      2 * (flag (X + (Y + (P + H)) = 0) * _ -
        flag (X + P = 0) * (flag (Y + H = 0) * _) -
        flag (P = 0) * (flag (X + (Y + H) = 0) * _) -
        flag (X + (Y + P) = 0) * (flag (H = 0) * _) +
        flag (P = 0) * (flag (H = 0) * (flag (X + Y = 0) * _)))
    have eq₁ : (-P + -H = X + Y) ↔ X + (Y + (P + H)) = 0 := by
      rw [← neg_add, neg_eq_iff_add_eq_zero]; abel_nf
    have eq₂ (A B : G) : (-A = B) ↔ B + A = 0 := by rw [eq_comm, eq_neg_iff_add_eq_zero]
    dsimp only [X, Y] at eq₁ ⊢
    simp only [eq₁, eq₂, zero_add, ← flag_mul, add_assoc]
    ring

end
section
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem singleton_vanishes (x : BoundaryEnd → G) (nz : ∀ e, x e ≠ 0)
    (r : Blocks) (e : BoundaryEnd) : indicator ([e] :: r) x = 0 := by
  simp [indicator_cons, flag, nz]

end
section
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem empty_neutral (x : BoundaryEnd → G) (r : Blocks) :
    indicator ([] :: r) x = indicator r x := by simp [flag]

end
end MoharInvariant

namespace MoharInvariant
open MoharBridge

noncomputable def marked (v : Seen) (w : Fin 14) (j : Fin 14) : Seen :=
  Function.update v w (j.val != 13)

noncomputable def after (v : Seen) (w j : Fin 14) : Seen :=
  if j.val = 13 then fun _ => false else marked v w j

noncomputable def resetDigit (j : Fin 14) (z : Nat) :=
  if j.val == 13 then z - digit z 32 * 32 + digit z 32 else z

theorem pack_after (v : Seen) (w j : Fin 14) (p : Block) (h : p.Nodup) :
    resetDigit j (pack (marked v w j) p) = pack (after v w j) p := by
  by_cases hj : j.val = 13
  · simpa [resetDigit, after, hj] using
      (reset_code (marked v w j) p (fits_of_nodup _ h)).symm
  · simp [resetDigit, after, hj]

theorem pack_untouched (v : Seen) (w j : Fin 14) {p : Block} (h : .wire w ∉ p) :
    pack (marked v w j) p = pack v p := by
  unfold pack
  congr 1
  apply map_congr_left
  intro e he
  cases e with
  | wire u =>
    have hu : u ≠ w := fun eq => h (eq ▸ he)
    simp [marked, Function.update_of_ne hu]
  | hub => rfl

noncomputable def clean {R : Type*} [Zero R] (v : Seen) (f : Boundary → R) (bs : Blocks) : R :=
  if bs.any (fun p => p.length == 1) then 0
  else f ⟨v, bs.filter (fun p => !p.isEmpty)⟩

private theorem sorted_eq {a b : List Nat} (h : a.Perm b) : a.mergeSort = b.mergeSort := by
  exact congrArg (fun s : Multiset Nat => s.sort (· ≤ ·)) (Quot.sound h)

private theorem repackWith {R : Type*} [Zero R] (u v : Seen) (rename : Nat → Nat)
    (f : State → R) (r m : Blocks) (rs : State) (hr : rs.Perm (r.map (pack u)))
    (good : ∀ p ∈ r, p.length ≠ 1) (nd : ∀ p ∈ m, p.Nodup)
    (codes : ∀ p ∈ m ++ r, rename (pack u p) = pack v p) :
    replaceBlocks rs (m.map (pack u)) rename f = clean v (fun S => f S.packed) (m ++ r) := by
  have singletonTest (p : Block) (hp : p ∈ m) :
      [1,16,32].contains (pack u p) = (p.length == 1) := by
    apply Bool.eq_iff_iff.mpr
    simpa using singleton_code u p (fits_of_nodup _ (nd p hp))
  have anyEq : (m.map (pack u)).any (fun z => [1,16,32].contains z) =
      (m ++ r).any (fun p => p.length == 1) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_map, List.mem_append, beq_iff_eq]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, ht⟩
      exact ⟨p, .inl hp, beq_iff_eq.mp ((singletonTest p hp) ▸ ht)⟩
    · rintro ⟨p, hp | hp, h⟩
      · exact ⟨_, ⟨p, hp, rfl⟩, (singletonTest p hp).trans (beq_iff_eq.mpr h)⟩
      · exact (good p hp h).elim
  unfold replaceBlocks MoharBridge.singleton clean
  change (if (m.map (pack u)).any _ then _ else _) = _
  rw [anyEq]
  split
  · rfl
  congr 1
  apply sorted_eq
  have perm := (hr.append_right (m.map (pack u))).trans
    (List.perm_append_comm (l₁ := r.map (pack u)) (l₂ := m.map (pack u)))
  rw [← List.map_append] at perm
  apply ((perm.filter (· != 0)).map rename).trans
  apply List.Perm.of_eq
  rw [List.filter_map, List.map_map]
  have test : ((m ++ r).filter ((· != 0) ∘ pack u)) =
      (m ++ r).filter (fun p => !p.isEmpty) := by
    apply List.filter_congr
    intro p _
    cases p with
    | nil => rfl
    | cons e p =>
      change (pack u (e :: p) != 0) = true
      exact bne_iff_ne.mpr (fun eq => List.cons_ne_nil _ _ ((empty_code _ _).mp eq))
  rw [test]
  apply map_congr_left
  intro p hp
  exact codes p (List.mem_filter.mp hp).1

theorem repack {R : Type*} [Zero R] (v : Seen) (w j : Fin 14) (f : State → R)
    (r m : Blocks) (rs : State)
    (hr : rs.Perm (r.map (pack (marked v w j))))
    (good : ∀ p ∈ r, p.length ≠ 1)
    (nd : ∀ p ∈ m ++ r, p.Nodup) :
    (if (m.map (pack (marked v w j))).any (fun z => [1,16,32].contains z) then 0
     else f ((((rs ++ m.map (pack (marked v w j))).filter (· != 0)).map (resetDigit j)).mergeSort)) =
      clean (after v w j) (fun S => f S.packed) (m ++ r) :=
  repackWith _ _ _ f r m rs hr good (fun p hp => nd p (List.mem_append.mpr (.inl hp)))
    (fun p hp => pack_after v w j p (nd p hp))

end MoharInvariant

namespace MoharInvariant
open MoharBridge

private theorem hub_bit (v : Seen) (b : Block) (nd : b.Nodup) :
    digit (pack v b) 16 ≠ 0 ↔ BoundaryEnd.hub ∈ b := by
  rw [(decode _ _ (fits_of_nodup v nd)).2.1, ← Nat.pos_iff_ne_zero]
  unfold multiplicity
  rw [List.countP_pos_iff]
  constructor
  · rintro ⟨e, he, hc⟩
    cases e with
    | wire w => cases h : v w <;> simp [pack, h] at hc
    | hub => exact he
  · intro h
    exact ⟨.hub, h, rfl⟩

private theorem find_hub (s : State) (h : Nat) (mem : h ∈ s) (bit : digit h 16 ≠ 0)
    (unique : ∀ z ∈ s, digit z 16 ≠ 0 → z = h) :
    (s.find? (fun z => digit z 16 != 0)).getD 0 = h := by
  cases he : s.find? (fun z => digit z 16 != 0) with
  | none => exact False.elim ((List.find?_eq_none.mp he h mem) (bne_iff_ne.mpr bit))
  | some z => exact unique z (List.mem_of_find?_eq_some he) (bne_iff_ne.mp (show (digit z 16 != 0) = true from List.find?_some (p := fun z => digit z 16 != 0) he))

theorem visit_packed {R : Type*} [CommRing R] (a b : R) (j w : Fin 14) (v : Seen)
    (d : Focus) (s : State) (f : State → R)
    (hs : s.Perm ((d.source w).map (pack v)))
    (hw : v w = false) (nd : (d.source w).flatten.Nodup)
    (fresh : ∀ p ∈ d.residual, Untouched w p)
    (good : ∀ p ∈ d.source w, p.length ≠ 1) :
    selectedBlock a b j f s (pack v ((d.source w).head!)) =
      d.visit a b w (clean (after v w j) (fun S => f S.packed)) := by
  let u := marked v w j
  let t : Nat := if j.val == 13 then 1 else 32
  have wireVal : pack u [.wire w] = t := by
    by_cases hj : j.val = 13 <;> simp [pack, u, marked, t, hj]
  have uw (B : Block) : pack u (.wire w :: B) = t + pack u B := (pack_cons ..).trans (by rw [wireVal])
  have uh (B : Block) : pack u (.hub :: B) = 16 + pack u B := pack_cons ..
  have oldWire : pack v [.wire w] = 1 := by simp [pack, hw]
  have candidate (bs : Blocks) (perm : bs.flatten.Perm (d.source w).flatten) :
      ∀ z ∈ bs, z.Nodup := (nodup_flatten.mp (perm.nodup_iff.mpr nd)).1
  let cut := d.source w
  have inside : ∀ z ∈ cut, z.Nodup := (nodup_flatten.mp nd).1
  have all_hub (p : Block) (hp : p ∈ cut) := hub_bit v p (inside p hp)
  have restMap (r : Blocks) (hr : ∀ z ∈ r, Untouched w z) :
      r.map (pack v) = r.map (pack u) :=
    map_congr_left fun z hz => (pack_untouched v w j (hr z hz).1).symm
  -- Each branch has the old flattened boundary up to permutation.
  cases d with
  | same p r =>
    let x := pack v (.wire w :: .hub :: p)
    change s.Perm (x :: r.map (pack v)) at hs
    have hr : ∀ z ∈ r, Untouched w z := fun z hz => fresh z (by simp [Focus.residual, hz])
    have hp := (fresh p (by simp [Focus.residual])).1
    have stab := pack_untouched v w j hp
    have hbit := (all_hub _ (by exact mem_cons_self)).mpr (by simp)
    have hx : x ≠ 0 := fun eq => List.cons_ne_nil _ _ ((empty_code _ _).mp eq)
    have found := find_hub s x (hs.mem_iff.mpr mem_cons_self) hbit (by
      intro z hz bit
      rcases List.mem_cons.mp (hs.mem_iff.mp hz) with he | other
      · exact he
      · obtain ⟨p', hm, rfl⟩ := List.mem_map.mp other
        exact ((hr _ hm).2 ((all_hub _ (mem_cons_of_mem _ hm)).mp bit)).elim)
    have er : (s.erase x).Perm (r.map (pack u)) := by
      rw [← restMap r hr]; simpa only [List.erase_cons_head] using hs.erase x
    have emit (m : Blocks) (zs : State) (hz : m.map (pack u) = zs)
        (perm : (m ++ r).flatten.Perm ((Focus.same p r).source w).flatten) :=
      (hz ▸ repack v w j f r m (s.erase x) er
        (fun z h => good z (mem_cons_of_mem _ h)) (candidate _ perm) :
        (if zs.any (fun z => [1,16,32].contains z) then 0 else
          f (((((s.erase x) ++ zs).filter (· != 0)).map (resetDigit j)).mergeSort)) = _)
    have xeq : x = 1 + (16 + pack v p) := by
      change pack v (.wire w :: .hub :: p) = _
      rw [pack_cons, oldWire, pack_cons]; rfl
    have h₁ := emit [(.wire w :: .hub :: p)] [x-1+t] (by
      simp only [List.map_cons, List.map_nil, uw, uh] -- expand the two heads
      change [t + (16 + pack (marked v w j) p)] = _
      rw [stab, xeq]; congr 1; omega) (.refl _)
    have h₂ := emit [p, [.wire w,.hub]] [x-1-16,t+16] (by
      change [pack (marked v w j) p, pack u [.wire w,.hub]] = _
      rw [stab, pack_cons, wireVal, xeq]; simp only [show pack u [.hub] = 16 by rfl]
      congr 1; omega) (by
      apply perm_iff_count.mpr; intro e
      simp [Focus.source, Focus.glueSource, count_cons, Nat.add_assoc])
    change selectedBlock a b j f s x = _
    unfold selectedBlock
    have bne : (x != x) = false := by simp
    simp only [found, hx, ↓reduceIte, bne, Bool.and_false, Bool.false_eq_true, Focus.visit]
    exact congrArg₂ (fun z y => (a-3*b)*z + b*y) h₁ h₂
  | apart p h r =>
    let x := pack v (.wire w :: p)
    let y := pack v (.hub :: h)
    change s.Perm (x :: y :: r.map (pack v)) at hs
    have hr : ∀ z ∈ r, Untouched w z := fun z hz => fresh z (by simp [Focus.residual, hz])
    have hp := fresh p (by simp [Focus.residual])
    have hh := fresh h (by simp [Focus.residual])
    have pEq : pack u p = pack v p := pack_untouched v w j hp.1
    have hEq : pack u h = pack v h := pack_untouched v w j hh.1
    have ybit := (all_hub _ (by exact mem_cons_of_mem _ mem_cons_self)).mpr
      (by exact mem_cons_self)
    have xbit : ¬ digit x 16 ≠ 0 := fun bit =>
      hp.2 (by simpa using (all_hub _ mem_cons_self).mp bit)
    have hy : y ≠ 0 := fun eq => List.cons_ne_nil _ _ ((empty_code _ _).mp eq)
    have ne : x ≠ y := fun he => xbit (he ▸ ybit)
    have found := find_hub s y (hs.mem_iff.mpr (by simp)) ybit (by
      intro z hz bit
      rcases List.mem_cons.mp (hs.mem_iff.mp hz) with he | other
      · exact (xbit (he ▸ bit)).elim
      rcases List.mem_cons.mp other with he | other
      · exact he
      obtain ⟨p', hm, rfl⟩ := List.mem_map.mp other
      exact ((hr _ hm).2 ((all_hub _ (mem_cons_of_mem _ (mem_cons_of_mem _ hm))).mp bit)).elim)
    let rs := (s.erase x).erase y
    have er : rs.Perm (r.map (pack u)) := by
      rw [← restMap r hr]; simpa only [List.erase_cons_head] using (hs.erase x).erase y
    have emit (m : Blocks) (zs : State) (hz : m.map (pack u) = zs)
        (perm : (m ++ r).flatten.Perm ((Focus.apart p h r).source w).flatten) :=
      (hz ▸ repack v w j f r m rs er
        (fun z hm => good z (mem_cons_of_mem _ (mem_cons_of_mem _ hm))) (candidate _ perm) :
        (if zs.any (fun z => [1,16,32].contains z) then 0 else
          f ((((rs ++ zs).filter (· != 0)).map (resetDigit j)).mergeSort)) = _)
    have xeq : x = 1 + pack v p := (pack_cons ..).trans (by rw [oldWire])
    have yeq : y = 16 + pack v h := pack_cons .. 
    have hu : pack u [.hub] = 16 := rfl
    change selectedBlock a b j f s x = _
    unfold selectedBlock
    simp only [found, hy, ne.symm, ↓reduceIte, bne_iff_ne.mpr hy, bne_iff_ne.mpr ne,
      Bool.and_self, Focus.visit]
    refine congrArg (b * ·) (congrArg₂ (· + ·) (congrArg₂ (· - ·)
      (congrArg₂ (· - ·) (congrArg₂ (· - ·)
        (emit [.wire w :: .hub :: (p ++ h)] _ ?_ ?_) (emit [.wire w :: p, .hub :: h] _ ?_ ?_))
        (emit [p, .wire w :: .hub :: h] _ ?_ ?_)) (emit [.wire w :: .hub :: p, h] _ ?_ ?_))
        (emit [p, h, [.wire w, .hub]] _ ?_ ?_))
    all_goals first
      | rfl
      | (apply perm_iff_count.mpr; intro e; simp [Focus.source, Focus.glueSource, count_cons, Nat.add_assoc])
      | (simp only [List.map_cons, List.map_nil, uw, uh, hu, pack_append, pEq, hEq, xeq, yeq,
          List.cons.injEq, and_true, and_self, true_and, show pack u [] = 0 from rfl]
         <;> omega)


end MoharInvariant

namespace MoharInvariant
open MoharBridge

noncomputable def dropPositions {A : Type} (xs : List A) (i j : Nat) : List A :=
  (xs.zipIdx.filter (fun p => p.2 != i && p.2 != j)).map Prod.fst

theorem map_dropPositions {A B : Type} (f : A → B) (xs : List A) (i j : Nat) :
    dropPositions (xs.map f) i j = (dropPositions xs i j).map f := by
  simp only [dropPositions, List.zipIdx_map, List.filter_map, List.map_map, Function.comp_def]
  rfl

private theorem zipIdx_nodup {A : Type} (xs : List A) : xs.zipIdx.Nodup :=
  List.Nodup.of_map Prod.snd (by rw [List.zipIdx_map_snd]; exact List.nodup_range' _)

private theorem pair_at_mem {A : Type} (xs : List A) (i : Fin xs.length) :
    (xs.get i, i.val) ∈ xs.zipIdx :=
  List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem i.isLt)

private theorem pair_at_eq {A : Type} (xs : List A) (i : Fin xs.length) (p : A × Nat)
    (hp : p ∈ xs.zipIdx) (hi : p.2 = i.val) : p = (xs.get i,i.val) := by
  rcases p with ⟨x,k⟩
  change k = _ at hi
  subst k
  have h := List.mk_mem_zipIdx_iff_getElem?.mp hp
  rw [List.getElem?_eq_getElem i.isLt] at h
  exact Prod.ext (Option.some.inj h).symm rfl

theorem drop_same_perm {A : Type} (xs : List A) (i : Fin xs.length) :
    (xs.get i :: dropPositions xs i i).Perm xs := by
  let rest := xs.zipIdx.filter (fun p => p.2 != i.val && p.2 != i.val)
  let take := (xs.get i,i.val)
  have nd := zipIdx_nodup xs
  have inRest (p : A × Nat) : p ∈ rest ↔ p ∈ xs.zipIdx ∧ p.2 ≠ i.val := by simp [rest]
  have distinct : take ∉ rest := fun h => (inRest take).mp h |>.2 rfl
  have perm : (take :: rest).Perm xs.zipIdx := by
    apply (List.perm_ext_iff_of_nodup (nodup_cons.mpr ⟨distinct, nd.filter _⟩) nd).mpr
    intro p
    rw [List.mem_cons, inRest]
    constructor
    · rintro (rfl | h)
      · exact pair_at_mem xs i
      · exact h.1
    · intro h
      by_cases hi : p.2 = i.val
      · exact Or.inl (pair_at_eq xs i p h hi)
      · exact Or.inr ⟨h,hi⟩
  simpa only [take, rest, dropPositions, List.map_cons, List.zipIdx_map_fst] using perm.map Prod.fst

theorem drop_apart_perm {A : Type} (xs : List A) (i j : Fin xs.length) (ne : i ≠ j) :
    (xs.get i :: xs.get j :: dropPositions xs i j).Perm xs := by
  let rest := xs.zipIdx.filter (fun p => p.2 != i.val && p.2 != j.val)
  let takeI := (xs.get i,i.val)
  let takeJ := (xs.get j,j.val)
  have nd := zipIdx_nodup xs
  have inRest (p : A × Nat) : p ∈ rest ↔ p ∈ xs.zipIdx ∧ p.2 ≠ i.val ∧ p.2 ≠ j.val := by
    simp [rest]
  have noI : takeI ∉ rest := fun h => ((inRest takeI).mp h).2.1 rfl
  have noJ : takeJ ∉ rest := fun h => ((inRest takeJ).mp h).2.2 rfl
  have noIJ : takeI ≠ takeJ := fun h => ne (Fin.ext (congrArg Prod.snd h))
  have restND : rest.Nodup := nd.filter _
  have leftND : (takeI :: takeJ :: rest).Nodup := by
    simp [noI, noJ, noIJ, restND]
  have perm : (takeI :: takeJ :: rest).Perm xs.zipIdx := by
    apply (List.perm_ext_iff_of_nodup leftND nd).mpr
    intro p
    simp only [List.mem_cons, inRest]
    constructor
    · rintro (rfl | rfl | h)
      · exact pair_at_mem xs i
      · exact pair_at_mem xs j
      · exact h.1
    · intro h
      by_cases hi : p.2 = i.val
      · exact Or.inl (pair_at_eq xs i p h hi)
      by_cases hj : p.2 = j.val
      · exact Or.inr (Or.inl (pair_at_eq xs j p h hj))
      exact Or.inr (Or.inr ⟨h,hi,hj⟩)
  simpa only [takeI, takeJ, rest, dropPositions, List.map_cons, List.zipIdx_map_fst] using perm.map Prod.fst

noncomputable def focusPair (bs : Blocks) (i j : Fin bs.length) (left right : BoundaryEnd) : Focus :=
  let rest := dropPositions bs i j
  if i = j then .same (((bs.get i).erase left).erase right) rest
  else .apart ((bs.get i).erase left) ((bs.get j).erase right) rest

private theorem reflexive_blocks (bs : Blocks) : List.Forall₂ List.Perm bs bs := by
  induction bs with
  | nil => exact .nil
  | cons p bs h => exact .cons (.refl _) h

structure SelectedPair (bs : Blocks) (p : Block) (a b : BoundaryEnd) (d : Focus) : Prop where
  align : ∃ t, bs.Perm t ∧ List.Forall₂ List.Perm t (d.glueSource a b)
  selected : p.Perm (d.glueSource a b).head!

abbrev Exposure (bs : Blocks) (p : Block) (w : Fin 14) (d : Focus) :=
  SelectedPair bs p (.wire w) .hub d

theorem selectedPairAt (bs : Blocks) (i j : Fin bs.length) (a b : BoundaryEnd) (ne : a ≠ b)
    (ha : a ∈ bs.get i) (hb : b ∈ bs.get j) :
    SelectedPair bs (bs.get i) a b (focusPair bs i j a b) := by
  unfold focusPair
  split
  · rename_i eq
    subst j
    have hp := (perm_cons_erase ha).trans
      ((perm_cons_erase ((List.mem_erase_of_ne ne.symm).mpr hb)).cons a)
    exact ⟨⟨_, (drop_same_perm bs i).symm, .cons hp (reflexive_blocks _)⟩, hp⟩
  · rename_i different
    have hp := perm_cons_erase ha
    exact ⟨⟨_, (drop_apart_perm bs i j different).symm,
      .cons hp (.cons (perm_cons_erase hb) (reflexive_blocks _))⟩, hp⟩

theorem expose {bs : Blocks} {p : Block} {w : Fin 14} (hm : p ∈ bs)
    (hw : .wire w ∈ p) (hub : BoundaryEnd.hub ∈ bs.flatten) :
    ∃ d, Exposure bs p w d := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hm
  obtain ⟨q,hq,hh⟩ := mem_flatten.mp hub
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hq
  exact ⟨_, selectedPairAt bs i j (.wire w) .hub (by simp) hw hh⟩

theorem SelectedPair.flatten_perm {bs p a b d} (h : SelectedPair bs p a b d) :
    bs.flatten.Perm (d.glueSource a b).flatten := by
  obtain ⟨t, ho, hi⟩ := h.align
  exact ho.flatten.trans (List.Perm.flatten_congr hi)

theorem SelectedPair.map_perm {bs p a b d} (h : SelectedPair bs p a b d)
    {α : Type*} (f : Block → α) (he : ∀ {a b}, a.Perm b → f a = f b) :
    (bs.map f).Perm ((d.glueSource a b).map f) := by
  obtain ⟨t, ho, hi⟩ := h.align
  apply (ho.map f).trans
  apply List.Perm.of_eq
  have maps {xs ys : Blocks} (rel : List.Forall₂ List.Perm xs ys) : xs.map f = ys.map f := by
    induction rel with
    | nil => rfl
    | cons hp _ ih => simp only [List.map_cons, he hp, ih]
  exact maps hi

theorem Exposure.untouched {bs p w d} (h : Exposure bs p w d) (nd : bs.flatten.Nodup) :
    ∀ q ∈ d.residual, Untouched w q := by
  have perm : (d.source w).flatten.Perm (.wire w :: .hub :: d.residual.flatten) := by
    apply perm_iff_count.mpr
    intro e
    cases d <;> simp [Focus.source, Focus.glueSource, Focus.residual, count_cons, Nat.add_assoc]
  have hn := (h.flatten_perm.trans perm).nodup_iff.mp nd
  intro q hq
  exact ⟨fun hm => (nodup_cons.mp hn).1 (mem_cons_of_mem _ (mem_flatten.mpr ⟨q,hq,hm⟩)),
    fun hm => (nodup_cons.mp (nodup_cons.mp hn).2).1 (mem_flatten.mpr ⟨q,hq,hm⟩)⟩

theorem pack_perm (v : Seen) {a b : Block} (h : a.Perm b) : pack v a = pack v b :=
  (h.map _).sum_eq

theorem SelectedPair.indicator_eq {bs p a b d} (h : SelectedPair bs p a b d)
    {G : Type*} [AddCommGroup G] [DecidableEq G] (x : BoundaryEnd → G) :
    indicator bs x = indicator (d.glueSource a b) x :=
  (h.map_perm _ (fun perm => congrArg (fun z : G => flag (z = 0)) (perm.map x).sum_eq)).prod_eq

end MoharInvariant

namespace MoharInvariant
open MoharBridge

noncomputable def Full (bs : Blocks) : Prop :=
  bs.flatten.Perm initialBlocks.flatten ∧ ∀ p ∈ bs, 2 ≤ p.length

theorem clean_flatten (bs : Blocks) : (bs.filter fun p => !p.isEmpty).flatten = bs.flatten := by
  induction bs with
  | nil => rfl
  | cons p bs ih => cases p <;> simp [ih]

theorem clean_sizes (bs : Blocks) (h : ¬ bs.any (fun p => p.length == 1) = true) :
    ∀ p ∈ bs.filter (fun p => !p.isEmpty), 2 ≤ p.length := by
  intro p hp
  obtain ⟨hm, hn⟩ := List.mem_filter.mp hp
  have ne : p.length ≠ 1 := fun he => h (List.any_eq_true.mpr ⟨p, hm, beq_iff_eq.mpr he⟩)
  cases p with
  | nil => simp at hn
  | cons e t => cases t <;> simp_all

private theorem clean_congr {R : Type*} [Zero R] (v : Seen) {f g : Boundary → R}
    (eq : ∀ S : Boundary, Full S.blocks → f S = g S)
    (bs : Blocks) (cover : bs.flatten.Perm initialBlocks.flatten) :
    clean v f bs = clean v g bs := by
  unfold clean
  split
  · rfl
  rename_i h
  apply eq
  constructor
  · exact (clean_flatten bs).symm ▸ cover
  · exact clean_sizes bs h

theorem visit_clean_congr {R : Type*} [CommRing R] (a b : R) (w : Fin 14) (v : Seen)
    (d : Focus) (cover : (d.source w).flatten.Perm initialBlocks.flatten)
    (f g : Boundary → R) (eq : ∀ S : Boundary, Full S.blocks → f S = g S) :
    d.visit a b w (clean v f) = d.visit a b w (clean v g) := by
  have point (bs : Blocks) (h : bs.flatten.Perm (d.source w).flatten) :=
    clean_congr v eq bs (h.trans cover)
  cases d <;>
    simp (disch := apply perm_iff_count.mpr <;> intro e <;>
      simp [Focus.source, Focus.glueSource, count_cons, Nat.add_assoc]) only [Focus.visit, point]

noncomputable def namedTerm {R : Type*} [CommRing R] (a b : R) (j : Fin 14) (f : Boundary → R)
    (S : Boundary) (p : Block) (w : Fin 14) : R := by
  classical exact if h : ∃ d, Exposure S.blocks p w d then
    h.choose.visit a b w (clean (after S.seen w j) f) else 0

noncomputable def namedPhase {R : Type*} [CommRing R] (a b : R) (j : Fin 14)
    (f : Boundary → R) (S : Boundary) : R :=
  (S.blocks.map fun p => ((selectable S.seen p).map (namedTerm a b j f S p)).sum).sum

theorem phase_agreement {R : Type*} [CommRing R] (a b : R) (j : Fin 14)
    (f : Boundary → R) (g : State → R)
    (eq : ∀ S : Boundary, Full S.blocks → f S = g S.packed)
    (S : Boundary) (full : Full S.blocks) :
    namedPhase a b j f S = phase a b j g S.packed := by
  have nd := full.1.nodup_iff.mpr (by decide : initialBlocks.flatten.Nodup)
  rw [phase_named a b j g S (nodup_flatten.mp nd).1]
  unfold namedPhase
  congr 1
  apply map_congr_left
  intro p hp
  congr 1
  apply map_congr_left
  intro w hw
  obtain ⟨hm, hv⟩ := (mem_selectable _ _ _).mp hw
  have existsD := expose hp hm (full.1.mem_iff.mpr (by decide : BoundaryEnd.hub ∈ initialBlocks.flatten))
  classical
  rw [namedTerm, dif_pos existsD]
  let d := existsD.choose
  have h : Exposure S.blocks p w d := existsD.choose_spec
  have align : List.Perm S.packed ((d.source w).map (pack S.seen)) :=
    (List.mergeSort_perm _ _).trans (h.map_perm _ (pack_perm _))
  have good (z : Block) (hz : z ∈ d.source w) : z.length ≠ 1 := by
    have lens := h.map_perm List.length (fun perm => perm.length_eq)
    obtain ⟨q, hq, he⟩ := List.mem_map.mp (lens.mem_iff.mpr (List.mem_map.mpr ⟨_, hz, rfl⟩))
    have := full.2 q hq
    omega
  rw [pack_perm S.seen h.selected, visit_packed a b j w S.seen d S.packed g align hv
    (h.flatten_perm.nodup_iff.mp nd) (h.untouched nd) good]
  exact visit_clean_congr _ _ _ _ _ (h.flatten_perm.symm.trans full.1) _ _ eq

noncomputable def namedLayer {R : Type*} [CommRing R] (a b : R) (f : Boundary → R) :=
  (finRange 14).foldr (namedPhase a b) f

theorem layer_agreement {R : Type*} [CommRing R] (a b : R) (f : Boundary → R) (g : State → R)
    (eq : ∀ S : Boundary, Full S.blocks → f S = g S.packed)
    (S : Boundary) (full : Full S.blocks) :
    namedLayer a b f S = layer a b g S.packed := by
  unfold namedLayer layer
  generalize finRange 14 = js
  induction js generalizing S with
  | nil => exact eq S full
  | cons j js ih => exact phase_agreement a b j _ _ ih S full

end MoharInvariant

namespace MoharInvariant
open MoharBridge

abbrev Wire := Fin 14

abbrev Density (G : Type*) := (BoundaryEnd → G) → ℤ

noncomputable def move {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (w : Wire) (F : Density G) : Density G := fun x =>
  spokeKernel (fun u v => F (oldCurrents x w u v)) (x (.wire w)) (x .hub)

noncomputable def runOrder {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (σ : Equiv.Perm Wire) (F : Density G) : Density G :=
  (finRange 14).foldl (fun D j => move (σ.symm j) D) F

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

noncomputable def currentLayer (k : Density G → ℤ) (D : Density G) : ℤ :=
  chooseNames 14 fun p =>
    k (runOrder ((Equiv.embeddingEquivOfFinite _) p).symm D)

theorem currentLayer_orders (k : Density G → ℤ) (D : Density G) :
    currentLayer k D = ∑ σ : Equiv.Perm Wire, k (runOrder σ D) :=
  layer_orders (fun σ => k (runOrder σ D))

end MoharInvariant

namespace MoharInvariant
open MoharBridge

section
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

structure Test (G : Type*) [Zero G] where
  val : Density G →+ ℤ
  extNZ : ∀ {D E : Density G}, (∀ x, (∀ e, x e ≠ 0) → D x = E x) → val D = val E

variable (k : Test G)

end
section
variable {G : Type*} [AddCommGroup G]
variable (k : Test G)

private theorem test_const (c : ℤ) (D : Density G) :
    k.val (fun x => c * D x) = c * k.val D := by
  simpa only [Pi.smul_def, zsmul_eq_mul, Int.cast_id] using map_zsmul k.val c D

end
section
variable {G : Type*} [AddCommGroup G]
variable (k : Test G)

private theorem test_add (D E : Density G) :
    k.val (fun x => D x + E x) = k.val D + k.val E := map_add k.val D E

end
section
variable {G : Type*} [AddCommGroup G]
variable (k : Test G)

private theorem test_sub (D E : Density G) :
    k.val (fun x => D x - E x) = k.val D - k.val E := map_sub k.val D E

end
section
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable (k : Test G)

private theorem clean_test (K : Seen → Test G) (v : Seen) (bs : Blocks) :
    clean v (fun S => (K S.seen).val (indicator S.blocks)) bs = (K v).val (indicator bs) := by
  unfold clean
  split
  · rename_i h
    obtain ⟨p, hp, hlen⟩ := List.any_eq_true.mp h
    obtain ⟨e, rfl⟩ := List.length_eq_one_iff.mp (beq_iff_eq.mp hlen)
    rw [← map_zero (K v).val]
    apply (K v).extNZ
    intro x nz
    have perm := ((perm_cons_erase hp).map (fun b => flag ((b.map x).sum = 0))).prod_eq
    exact (perm.trans (singleton_vanishes x nz _ e)).symm
  · apply (K v).extNZ
    intro x _
    clear ‹¬ _›
    induction bs with
    | nil => rfl
    | cons p bs ih =>
      cases p with
      | nil => exact ih.trans (empty_neutral x bs).symm
      | cons e p => exact congrArg (flag (((e :: p).map x).sum = 0) * ·) ih

end
section
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable (k : Test G)

theorem test_visit (w : Fin 14) (d : Focus) (fresh : ∀ p ∈ d.residual, Untouched w p) :
    d.visit (2 * (Fintype.card G : ℤ)) 2 w (fun bs => k.val (indicator bs)) =
      2 * k.val (move w (indicator (d.source w))) := by
  rw [← test_const]
  apply Eq.trans _ ((k.extNZ fun x nz => (visit_currents w d x fresh nz).symm) :
    k.val (fun x => d.visit (2*(Fintype.card G : ℤ)) 2 w (fun bs => indicator bs x)) =
      k.val (fun x => 2 * move w (indicator (d.source w)) x))
  cases d <;> simp only [Focus.visit, test_const, test_add, test_sub]

theorem term_evaluation (K : Seen → Test G) (S : Boundary) (full : Full S.blocks)
    (p : Block) (hp : p ∈ S.blocks) (w : Fin 14) (hw : w ∈ selectable S.seen p) (j : Fin 14) :
    namedTerm (2*(Fintype.card G : ℤ)) 2 j (fun T => (K T.seen).val (indicator T.blocks)) S p w =
      2 * (K (after S.seen w j)).val (move w (indicator S.blocks)) := by
  classical
  have he := expose hp ((mem_selectable _ _ _).mp hw).1
    (full.1.mem_iff.mpr (by decide : BoundaryEnd.hub ∈ initialBlocks.flatten))
  let d := he.choose
  have h := he.choose_spec
  have nd := full.1.nodup_iff.mpr (by decide : initialBlocks.flatten.Nodup)
  rw [namedTerm, dif_pos he]
  change d.visit _ _ _ _ = _
  rw [show clean (after S.seen w j) (fun T => (K T.seen).val (indicator T.blocks)) =
      (fun bs => (K (after S.seen w j)).val (indicator bs)) from funext (clean_test K _)]
  rw [test_visit _ w d (h.untouched nd)]
  exact congrArg (fun D => 2 * (K (after S.seen w j)).val (move w D))
    (funext (fun x => (h.indicator_eq x).symm))

private noncomputable def wires (b : Block) : List (Fin 14) := b.filterMap fun e => match e with
  | .wire w => some w
  | _ => none

private theorem sum_names (S : Boundary) (h : Full S.blocks) (f : Fin 14 → ℤ) :
    (S.blocks.map fun p => ((selectable S.seen p).map f).sum).sum =
      ∑ w : Fin 14, if S.seen w then 0 else f w := by
  let F := fun w => if S.seen w then 0 else f w
  have one (p : Block) : ((selectable S.seen p).map f).sum = ((wires p).map F).sum := by
    induction p with
    | nil => rfl
    | cons e p ih =>
      cases e with
      | wire w => cases hv : S.seen w <;> simp_all [selectable, selectedEnds, wireIndex, wires, F, pack]
      | hub => simpa [selectable, selectedEnds, wires, pack] using ih
  simp only [one]
  have flat (bs : Blocks) : (bs.map fun p => ((wires p).map F).sum).sum =
      ((wires bs.flatten).map F).sum := by
    induction bs with
    | nil => rfl
    | cons p bs ih =>
      simp only [List.map_cons, List.sum_cons, List.flatten_cons, wires, List.filterMap_append,
        List.map_append, List.sum_append]
      exact congrArg (_ + ·) ih
  rw [flat]
  have perm : (wires S.blocks.flatten).Perm (finRange 14) :=
    (h.1.filterMap _).trans (by decide : (wires initialBlocks.flatten).Perm (finRange 14))
  rw [(perm.map F).sum_eq]
  simp only [finRange, List.map_ofFn, List.sum_ofFn]; rfl

theorem phase_evaluation (K : Seen → Test G) (j : Fin 14) (S : Boundary) (h : Full S.blocks) :
    namedPhase (2*(Fintype.card G : ℤ)) 2 j (fun T => (K T.seen).val (indicator T.blocks)) S =
      ∑ w : Fin 14, if S.seen w then 0 else
        2 * (K (after S.seen w j)).val (move w (indicator S.blocks)) := by
  rw [← sum_names S h]
  unfold namedPhase
  congr 1
  apply map_congr_left
  intro p hp
  congr 1
  exact map_congr_left (fun w hw => term_evaluation K S h p hp w hw j)

end
end MoharInvariant

namespace MoharInvariant
open MoharBridge

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

noncomputable def moveHom (w : Wire) : Density G →+ Density G where
  toFun := move w
  map_zero' := by ext x; simp [move, spokeKernel]
  map_add' D E := by ext x; simp [move, spokeKernel, mul_add, sum_add_distrib]

theorem move_extNZ (w : Wire) {D E : Density G} (h : ∀ x, (∀ e, x e ≠ 0) → D x = E x)
    (x : BoundaryEnd → G) (nz : ∀ e, x e ≠ 0) : move w D x = move w E x := by
  unfold move spokeKernel
  apply sum_congr rfl
  intro z _
  by_cases keep : z ≠ 0 ∧ z ≠ x (.wire w) + x .hub ∧ z ≠ x (.wire w)
  · congr 1
    apply h
    intro e
    unfold oldCurrents
    split
    · exact keep.1
    split
    · exact sub_ne_zero.mpr (Ne.symm keep.2.1)
    · exact nz e
  · simp [flag, keep]

noncomputable def phaseTest (j : Fin 14) (K : Seen → Test G) (v : Seen) : Test G where
  val := ∑ w : Wire, if v w then 0 else
    2 • ((K (after v w j)).val.comp (moveHom w))
  extNZ := by
    intro D E h
    simp only [AddMonoidHom.finsetSum_apply]
    apply sum_congr rfl
    intro w _
    cases hw : v w <;> simp [(K (after v w j)).extNZ (move_extNZ w h), moveHom]

theorem phaseTest_apply (j : Fin 14) (K : Seen → Test G) (v : Seen) (D : Density G) :
    (phaseTest j K v).val D = ∑ w : Wire, if v w then 0 else 2 * (K (after v w j)).val (move w D) := by
  unfold phaseTest
  simp only [AddMonoidHom.finsetSum_apply]
  apply sum_congr rfl
  intro w _
  cases hw : v w <;> simp [moveHom, two_mul]

theorem namedPhase_congr (a b : ℤ) (j : Fin 14) (f g : Boundary → ℤ)
    (eq : ∀ S : Boundary, Full S.blocks → f S = g S) (S : Boundary) (h : Full S.blocks) :
    namedPhase a b j f S = namedPhase a b j g S := by
  unfold namedPhase
  congr 1
  apply map_congr_left
  intro p _
  congr 1
  apply map_congr_left
  intro w _
  classical
  unfold namedTerm
  split
  · rename_i he
    exact visit_clean_congr _ _ _ _ _ (he.choose_spec.flatten_perm.symm.trans h.1) _ _ eq
  · rfl

theorem named_fold_evaluation (js : List (Fin 14)) (K : Seen → Test G) (S : Boundary)
    (h : Full S.blocks) :
    (js.foldr (namedPhase (2*(Fintype.card G : ℤ)) 2)
      (fun T => (K T.seen).val (indicator T.blocks))) S =
      ((js.foldr phaseTest K) S.seen).val (indicator S.blocks) := by
  induction js generalizing S with
  | nil => rfl
  | cons j js ih =>
    simp only [List.foldr_cons]
    exact (namedPhase_congr _ _ _ _ _ ih S h).trans
      ((phase_evaluation _ j S h).trans (phaseTest_apply ..).symm)

noncomputable def seenPrefix {i : Nat} (p : Prefix i) : Seen := by
  classical exact fun w => decide (w ∈ Set.range p)

private noncomputable def readPrefix {i : Nat} (p : Prefix i) (D : Density G) :=
  (finRange i).foldl (fun d j => move (p j) d) D

private theorem read_append {i : Nat} (p : Prefix i) (w : ↥(Set.range p)ᶜ) (D : Density G) :
    readPrefix ((splitLast i).symm ⟨p,w⟩) D = move w.val (readPrefix p D) := by
  unfold readPrefix
  rw [List.finRange_succ_last]
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map, append_old, append_last]

private theorem seen_append {i : Nat} (p : Prefix i) (w : ↥(Set.range p)ᶜ) :
    seenPrefix ((splitLast i).symm ⟨p,w⟩) = Function.update (seenPrefix p) w.val true := by
  classical
  funext a
  by_cases he : a = w.val
  · subst a
    simp [seenPrefix, Set.mem_range.mpr ⟨_, append_last p w⟩]
  · have iff : a ∈ Set.range ((splitLast i).symm ⟨p,w⟩) ↔ a ∈ Set.range p := by
      constructor
      · rintro ⟨j, rfl⟩
        induction j using Fin.lastCases with
        | last => exact (he (append_last p w)).elim
        | cast j => exact ⟨j, (append_old p w j).symm⟩
      · rintro ⟨j, rfl⟩
        exact ⟨j.castSucc, append_old p w j⟩
    simp [seenPrefix, Function.update_of_ne he, iff]

private theorem missing_sum {i : Nat} (p : Prefix i) (f : Wire → ℤ) :
    (∑ w : Wire, if seenPrefix p w then 0 else f w) = ∑ w : ↥(Set.range p)ᶜ, f w := by
  classical
  rw [Fintype.sum_subtype_add_sum_subtype (fun w => w ∈ Set.range p)
    (fun w => if seenPrefix p w then 0 else f w) |>.symm]
  simp [seenPrefix]
  apply sum_congr rfl
  intro w _
  exact if_neg w.property

theorem prefix_evaluation (i : Nat) (hi : i ≤ 14) (K : Seen → Test G) (D : Density G) :
    ((((finRange 14).take i).foldr phaseTest K) (fun _ => false)).val D =
      2^i * chooseNames i (fun p => (K (if i = 14 then fun _ => false else seenPrefix p)).val
          (readPrefix p D)) := by
  classical
  induction i generalizing K with
  | zero =>
    have seen : seenPrefix (Embedding.ofIsEmpty : Prefix 0) = fun _ => false := by
      funext w; simp [seenPrefix]
    simp [chooseNames, readPrefix, seen]
  | succ i ih =>
    have low : i < 14 := by omega
    let j : Fin 14 := ⟨i,low⟩
    rw [List.take_succ_eq_append_getElem (by simpa using low), List.foldr_append]
    simp only [List.getElem_finRange, List.foldr_cons, List.foldr_nil]
    change ((((finRange 14).take i).foldr phaseTest (phaseTest j K)) _).val D = _
    rw [ih low.le]
    simp only [if_neg (show i ≠ 14 by omega), phaseTest_apply, chooseNames, chooseNames_eq,
      missing_sum, pow_succ, mul_assoc, mul_sum]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro w _
    rw [read_append]
    by_cases last : i = 13
    · simp [after, j, last]
    · have h₁ : i + 1 ≠ 14 := by omega
      simp [after, marked, j, last, h₁, seen_append, bne_iff_ne.mpr last]

theorem layer_evaluation (k : Test G) (S : Boundary) (h : Full S.blocks)
    (fresh : S.seen = fun _ => false) :
    namedLayer (2*(Fintype.card G : ℤ)) 2 (fun T => k.val (indicator T.blocks)) S =
      2^14 * currentLayer k.val (indicator S.blocks) := by
  have fold := named_fold_evaluation (finRange 14) (fun _ => k) S h
  rw [fresh] at fold
  apply fold.trans
  have pref := prefix_evaluation 14 (by decide) (fun _ => k) (indicator S.blocks)
  have applies (p : Prefix 14) (j : Wire) : ((Equiv.embeddingEquivOfFinite Wire) p) j = p j := rfl
  simpa only [List.take_of_length_le (show (finRange 14).length ≤ 14 by simp),
    currentLayer, runOrder, readPrefix, Equiv.symm_symm, applies] using pref

end MoharInvariant

namespace MoharInvariant
open MoharBridge

section
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

noncomputable def Test.times (c : ℤ) (k : Test G) : Test G where
  val := c • k.val
  extNZ h := by simp [k.extNZ h]

noncomputable def Test.total {I : Type*} [Fintype I] (K : I → Test G) : Test G where
  val := ∑ i, (K i).val
  extNZ h := by
    simp only [AddMonoidHom.finsetSum_apply]
    exact sum_congr rfl fun i _ => (K i).extNZ h

end
section
variable {G : Type*} [AddCommGroup G]

theorem Test.total_apply {I : Type*} [Fintype I] (K : I → Test G) (D : Density G) :
    (Test.total K).val D = ∑ i, (K i).val D := by
  simp only [Test.total, AddMonoidHom.finsetSum_apply]

end
section
variable {G : Type*} [AddCommGroup G]

theorem Test.times_apply (c : ℤ) (K : Test G) (D : Density G) :
    (Test.times c K).val D = c * K.val D := by
  simp only [Test.times, AddMonoidHom.smul_apply, zsmul_eq_mul, Int.cast_id]

end
section
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

private noncomputable def preMoves (ws : List Wire) (k : Test G) : Test G :=
  ws.foldr (fun w t => ⟨t.val.comp (moveHom w), fun h => t.extNZ (move_extNZ w h)⟩) k

private theorem preMoves_val (ws : List Wire) (k : Test G) (D : Density G) :
    (preMoves ws k).val D = k.val (ws.foldl (fun d w => move w d) D) := by
  induction ws generalizing D with
  | nil => rfl
  | cons w ws ih => exact ih (move w D)

private noncomputable def sumOrderTest (k : Test G) :=
  Test.total fun σ : Equiv.Perm Wire => preMoves ((finRange 14).map σ.symm) k

private theorem sumOrder_val (k : Test G) (D : Density G) :
    (sumOrderTest k).val D = currentLayer k.val D := by
  apply (Test.total_apply _ D).trans
  apply Eq.trans _ (currentLayer_orders k.val D).symm
  apply sum_congr rfl
  intro σ _
  exact (preMoves_val _ k D).trans (congrArg k.val (List.foldl_map ..))

end
end MoharInvariant

namespace MoharInvariant
open MoharBridge

noncomputable def Focus.glue {R : Type*} [CommRing R] (a b : R) (f : Blocks → R) : Focus → R
  | .same p r => (a-b) * f (p :: r)
  | .apart p h r => b * (f ((p ++ h) :: r) - f (p :: h :: r))

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

noncomputable def pairValues (x : BoundaryEnd → G) (left right : BoundaryEnd) (z : G) (e : BoundaryEnd) :=
  if e = left then z else if e = right then -z else x e

theorem glue_currents (left right : BoundaryEnd) (distinct : left ≠ right) (d : Focus) (x : BoundaryEnd → G)
    (cleanEnds : ∀ b ∈ d.residual, left ∉ b ∧ right ∉ b) :
    2 * (∑ z : G, flag (z ≠ 0) * indicator (d.glueSource left right) (pairValues x left right z)) =
      d.glue (2*(Fintype.card G : ℤ)) 2 (fun bs => indicator bs x) := by
  have untouched (b : Block) (hb : b ∈ d.residual) (z : G) : b.map (pairValues x left right z) = b.map x := by
    apply map_congr_left
    intro e he
    have h₁ : e ≠ left := fun eq => (cleanEnds b hb).1 (eq ▸ he)
    have h₂ : e ≠ right := fun eq => (cleanEnds b hb).2 (eq ▸ he)
    simp [pairValues, h₁, h₂]
  have rest (r : Blocks) (hr : ∀ b ∈ r, b ∈ d.residual) (z : G) :
      indicator r (pairValues x left right z) = indicator r x := by
    unfold indicator
    congr 1
    apply map_congr_left
    intro b hb
    rw [untouched _ (hr b hb)]
  cases d with
  | same p r =>
    have hp := untouched p (by simp [Focus.residual])
    have hr := rest r (fun b hb => by simp [Focus.residual, hb])
    simp only [Focus.glueSource, Focus.glue, indicator_cons, List.map_cons, List.sum_cons, hp, hr]
    simp only [pairValues, if_pos, if_neg distinct.symm,
      ← add_assoc, add_neg_cancel, zero_add]
    rw [← sum_mul, closure_same]
    ring
  | apart p h r =>
    have hp := untouched p (by simp [Focus.residual])
    have hh := untouched h (by simp [Focus.residual])
    have hr := rest r (fun b hb => by simp [Focus.residual, hb])
    let P := (p.map x).sum
    let H := (h.map x).sum
    have term (z : G) :
        flag (z ≠ 0) * indicator ((left :: p) :: (right :: h) :: r) (pairValues x left right z) =
          (if z = -P then flag (z ≠ 0 ∧ -z = -H) else 0) * indicator r x := by
      simp only [indicator_cons, List.map_cons, List.sum_cons, hp, hh, hr]
      simp [pairValues, distinct.symm, flag, P, H, ← eq_neg_iff_add_eq_zero]
      split_ifs <;> simp_all
    simp only [Focus.glueSource]
    simp only [term, ← sum_mul, closure_distinct]
    simp only [Focus.glue, indicator_cons, List.map_append, List.sum_append]
    have addneg : (-P + -H = 0) ↔ P + H = 0 := by rw [← neg_add, neg_eq_zero]
    simp only [addneg, neg_eq_zero, P, H]
    by_cases hp0 : (p.map x).sum = 0 <;> by_cases hh0 : (h.map x).sum = 0 <;>
      simp [flag, hp0, hh0]

end MoharInvariant

namespace MoharInvariant
open MoharBridge

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

noncomputable def runLayers : (m : Nat) → (Fin m → Equiv.Perm Wire) → Density G → Density G
  | 0, _, D => D
  | m+1, σ, D => runLayers m (fun i => σ i.succ) (runOrder (σ 0) D)

theorem currentLayers_orders (m : Nat) (k : Density G → ℤ) (D : Density G) :
    currentLayer^[m] k D = ∑ σ : Fin m → Equiv.Perm Wire, k (runLayers m σ D) := by
  classical
  induction m generalizing D with
  | zero => simp [runLayers]
  | succ m ih =>
    rw [iterate_succ_apply', currentLayer_orders]
    simp only [ih]
    let e := Fin.consEquiv (fun _ : Fin (m+1) => Equiv.Perm Wire)
    rw [← Fintype.sum_prod_type']
    exact e.sum_comp (fun σ => k (runLayers (m+1) σ D))

end MoharInvariant

namespace MoharTrace
open MoharBridge MoharInvariant

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

noncomputable def atSpoke (w : Wire) (s : G) : Density G →+ Density G where
  toFun D x := if s ≠ 0 ∧ x (.wire w) - s ≠ 0 ∧ x .hub + s ≠ 0 then
    D (oldCurrents x w (x (.wire w) - s) (x .hub + s)) else 0
  map_zero' := by ext x; simp
  map_add' D E := by
    ext x
    simp only [Pi.add_apply]
    split <;> simp only [add_zero]

theorem move_sum (w : Wire) (D : Density G) :
    move w D = ∑ s : G, atSpoke w s D := by
  classical
  funext x
  let X := x (.wire w)
  let Y := x .hub
  let e := Equiv.subLeft X
  unfold move spokeKernel
  rw [← e.sum_comp]
  simp only [Finset.sum_apply]
  apply sum_congr rfl
  intro s _
  change flag (X - s ≠ 0 ∧ X - s ≠ X + Y ∧ X - s ≠ X) *
    D (oldCurrents x w (X - s) (X + Y - (X - s))) = _
  have hh : X + Y - (X - s) = Y + s := by abel
  have iff : (X - s ≠ 0 ∧ X - s ≠ X + Y ∧ X - s ≠ X) ↔
      s ≠ 0 ∧ X - s ≠ 0 ∧ Y + s ≠ 0 := by
    have a : X - s ≠ X + Y ↔ Y + s ≠ 0 := by
      rw [← hh, sub_ne_zero]
      exact ne_comm
    have b : X - s ≠ X ↔ s ≠ 0 := by simp
    rw [a, b]
    tauto
  simp only [hh, flag, iff, atSpoke, AddMonoidHom.coe_mk, ZeroHom.coe_mk, X, Y]
  split <;> simp

noncomputable def sweep {A : Type*} [AddCommMonoid A] {n : Nat} (f : Fin n → A →+ A) : A →+ A :=
  (finRange n).foldl (fun a i => (f i).comp a) (AddMonoidHom.id A)

private theorem fold_comp {A : Type*} [AddCommMonoid A] {I : Type*}
    (f : I → A →+ A) (is : List I) (a : A →+ A) (x : A) :
    (is.foldl (fun b i => (f i).comp b) a) x =
      is.foldl (fun y i => f i y) (a x) := by
  induction is generalizing a with
  | nil => rfl
  | cons i is ih => exact ih ((f i).comp a)

theorem sweep_apply {A : Type*} [AddCommMonoid A] {n : Nat} (f : Fin n → A →+ A) (x : A) :
    sweep f x = (finRange n).foldl (fun y i => f i y) x := fold_comp .. 

theorem sweep_last {A : Type*} [AddCommMonoid A] {n : Nat} (f : Fin (n+1) → A →+ A) (x : A) :
    sweep f x = f (Fin.last n) (sweep (fun i => f i.castSucc) x) := by
  simp only [sweep_apply, List.finRange_succ_last, List.foldl_append, List.foldl_map,
    List.foldl_cons, List.foldl_nil]

theorem sweep_sum {A B : Type*} [AddCommMonoid A] [Fintype B] (n : Nat)
    (f : Fin n → B → A →+ A) (x : A) :
    sweep (fun i => ∑ b, f i b) x =
      ∑ s : Fin n → B, sweep (fun i => f i (s i)) x := by
  classical
  induction n with
  | zero => simp [sweep, List.finRange_zero]
  | succ n ih =>
    rw [sweep_last, ih, AddMonoidHom.finsetSum_apply]
    simp only [map_sum]
    let e := Fin.snocEquiv (fun _ : Fin (n+1) => B)
    rw [← e.sum_comp, sum_prod_type]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    simp [sweep_last, e]

noncomputable def shots {m : Nat} (σ : Fin m → Equiv.Perm Wire) (s : Fin m → Wire → G) :
    Density G →+ Density G :=
  sweep fun i => sweep fun j => atSpoke ((σ i).symm j) (s i j)

private theorem order_sum (σ : Equiv.Perm Wire) (D : Density G) :
    runOrder σ D = (∑ s : Wire → G, sweep (fun j => atSpoke (σ.symm j) (s j))) D := by
  rw [AddMonoidHom.finsetSum_apply, ← sweep_sum, sweep_apply]
  unfold runOrder
  congr 1
  funext d j
  simpa only [AddMonoidHom.finsetSum_apply] using move_sum (σ.symm j) d

theorem layers_sum (m : Nat) (σ : Fin m → Equiv.Perm Wire) (D : Density G) :
    runLayers m σ D = ∑ s : Fin m → Wire → G, shots σ s D := by
  let f (p : Equiv.Perm Wire) := ∑ s : Wire → G, sweep (fun j => atSpoke (p.symm j) (s j))
  have fold (k : Nat) (p : Fin k → Equiv.Perm Wire) (d : Density G) :
      runLayers k p d = (finRange k).foldl (fun y i => f (p i) y) d := by
    induction k generalizing d with
    | zero => rfl
    | succ k ih =>
      simpa only [runLayers, List.finRange_succ, List.foldl_cons, List.foldl_map, order_sum] using
        ih (fun i => p i.succ) (f (p 0) d)
  rw [fold, ← sweep_apply]
  exact sweep_sum m _ D

theorem sweep_cuts {X : Type*} {n : Nat} (f : Fin n → (X → ℤ) →+ (X → ℤ))
    (x : Fin (n+1) → X) (P : Fin n → Prop) [DecidablePred P]
    (step : ∀ i D, f i D (x i.succ) = if P i then D (x i.castSucc) else 0)
    (D : X → ℤ) :
    sweep f D (x (Fin.last n)) = if ∀ i, P i then D (x 0) else 0 := by
  classical
  induction n with
  | zero => simp [sweep]
  | succ n ih =>
    rw [sweep_last]
    change f (Fin.last n) _ (x (Fin.last n).succ) = _
    rw [step]
    have prev := ih (fun i => f i.castSucc) (fun j => x j.castSucc)
      (fun i => P i.castSucc) (fun i d => step i.castSucc d)
    change sweep _ D (x (Fin.last n).castSucc) = _ at prev
    rw [prev]
    by_cases h : P (Fin.last n) <;> simp [Fin.forall_fin_succ', h]

end MoharTrace

namespace MoharTrace
open MoharBridge MoharInvariant

abbrev Layer := Fin 48
abbrev Choice := (Layer → Equiv.Perm Wire) × Equiv.Perm Wire

noncomputable def endValues {G : Type} (h : G) (w : Wire → G) : BoundaryEnd → G
  | .hub => h
  | .wire j => w j

section
variable {G : Type} [AddCommGroup G]

abbrev slot (i : Layer) (j : Wire) : Fin 672 := finProdFinEquiv (i, j)

noncomputable def cutIndex (i : Layer) (j : Fin 15) : Fin 673 :=
  ⟨14 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩

noncomputable def layerIndex (i : Fin 49) : Fin 673 := ⟨14 * i.val, by have := i.isLt; omega⟩

theorem cut_before (i : Layer) (j : Wire) : cutIndex i j.castSucc = (slot i j).castSucc :=
  Fin.ext (Nat.add_comm ..)
theorem cut_after (i : Layer) (j : Wire) : cutIndex i j.succ = (slot i j).succ := by
  apply Fin.ext
  change 14 * i.val + (j.val + 1) = j.val + 14 * i.val + 1
  omega

structure Grid (G : Type) where
  path : Fin 673 → G
  wire : Fin 49 → Wire → G
  spoke : Layer → Wire → G  -- indexed by position in the layer

structure Local (c : Choice) (g : Grid G) : Prop where
  hub (i j) : g.path (slot i j).castSucc = g.path (slot i j).succ + g.spoke i j
  strand (i w) : g.wire i.castSucc w = g.wire i.succ w - g.spoke i (c.1 i w)

abbrev Coordinates (G : Type) := G × (Wire → G) × (Layer → Wire → G)

noncomputable def reconstruct (c : Choice) (a : Coordinates G) : Grid G where
  path := Fin.reverseInduction (motive := fun _ => G) a.1 fun k v =>
    let ij := (finProdFinEquiv (m := 48) (n := 14)).symm k
    v + a.2.2 ij.1 ij.2
  wire := Fin.reverseInduction (motive := fun _ => Wire → G) a.2.1 fun i v w =>
    v w - a.2.2 i (c.1 i w)
  spoke := a.2.2

theorem reconstruct_local (c : Choice) (a : Coordinates G) : Local c (reconstruct c a) := by
  constructor
  · intro i j
    simp only [reconstruct, Fin.reverseInduction_castSucc, slot, Equiv.symm_apply_apply]
  · intro i w
    simp only [reconstruct, Fin.reverseInduction_castSucc]

noncomputable def coordinates (g : Grid G) : Coordinates G :=
  (g.path (Fin.last 672), g.wire (Fin.last 48), g.spoke)

theorem coordinates_reconstruct (c : Choice) (a : Coordinates G) :
    coordinates (reconstruct c a) = a := by simp only [coordinates, reconstruct, Fin.reverseInduction_last]

theorem reconstruct_unique (c : Choice) (g : Grid G) (h : Local c g) :
    reconstruct c (coordinates g) = g := by
  let g' := reconstruct c (coordinates g)
  have h' := reconstruct_local c (coordinates g)
  have hp (k : Fin 673) : g'.path k = g.path k := by
    induction k using Fin.reverseInduction with
    | last => simp only [g', reconstruct, coordinates, Fin.reverseInduction_last]
    | cast k ih =>
      obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv (m := 48) (n := 14)).surjective k
      exact (h'.hub i j).trans ((congrArg (· + g.spoke i j) ih).trans (h.hub i j).symm)
  have hw (k : Fin 49) : g'.wire k = g.wire k := by
    induction k using Fin.reverseInduction with
    | last => simp only [g', reconstruct, coordinates, Fin.reverseInduction_last]
    | cast i ih =>
      funext w
      exact (h'.strand i w).trans ((congrArg (· - g.spoke i (c.1 i w)) (congrFun ih w)).trans
        (h.strand i w).symm)
  cases g
  exact congrArg₂ (fun p b => Grid.mk p b _) (funext hp) (funext hw)

noncomputable def layerCut (g : Grid G) (i : Fin 49) :=
  endValues (g.path (layerIndex i)) (g.wire i)

noncomputable def cut (c : Choice) (g : Grid G) (i : Layer) (j : Fin 15) :=
  endValues (g.path (cutIndex i j))
    (fun w => if (c.1 i w).val < j.val then g.wire i.succ w else g.wire i.castSucc w)

end
section
variable {G : Type}

theorem cut_first (c : Choice) (g : Grid G) (i : Layer) :
    cut c g i 0 = layerCut g i.castSucc := by
  simp [cut, layerCut, cutIndex, layerIndex]

end
section
variable {G : Type}

theorem cut_last (c : Choice) (g : Grid G) (i : Layer) :
    cut c g i (Fin.last 14) = layerCut g i.succ := by
  have eq : cutIndex i (Fin.last 14) = layerIndex i.succ := by
    apply Fin.ext
    change 14 * i.val + 14 = 14 * (i.val+1)
    omega
  have lt (w : Wire) := (c.1 i w).isLt
  simp only [cut, layerCut, eq, Fin.val_last, lt, if_true]

end
section
variable {G : Type} [AddCommGroup G]

noncomputable def Guard (g : Grid G) (c : Choice) (i : Layer) (j : Wire) : Prop :=
  g.spoke i j ≠ 0 ∧ g.wire i.castSucc ((c.1 i).symm j) ≠ 0 ∧ g.path (slot i j).castSucc ≠ 0

open scoped Classical
variable [DecidableEq G]

theorem atSpoke_cut (c : Choice) (g : Grid G) (h : Local c g)
    (i : Layer) (j : Wire) (D : Density G) :
    atSpoke ((c.1 i).symm j) (g.spoke i j) D (cut c g i j.succ) =
      if Guard g c i j then D (cut c g i j.castSucc) else 0 := by
  classical
  let w := (c.1 i).symm j
  let x := cut c g i j.succ
  have oldW : x (.wire w) - g.spoke i j = g.wire i.castSucc w := by
    simpa [x, cut, endValues, w] using (h.strand i w).symm
  have oldH : x .hub + g.spoke i j = g.path (slot i j).castSucc := by
    simpa only [x, cut, endValues, cut_after] using (h.hub i j).symm
  have prev : oldCurrents x w (g.wire i.castSucc w) (g.path (slot i j).castSucc) =
      cut c g i j.castSucc := by
    funext e
    cases e with
    | hub => simp [oldCurrents, cut, endValues, cut_before]
    | wire v =>
      by_cases eq : v = w
      · subst v; simp [oldCurrents, cut, endValues, w]
      · have ne : (c.1 i v).val ≠ j.val := fun he =>
          eq ((c.1 i).apply_eq_iff_eq_symm_apply.mp (Fin.ext he))
        simp [oldCurrents, eq, x, cut, endValues, le_iff_lt_or_eq, ne]
  change (if g.spoke i j ≠ 0 ∧ x (.wire w) - g.spoke i j ≠ 0 ∧ x .hub + g.spoke i j ≠ 0 then
    D (oldCurrents x w (x (.wire w) - g.spoke i j) (x .hub + g.spoke i j)) else 0) = _
  rw [oldW, oldH, prev]
  by_cases ok : Guard g c i j
  · exact (if_pos (show g.spoke i j ≠ 0 ∧ g.wire i.castSucc w ≠ 0 ∧
      g.path (slot i j).castSucc ≠ 0 from ok)).trans (if_pos ok).symm
  · exact (if_neg (show ¬(g.spoke i j ≠ 0 ∧ g.wire i.castSucc w ≠ 0 ∧
      g.path (slot i j).castSucc ≠ 0) from ok)).trans (if_neg ok).symm

theorem shots_weight (c : Choice) (g : Grid G) (h : Local c g)
    (D : Density G) :
    shots c.1 g.spoke D (layerCut g (Fin.last 48)) =
      if ∀ i j, Guard g c i j then D (layerCut g 0) else 0 := by
  classical
  apply sweep_cuts
  intro i d
  rw [← cut_last c, ← cut_first c]
  exact sweep_cuts _ _ _ (atSpoke_cut c g h i) d

end
end MoharTrace

namespace MoharTrace

open MoharBridge MoharInvariant
open scoped Classical

variable {G : Type} [AddCommGroup G]

noncomputable def FarLaw (p : Equiv.Perm Wire) (h : G) (w : Wire → G) : Prop :=
  let a (j : Wire) := w (p.symm j)
  h + a 0 = 0 ∧
    (∀ j : Fin 5, a ⟨1+2*j.val, by have := j.isLt; omega⟩ +
      a ⟨2+2*j.val, by have := j.isLt; omega⟩ = 0) ∧
    a 11 + a 12 + a 13 = 0

noncomputable def Admissible (c : Choice) (g : Grid G) : Prop :=
  g.path (Fin.last 672) ≠ 0 ∧ (∀ w, g.wire (Fin.last 48) w ≠ 0) ∧
  FarLaw c.2 (g.path (Fin.last 672)) (g.wire (Fin.last 48)) ∧
  (∀ i j, Guard g c i j) ∧ (∀ b ∈ initialBlocks, (b.map (layerCut g 0)).sum = 0)

variable [Fintype G] [DecidableEq G]

noncomputable def closeAt (p : Equiv.Perm Wire) (D : Density G) : ℤ :=
  ∑ h : G, ∑ w : Wire → G, if h ≠ 0 ∧ (∀ j, w j ≠ 0) ∧ FarLaw p h w
    then D (endValues h w) else 0

theorem indicator_eq_flag (bs : Blocks) (x : BoundaryEnd → G) :
    indicator bs x = flag (∀ b ∈ bs, (b.map x).sum = 0) := by
  classical
  induction bs with
  | nil => simp [indicator, flag]
  | cons b bs ih =>
    rw [indicator_cons, ih]
    by_cases h : (b.map x).sum = 0 <;> simp [flag, h]

theorem traversal_card (c : Choice) :
    closeAt c.2 (runLayers 48 c.1 (indicator (G := G) initialBlocks)) =
      (Fintype.card {a : Coordinates G // Admissible c (reconstruct c a)} : ℤ) := by
  classical
  rw [closeAt, Fintype.card_subtype, Finset.natCast_card_filter]
  simp only [sum_prod_type]
  apply sum_congr rfl
  intro h _
  apply sum_congr rfl
  intro w _
  simp only [layers_sum, Finset.sum_apply, Finset.ite_sum_zero]
  apply sum_congr rfl
  intro s _
  let g := reconstruct c (h,w,s)
  have endEq : layerCut g (Fin.last 48) = endValues h w := by
    change endValues (g.path (Fin.last 672)) (g.wire (Fin.last 48)) = _
    simp only [g, reconstruct, Fin.reverseInduction_last]
  have hist := shots_weight c g (reconstruct_local c (h,w,s)) (indicator initialBlocks)
  rw [endEq, show g.spoke = s from rfl] at hist
  rw [hist, indicator_eq_flag]
  change _ = if Admissible c g then _ else _
  have lastP : g.path (Fin.last 672) = h := by simp only [g, reconstruct, Fin.reverseInduction_last]
  have lastW : g.wire (Fin.last 48) = w := by simp only [g, reconstruct, Fin.reverseInduction_last]
  rw [Admissible, lastP, lastW]
  unfold flag
  split_ifs <;> tauto

end MoharTrace

namespace MoharTrace

open MoharBridge MoharInvariant
open scoped Classical

variable {G : Type} [AddCommGroup G]

noncomputable def PartialFarLaw (a : Fin 11 ↪ Wire) (h : G) (w : Wire → G) : Prop :=
  h + w (a 0) = 0 ∧
    (∀ j : Fin 5, w (a ⟨1+2*j.val, by have := j.isLt; omega⟩) +
      w (a ⟨2+2*j.val, by have := j.isLt; omega⟩) = 0) ∧
    ((∑ j : Wire, w j) - ∑ j : Fin 11, w (a j)) = 0

theorem selected_apply (p : Equiv.Perm Wire) (i : Fin 11) :
    FinalSwitch.selected p i = p (Fin.castAdd 3 i) := rfl

theorem sum_unused (p : Equiv.Perm Wire) (w : Wire → G) :
    (∑ j : Wire, w j) - (∑ j : Fin 11, w (FinalSwitch.selected p.symm j)) =
      w (p.symm 11) + w (p.symm 12) + w (p.symm 13) := by
  rw [← p.symm.sum_comp w, Fin.sum_univ_add (a := 11) (b := 3), Fin.sum_univ_three]
  simp only [selected_apply, add_sub_cancel_left]
  rfl

theorem farLaw_partial (p : Equiv.Perm Wire) (h : G) (w : Wire → G) :
    FarLaw p h w ↔ PartialFarLaw (FinalSwitch.selected p.symm) h w := by
  unfold FarLaw PartialFarLaw
  rw [sum_unused]
  rfl

variable [Fintype G] [DecidableEq G]

noncomputable def closePartial (a : Fin 11 ↪ Wire) (D : Density G) : ℤ :=
  ∑ h : G, ∑ w : Wire → G, if h ≠ 0 ∧ (∀ j, w j ≠ 0) ∧ PartialFarLaw a h w
    then D (endValues h w) else 0

theorem closeAt_eq_closePartial (p : Equiv.Perm Wire) (D : Density G) :
    closeAt p D = closePartial (FinalSwitch.selected p.symm) D := by
  simp only [closeAt, closePartial, farLaw_partial]

theorem sum_closeAt (D : Density G) :
    (∑ p : Equiv.Perm Wire, closeAt p D) = 6 * ∑ a : Fin 11 ↪ Wire, closePartial a D := by
  simp only [closeAt_eq_closePartial]
  exact FinalSwitch.sum_selected_inverse (fun a => closePartial a D)

end MoharTrace

namespace SwitchGraph.Subdivision

variable {V E A G : Type} [DecidableEq V] [Fintype E] [Fintype A] [AddCommGroup G]

private noncomputable def atVertex (v u : V) : G →+ G :=
  if u = v then AddMonoidHom.id G else 0

private theorem atVertex_apply (v u : V) (a : G) :
    atVertex v u a = if u = v then a else 0 := by
  by_cases h : u = v <;> simp [atVertex, h]

theorem conservation_of_weighted (ends : E → V × V) (x : E → G)
    (site : A ↪ V) (equation : A → G)
    (weighted : ∀ d : V → G →+ G,
      (∑ e, (d (ends e).1 (x e) - d (ends e).2 (x e))) =
        ∑ a, d (site a) (equation a)) :
    (∀ v, balance ends x v = 0) ↔ ∀ a, equation a = 0 := by
  have each (v : V) : balance ends x v = ∑ a, atVertex v (site a) (equation a) := by
    have h := weighted (atVertex v)
    simpa only [atVertex_apply, balance, edgeBalance, contribution] using h
  constructor
  · intro hb a
    have h := each (site a)
    rw [hb (site a), sum_eq_single a] at h
    · simpa [atVertex_apply] using h.symm
    · intro b ne
      simp [atVertex_apply, ne]
  · intro h v
    rw [each]
    simp [h]

end SwitchGraph.Subdivision

namespace MoharTrace

open MoharBridge MoharInvariant
open scoped Classical

noncomputable def nearGroup (j : Wire) : Fin 5 := ⟨j.val/3, by have := j.isLt; omega⟩

noncomputable def farGroup (j : Wire) : Fin 7 :=
  ⟨if j.val = 0 then 1 else if j.val < 11 then 2+(j.val-1)/2 else 0, by
    have := j.isLt
    split
    · decide
    · split <;> omega⟩

noncomputable def wireAtGroup : Fin 7 → Finset Wire
  | 0 => {11,12,13}
  | 1 => {0}
  | 2 => {1,2}
  | 3 => {3,4}
  | 4 => {5,6}
  | 5 => {7,8}
  | _ => {9,10}

theorem farGroup_fiber : ∀ a : Fin 7,
    (univ : Finset Wire).filter (fun j => farGroup j = a) = wireAtGroup a := by decide +kernel

variable {G : Type} [AddCommGroup G]

noncomputable def nearEquation (h : G) (w : Wire → G) (a : Fin 5) : G :=
  (if a = 4 then h else 0) + ∑ j, if nearGroup j = a then w j else 0

noncomputable def farEquation (h : G) (w : Wire → G) (a : Fin 7) : G :=
  (if a = 1 then h else 0) + ∑ j, if farGroup j = a then w j else 0

theorem nearEquations_initial (h : G) (w : Wire → G) :
    (∀ a, nearEquation h w a = 0) ↔ ∀ b ∈ initialBlocks, (b.map (endValues h w)).sum = 0 := by
  simp [nearEquation, Fin.forall_fin_succ', Fin.sum_univ_succ, Fin.sum_univ_zero, nearGroup,
    initialBlocks, List.finRange_succ, List.finRange_zero, endValues, Fin.ext_iff, add_assoc,
    add_comm, add_left_comm]
  rw [show w 2 + (w 1 + w 0) = w 1 + (w 0 + w 2) by abel]
  tauto

theorem farEquations_final (p : Equiv.Perm Wire) (h : G) (w : Wire → G) :
    (∀ a, farEquation h (fun j => w (p.symm j)) a = 0) ↔ FarLaw p h w := by
  let value (j : Wire) := w (p.symm j)
  change (∀ a, farEquation h value a = 0) ↔
    h + value 0 = 0 ∧ (∀ j : Fin 5,
      value ⟨1+2*j.val, by have := j.isLt; omega⟩ + value ⟨2+2*j.val, by have := j.isLt; omega⟩ = 0) ∧
    value 11 + value 12 + value 13 = 0
  have arms (a : Fin 7) : farEquation h value a =
      (if a = 1 then h else 0) + ∑ j ∈ wireAtGroup a, value j := by
    unfold farEquation
    rw [← sum_filter, farGroup_fiber]
  generalize hv : value = f at arms ⊢
  clear hv value p w
  simp only [arms, Fin.forall_fin_succ', Fin.forall_fin_zero]
  simp [wireAtGroup, Fin.ext_iff, add_assoc] <;> tauto

theorem capWeight {A : Type} [Fintype A] [DecidableEq A] (f : Wire → A) (top : A)
    (h : G) (w : Wire → G) (d : A → G →+ G) :
    d top h + ∑ j, d (f j) (w j) = ∑ a, d a ((if a = top then h else 0) +
      ∑ j, if f j = a then w j else 0) := by
  simp only [map_add, sum_add_distrib]
  congr 1
  · rw [sum_eq_single top]
    · simp
    · intro a ne; simp [ne]
  · have maps (i : Wire) (_ : i ∈ (univ : Finset Wire)) :
        f i ∈ (univ : Finset A) := mem_univ _
    rw [← Finset.sum_fiberwise_of_maps_to maps]
    apply sum_congr rfl
    intro a _
    rw [← sum_filter, map_sum]
    apply sum_congr rfl
    intro j hj
    rw [(mem_filter.mp hj).2]

end MoharTrace

namespace MoharTrace

open MoharBridge SwitchGraph.Witness SwitchGraph.Subdivision
open scoped Classical

abbrev Site := Fin 672 ⊕ (Fin 672 ⊕ (Fin 5 ⊕ Fin 7))

noncomputable def siteVertex : Site → CoreVertex
  | .inl i => hubVertex i
  | .inr (.inl i) => wireVertex i
  | .inr (.inr (.inl j)) => ⟨1344+j.val, by have := j.isLt; omega⟩
  | .inr (.inr (.inr j)) => ⟨1349+j.val, by have := j.isLt; omega⟩

theorem siteVertex_inj : Injective siteVertex := by
  rintro (a | (a | (a | a))) (b | (b | (b | b))) eq <;>
    have h := congrArg Fin.val eq <;>
    simp only [siteVertex, hubVertex, wireVertex] at h
  all_goals have ha := a.isLt; have hb := b.isLt
  all_goals first | exact False.elim (by omega) | (have eqAB : a = b := Fin.ext (by omega); subst b; rfl)

theorem nearVertex (w : Wire) : siteVertex (.inr (.inr (.inl (nearGroup w)))) = leftCap w := rfl

theorem farVertex (w : Wire) : siteVertex (.inr (.inr (.inr (farGroup w)))) = rightCap w := by
  apply Fin.ext
  simp only [siteVertex, farGroup, rightCap]
  split_ifs <;> omega

variable {G : Type} [AddCommGroup G]

noncomputable def choice (p : SwitchOrders) : Choice := (rowWiring p, farWiring p)

noncomputable def readTraced (x : TracedEdge → G) : Grid G where
  path := spineCurrent x
  wire := strandCurrent x
  spoke := spokeCurrent x

noncomputable def writeTraced (g : Grid G) : TracedEdge → G
  | .inl (.inl k) => g.path k
  | .inl (.inr (i,j)) => g.spoke i j
  | .inr (k,w) => g.wire k w

theorem write_readTraced (x : TracedEdge → G) : writeTraced (readTraced x) = x := by
  funext e
  rcases e with (k | ⟨i,j⟩) | ⟨k,w⟩ <;> rfl

theorem read_writeTraced (g : Grid G) : readTraced (writeTraced g) = g := by cases g; rfl

noncomputable def siteEquation (p : SwitchOrders) (g : Grid G) : Site → G
  | .inl k =>
    let ij := (finProdFinEquiv (m := 48) (n := 14)).symm k
    g.path k.succ - g.path k.castSucc + g.spoke ij.1 ij.2
  | .inr (.inl k) =>
    let ij := (finProdFinEquiv (m := 48) (n := 14)).symm k
    let w := (rowWiring p ij.1).symm ij.2
    g.wire ij.1.succ w - g.wire ij.1.castSucc w - g.spoke ij.1 ij.2
  | .inr (.inr (.inl a)) => nearEquation (g.path 0) (g.wire 0) a
  | .inr (.inr (.inr a)) => -farEquation (g.path (Fin.last 672))
      (fun j => g.wire (Fin.last 48) ((farWiring p).symm j)) a

set_option maxRecDepth 4000 in
theorem site_weight (p : SwitchOrders) (x : TracedEdge → G) (d : CoreVertex → G →+ G) :
    (∑ e, (d (tracedEnds p e).1 (x e) - d (tracedEnds p e).2 (x e))) =
      ∑ s, d (siteVertex s) (siteEquation p (readTraced x) s) := by
  let g := readTraced x
  change (∑ e, weightedEdge d (tracedEnds p e) (x e)) = _
  rw [weighted_incidence]
  have near := capWeight nearGroup 4 (g.path 0) (g.wire 0) (fun i => d (siteVertex (.inr (.inr (.inl i)))))
  have far := capWeight farGroup 1 (g.path (Fin.last 672))
    (fun j => g.wire (Fin.last 48) ((farWiring p).symm j))
    (fun i => d (siteVertex (.inr (.inr (.inr i)))))
  simp only [nearVertex, farVertex] at near far
  rw [show siteVertex (.inr (.inr (.inl 4))) = leftCap 13 from nearVertex 13] at near
  rw [show siteVertex (.inr (.inr (.inr 1))) = rightCap 0 from farVertex 0] at far
  dsimp only [g, readTraced] at near far
  rw [near, far]
  simp only [sum_sum_type, siteEquation, siteVertex]
  let T := finProdFinEquiv (m := 48) (n := 14)
  have hubs := Equiv.sum_comp T (fun k => d (hubVertex k)
    (g.path k.succ - g.path k.castSucc + g.spoke (T.symm k).1 (T.symm k).2))
  have wires := Equiv.sum_comp T (fun k => d (wireVertex k)
    (let ij := T.symm k
     let w := (rowWiring p ij.1).symm ij.2
     g.wire ij.1.succ w - g.wire ij.1.castSucc w - g.spoke ij.1 ij.2))
  simp only [sum_prod_type, Equiv.symm_apply_apply] at hubs wires
  rw [← hubs, ← wires]
  simp only [map_neg, Finset.sum_neg_distrib]
  have wires_names (i : Slice) :
      (∑ w, d (wireInRow p i w) (g.wire i.succ w - g.wire i.castSucc w - g.spoke i (rowWiring p i w))) =
        ∑ j, d (wireVertex (T (i,j)))
          (g.wire i.succ ((rowWiring p i).symm j) - g.wire i.castSucc ((rowWiring p i).symm j) - g.spoke i j) := by
    have h := Equiv.sum_comp (rowWiring p i).symm (fun w =>
      d (wireInRow p i w) (g.wire i.succ w - g.wire i.castSucc w - g.spoke i (rowWiring p i w)))
    simpa [wireInRow, T, spokeSlot] using h.symm
  simp_rw [← wires_names]
  simp only [nearEquation, farEquation, readTraced]
  abel

theorem all_site_laws (p : SwitchOrders) (g : Grid G) :
    (∀ s, siteEquation p g s = 0) ↔
      Local (choice p) g ∧ FarLaw (choice p).2 (g.path (Fin.last 672)) (g.wire (Fin.last 48)) ∧
        (∀ b ∈ initialBlocks, (b.map (layerCut g 0)).sum = 0) := by
  let T := finProdFinEquiv (m := 48) (n := 14)
  have rootCut : layerCut g 0 = endValues (g.path 0) (g.wire 0) := rfl
  rw [rootCut, ← nearEquations_initial, ← farEquations_final]
  constructor
  · intro eq
    refine ⟨⟨?_, ?_⟩, (fun a => neg_eq_zero.mp (eq (.inr (.inr (.inr a))))),
      (fun a => eq (.inr (.inr (.inl a))))⟩
    · intro i j
      have h := eq (.inl (T (i,j)))
      simp only [siteEquation, T, Equiv.symm_apply_apply] at h
      change g.path (T (i,j)).castSucc = g.path (T (i,j)).succ + g.spoke i j
      exact (sub_eq_zero.mp (show g.path (T (i,j)).succ + g.spoke i j - g.path (T (i,j)).castSucc = 0 by
        simpa only [sub_add_eq_add_sub] using h)).symm
    · intro i w
      have h := eq (.inr (.inl (T (i,rowWiring p i w))))
      simp only [siteEquation, T, Equiv.symm_apply_apply] at h
      exact (sub_eq_zero.mp (show g.wire i.succ w - g.spoke i (rowWiring p i w) - g.wire i.castSucc w = 0 by
        simpa only [sub_right_comm] using h)).symm
  · rintro ⟨localLaw,far,near⟩ (k | (k | (a | a)))
    · obtain ⟨⟨i,j⟩,rfl⟩ := T.surjective k
      simp only [siteEquation, T, Equiv.symm_apply_apply]
      rw [show g.path (T (i,j)).castSucc = g.path (T (i,j)).succ + g.spoke i j from localLaw.hub i j]
      abel
    · obtain ⟨⟨i,j⟩,rfl⟩ := T.surjective k
      simp only [siteEquation, T, Equiv.symm_apply_apply]
      rw [localLaw.strand i ((rowWiring p i).symm j)]
      change _ - (_ - g.spoke i (rowWiring p i ((rowWiring p i).symm j))) - g.spoke i j = 0
      rw [Equiv.apply_symm_apply]
      abel
    · exact near a
    · exact neg_eq_zero.mpr (far a)

theorem traced_conservation (p : SwitchOrders) (x : TracedEdge → G) :
    (∀ v, SwitchGraph.balance (tracedEnds p) x v = 0) ↔
      Local (choice p) (readTraced x) ∧ FarLaw (choice p).2 (spineCurrent x (Fin.last 672))
          (strandCurrent x (Fin.last 48)) ∧
        (∀ b ∈ initialBlocks, (b.map (layerCut (readTraced x) 0)).sum = 0) :=
  (conservation_of_weighted (tracedEnds p) x ⟨siteVertex,siteVertex_inj⟩
    (siteEquation p (readTraced x)) (site_weight p x)).trans (all_site_laws p _)

theorem traced_nonzero (p : SwitchOrders) (x : TracedEdge → G) :
    (∀ e, x e ≠ 0) ↔
      (readTraced x).path (Fin.last 672) ≠ 0 ∧ (∀ w, (readTraced x).wire (Fin.last 48) w ≠ 0) ∧
        ∀ i j, Guard (readTraced x) (choice p) i j := by
  constructor
  · intro h
    exact ⟨h _, (fun w => h _), fun i j => ⟨h _, h _, h _⟩⟩
  · rintro ⟨path, wires, guards⟩ ((k | ⟨i,j⟩) | ⟨i,w⟩)
    · induction k using Fin.lastCases with
      | last => exact path
      | cast k =>
        obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv (m := 48) (n := 14)).surjective k
        exact (guards i j).2.2
    · exact (guards i j).1
    · induction i using Fin.lastCases with
      | last => exact wires w
      | cast i =>
        have h := (guards i (rowWiring p i w)).2.1
        change strandCurrent x i.castSucc ((rowWiring p i).symm (rowWiring p i w)) ≠ 0 at h
        change strandCurrent x i.castSucc w ≠ 0
        simpa only [Equiv.symm_apply_apply] using h

theorem view_valid (p : SwitchOrders) (x : TracedEdge → G) :
    ((∀ v, SwitchGraph.balance (tracedEnds p) x v = 0) ∧ ∀ e, x e ≠ 0) ↔
      Local (choice p) (readTraced x) ∧ Admissible (choice p) (readTraced x) := by
  rw [traced_conservation, traced_nonzero]
  unfold Admissible
  tauto

noncomputable def gridEquiv (p : SwitchOrders) :
    Currents (tracedEnds p) G ≃ {a : Coordinates G // Admissible (choice p) (reconstruct (choice p) a)} where
  toFun x := by
    have h := (view_valid p x.val).mp x.property
    exact ⟨coordinates (readTraced x.val), by rw [reconstruct_unique _ _ h.1]; exact h.2⟩
  invFun a := by
    let g := reconstruct (choice p) a.val
    refine ⟨writeTraced g, (view_valid p _).mpr ?_⟩
    rw [read_writeTraced]
    exact ⟨reconstruct_local _ _, a.property⟩
  left_inv x := by
    apply Subtype.ext
    change writeTraced (reconstruct (choice p) (coordinates (readTraced x.val))) = x.val
    rw [reconstruct_unique _ _ ((view_valid p x.val).mp x.property).1, write_readTraced]
  right_inv a := by
    apply Subtype.ext
    change coordinates (readTraced (writeTraced (reconstruct (choice p) a.val))) = a.val
    rw [read_writeTraced, coordinates_reconstruct]

noncomputable def orderEquiv : (SwitchOrders) ≃ Choice :=
  ((FinalSwitch.routingEquiv 48).trans (Fin.snocEquiv (fun _ : Fin 49 => Equiv.Perm Wire)).symm).trans
    (Equiv.prodComm (Equiv.Perm Wire) (Slice → Equiv.Perm Wire))

theorem orderEquiv_apply (p : SwitchOrders) : orderEquiv p = choice p := rfl

variable [Fintype G] [DecidableEq G]

set_option maxRecDepth 4000 in
theorem matchingCount_traces : matchingCountAt G =
    6 * ∑ σ : Slice → Equiv.Perm Wire, ∑ a : Fin 11 ↪ Wire,
      closePartial a (MoharInvariant.runLayers 48 σ (MoharInvariant.indicator (G := G) initialBlocks)) := by
  classical
  let term (c : Choice) := closeAt c.2 (MoharInvariant.runLayers 48 c.1 (MoharInvariant.indicator (G := G) initialBlocks))
  have each (p : SwitchOrders) :
      (Nat.card (Currents (supportShape (matchingSupport p)) G) : ℤ) = term (choice p) := by
    change _ = closeAt (choice p).2
      (MoharInvariant.runLayers 48 (choice p).1 (MoharInvariant.indicator (G := G) initialBlocks))
    rw [traversal_card, ← Nat.card_eq_fintype_card]
    exact congrArg (fun n : Nat => (n : ℤ)) (Nat.card_congr ((tracedFlowEquiv p G).trans (gridEquiv p)))
  unfold matchingCountAt
  simp_rw [show ∀ p, _ = term (choice p) from each, ← orderEquiv_apply]
  rw [Equiv.sum_comp orderEquiv term, sum_prod_type]
  simp only [term, sum_closeAt, ← mul_sum]

end MoharTrace

namespace MoharInvariant

open MoharBridge

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

private theorem reset_terminal (a b : ℤ) (f : Boundary → ℤ) (S : Boundary) :
    namedPhase a b 13 f S = namedPhase a b 13 (fun T => f ⟨fun _ => false, T.blocks⟩) S := by rfl

private theorem layer_fresh_congr (a b : ℤ) (f g : Boundary → ℤ)
    (eq : ∀ S : Boundary, Full S.blocks → S.seen = (fun _ => false) → f S = g S)
    (S : Boundary) (h : Full S.blocks) :
    namedLayer a b f S = namedLayer a b g S := by
  have last (T : Boundary) (hT : Full T.blocks) :
      namedPhase a b 13 f T = namedPhase a b 13 g T := by
    apply (reset_terminal a b f T).trans
    apply Eq.trans _ (reset_terminal a b g T).symm
    exact namedPhase_congr a b 13 (fun B => f ⟨fun _ => false, B.blocks⟩)
      (fun B => g ⟨fun _ => false, B.blocks⟩)
      (fun B hB => eq ⟨fun _ => false, B.blocks⟩ hB rfl) T hT
  unfold namedLayer
  rw [List.finRange_succ_last, List.foldr_append, List.foldr_append]
  simp only [List.foldr_cons, List.foldr_nil]
  change (List.foldr (namedPhase a b) (namedPhase a b 13 f) ((finRange 13).map Fin.castSucc)) S =
    (List.foldr (namedPhase a b) (namedPhase a b 13 g) ((finRange 13).map Fin.castSucc)) S
  generalize (finRange 13).map Fin.castSucc = js
  induction js generalizing S with
  | nil => exact last S h
  | cons j js ih => exact namedPhase_congr a b j _ _ ih S h

noncomputable def FreshAgreement (seed : State → ℤ) (terminal : Test G) : Prop :=
  ∀ S : Boundary, Full S.blocks → S.seen = (fun _ => false) →
    seed S.packed = terminal.val (indicator S.blocks)

noncomputable def scaledOrder (terminal : Test G) := Test.times (2^14) (sumOrderTest terminal)

set_option maxRecDepth 2000 in
theorem one_layer_agreement (f : State → ℤ) (k : Test G) (h : FreshAgreement f k) :
    FreshAgreement (layer (2*(Fintype.card G : ℤ)) 2 f) (scaledOrder k) := by
  intro S full fresh
  let a := 2*(Fintype.card G : ℤ)
  change layer a 2 f S.packed = (scaledOrder k).val (indicator S.blocks)
  have named := layer_agreement a 2 (fun T => f T.packed) f (fun _ _ => rfl) S full
  rw [← named, layer_fresh_congr a 2 _ _ h S full, layer_evaluation k S full fresh]
  rw [scaledOrder, Test.times_apply, sumOrder_val]

set_option maxRecDepth 2000 in

theorem packed_layers_of_seed (seed : State → ℤ) (terminal : Test G)
    (agrees : FreshAgreement seed terminal) (m : Nat) :
    FreshAgreement ((layer (2*(Fintype.card G : ℤ)) 2)^[m] seed) (scaledOrder^[m] terminal) := by
  induction m with
  | zero => exact agrees
  | succ m ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    exact one_layer_agreement _ _ ih

end MoharInvariant

namespace MoharTrace

open MoharBridge MoharInvariant
open scoped Classical

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

noncomputable def partialTest (a : Fin 11 ↪ Wire) : Test G where
  val := {
    toFun := closePartial a
    map_zero' := by classical simp [closePartial]
    map_add' D E := by
      simp only [closePartial, Pi.add_apply, ← sum_add_distrib]
      apply sum_congr rfl
      intro h _
      apply sum_congr rfl
      intro w _
      split <;> simp }
  extNZ := by
    intro D E eq
    unfold closePartial
    apply sum_congr rfl
    intro h _
    apply sum_congr rfl
    intro w _
    split
    · rename_i ok
      exact eq _ (fun e => by cases e with
        | hub => exact ok.1
        | wire j => exact ok.2.1 j)
    · rfl

noncomputable def seedTest : Test G :=
  Test.times ((2*(Fintype.card G : ℤ))^3*2^9) (Test.total partialTest)

noncomputable def TerminalAgreement (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] : Prop :=
  FreshAgreement (finish (2*(Fintype.card G : ℤ)) 2) (seedTest (G := G))

theorem scale_layer (r : ℤ) (k : Density G → ℤ) (D : Density G) :
    currentLayer (fun x => r * k x) D = r * currentLayer k D := by
  rw [currentLayer_orders (fun x => r * k x) D, currentLayer_orders k D, mul_sum]

theorem order_iteration (m : Nat) (test : Test G) (D : Density G) :
    ((scaledOrder^[m] test).val D) = 2^(14*m) * (currentLayer^[m] test.val) D := by
  induction m generalizing D with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply' (f := scaledOrder), scaledOrder, Test.times_apply, sumOrder_val]
    rw [funext ih, scale_layer, iterate_succ_apply' (f := currentLayer)]
    rw [Nat.mul_succ, pow_add]
    ring

theorem raw_of_terminal (h : TerminalAgreement G) :
    let a := 2*(Fintype.card G : ℤ)
    raw a 2 48 = a^3 * 2^681 *
      ∑ σ : Layer → Equiv.Perm Wire, ∑ s : Fin 11 ↪ Wire,
        closePartial s (runLayers 48 σ (indicator (G := G) initialBlocks)) := by
  let a := 2*(Fintype.card G : ℤ)
  have full : Full initial.blocks := ⟨List.Perm.refl _, by decide⟩
  have replay := packed_layers_of_seed (finish a 2) (seedTest (G := G)) h 48 initial full rfl
  rw [packed_initial, order_iteration, currentLayers_orders] at replay
  change raw a 2 48 = _
  rw [show raw a 2 48 = _ from replay]
  simp only [seedTest, Test.times_apply, Test.total_apply, ← mul_sum, initial,
    partialTest, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  change 2^672 * (a^3*2^9 * _) = a^3 * 2^681 * _
  rw [show (681 : Nat) = 672+9 by decide, pow_add]
  ring

end MoharTrace

namespace SwitchGraph.Witness

noncomputable def transferPolynomial : Polynomial ℚ := MoharBridge.raw (2 * Polynomial.X) 2 48

theorem eval_transfer (q : ℚ) : transferPolynomial.eval q = MoharBridge.raw (2*q) 2 48 := by
  let f := evalRingHom q
  change f (MoharBridge.raw (2 * Polynomial.X) 2 48) = _
  rw [MoharBridge.map_raw, map_mul, map_ofNat,
    show f (Polynomial.X : Polynomial ℚ) = q from Polynomial.eval_X]

noncomputable def IntegerTransferAgreement : Prop := ∀ n : Nat, let q : ℤ := n+1
  matchingCountAt (ZMod (n+1)) * scale q = 6 * MoharBridge.raw (2*q) 2 48

theorem scaled_leading_of_integer_transfer (agrees : IntegerTransferAgreement) :
    leading * (11^3 * 2^681) = 6 * ((MoharBridge.raw 11 2 48 : ℤ) : ℝ) := by
  apply scaled_leading_of_counts transferPolynomial
  · rw [eval_transfer, show (2 : ℚ) * (11/2) = 11 by norm_num]
    have h := MoharBridge.map_raw (Int.castRingHom ℚ) 11 2 48
    simpa only [map_ofNat, Int.coe_castRingHom] using h.symm
  · intro n
    dsimp only
    rw [eval_transfer]
    have h := congrArg (Int.castRingHom ℚ) (agrees n)
    simpa only [map_mul, map_scale, MoharBridge.map_raw, map_add, map_natCast, map_one, map_ofNat,
      Int.coe_castRingHom, Int.cast_natCast] using h

end SwitchGraph.Witness

namespace SwitchGraph.Witness

theorem integer_transfer_of_terminal
    (terminal : ∀ n : Nat, MoharTrace.TerminalAgreement (ZMod (n+1))) :
    IntegerTransferAgreement := by
  intro n
  dsimp only
  have raw := MoharTrace.raw_of_terminal (terminal n)
  simp only [ZMod.card, Nat.cast_add, Nat.cast_one] at raw
  rw [MoharTrace.matchingCount_traces (G := ZMod (n+1)), raw]
  unfold scale
  ring

end SwitchGraph.Witness

namespace MoharBridge

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

private theorem scaledBlock (r : Nat) (hr : 0 < r) :
    let q : ℤ := Fintype.card G
    (2*q-2)^r + (2*q-2)*(-1)^r*2^(r-1) =
      2^r * q * wordsWithSum r (0 : G) := by
  dsimp only
  let q : ℤ := Fintype.card G
  change (2*q-2)^r + (2*q-2)*(-1)^r*2^(r-1) = 2^r * q * _
  rw [mul_assoc (2^r) q, words_formula]
  change _ = 2^r * ((q-1)^r + (q*flag ((0 : G)=0)-1)*(-1)^r)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [show 2*q-2 = 2*(q-1) by ring, mul_pow]
  simp only [Nat.add_one_sub_one, flag, if_true, mul_one, pow_succ]
  ring

private theorem blockProduct (s : State) (positive : ∀ x ∈ s, 0 < blockSize x) :
    let q : ℤ := Fintype.card G
    (s.map fun x =>
      (2*q-2)^(blockSize x) + (2*q-2)*(-1)^(blockSize x)*2^(blockSize x-1)).prod =
      2^(s.map blockSize).sum * q^s.length *
        (s.map fun x => wordsWithSum (blockSize x) (0 : G)).prod := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    dsimp only
    simp only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons, pow_add, pow_succ]
    rw [scaledBlock (G := G) _ (positive x mem_cons_self),
      ih (fun t ht => positive t (mem_cons_of_mem x ht))]
    ring

theorem cap_counts (s : State) (positive : ∀ x ∈ s, 0 < blockSize x)
    (ends : (s.map blockSize).sum = 3) (blocks : s.length ≤ 3) :
    let q : ℤ := Fintype.card G
    cap (2*q) 2 s = (2*q)^3 * 2^3 *
      (s.map fun x => wordsWithSum (blockSize x) (0 : G)).prod := by
  dsimp only
  unfold cap
  rw [blockProduct (G := G) s positive, ends, mul_pow, mul_pow]
  let q : ℤ := Fintype.card G
  have powers (c : ℤ) : c^(3-s.length) * c^s.length = c^3 := by
    rw [← pow_add, Nat.sub_add_cancel blocks]
  calc
    _ = ((2 : ℤ)^(3-s.length) * 2^s.length) * (q^(3-s.length) * q^s.length) *
        2^3 * (s.map fun x => wordsWithSum (blockSize x) (0 : G)).prod := by dsimp [q]; ring
    _ = _ := by rw [powers, powers]

end MoharBridge
namespace MoharInvariant
open MoharBridge

theorem cap_named {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Boundary) (hn : ∀ p ∈ S.blocks, p.Nodup)
    (pos : ∀ p ∈ S.blocks, 0 < p.length) (ends : S.blocks.flatten.length = 3) :
    let q : ℤ := Fintype.card G
    cap (2*q) 2 S.packed = (2*q)^3 * 2^3 *
      (S.blocks.map fun p => wordsWithSum p.length (0 : G)).prod := by
  have perm : S.packed.Perm (S.blocks.map (pack S.seen)) := List.mergeSort_perm _ _
  have sizes : (S.packed.map blockSize).Perm (S.blocks.map List.length) := by
    apply (perm.map _).trans
    rw [List.map_map]
    apply List.Perm.of_eq
    exact map_congr_left fun p hp => block_size _ _ (fits_of_nodup _ (hn p hp))
  have total : (S.packed.map blockSize).sum = 3 := by
    rw [sizes.sum_eq, ← List.length_flatten, ends]
  have positive (z : Nat) (hz : z ∈ S.packed) : 0 < blockSize z := by
    obtain ⟨p, hp, he⟩ := List.mem_map.mp (sizes.mem_iff.mp (List.mem_map.mpr ⟨z, hz, rfl⟩))
    exact he ▸ pos p hp
  have bound (s : State) (h : ∀ z ∈ s, 0 < blockSize z) : s.length ≤ (s.map blockSize).sum := by
    induction s with
    | nil => simp
    | cons z s ih =>
      have := ih (fun a ha => h a (by simp [ha]))
      have := h z mem_cons_self
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  dsimp only
  rw [cap_counts (G := G) _ positive total (total ▸ bound _ positive)]
  have prod := (sizes.map (fun n => wordsWithSum n (0 : G))).prod_eq
  simpa only [List.map_map, Function.comp_def] using congrArg ((2 * (Fintype.card G : ℤ))^3 * 2^3 * ·) prod

end MoharInvariant

namespace MoharInvariant
open MoharBridge

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

abbrev Letter (G : Type*) [Zero G] [Fintype G] [DecidableEq G] := ↥(univ.erase (0 : G))

theorem words_eq_tuples (r : Nat) (s : G) :
    wordsWithSum r s = ∑ x : Fin r → Letter G, flag ((∑ j, (x j).val) = s) := by
  classical
  induction r generalizing s with
  | zero => simp [wordsWithSum, flag, eq_comm]
  | succ r ih =>
    rw [wordsWithSum, ← Finset.sum_attach]
    simp only [Finset.attach_eq_univ, ih]
    let e := Fin.consEquiv (fun _ : Fin (r+1) => Letter G)
    rw [← e.sum_comp (fun x => flag ((∑ j, (x j).val) = s)), sum_prod_type]
    apply sum_congr rfl
    intro z _
    apply sum_congr rfl
    intro x _
    rw [Fin.sum_univ_succ]
    change flag ((∑ j, (x j).val) = s-z.val) = flag (z.val + (∑ j, (x j).val) = s)
    simp [flag, eq_sub_iff_add_eq, add_comm]

theorem cap_tuple_count (S : Boundary) (hn : ∀ p ∈ S.blocks, p.Nodup)
    (pos : ∀ p ∈ S.blocks, 0 < p.length) (ends : S.blocks.flatten.length = 3) :
    let q : ℤ := Fintype.card G
    cap (2*q) 2 S.packed = (2*q)^3 * 2^3 *
      (S.blocks.map fun p => ∑ x : Fin p.length → Letter G, flag ((∑ j, (x j).val) = 0)).prod := by
  simpa only [words_eq_tuples] using cap_named (G := G) S hn pos ends

end MoharInvariant

namespace MoharTerminal
open MoharInvariant MoharBridge
open scoped Classical

abbrev Live := Finset BoundaryEnd

noncomputable def Supported {G : Type*} [Zero G] (L : Live) (x : BoundaryEnd → G) : Prop :=
  ∀ e, x e ≠ 0 ↔ e ∈ L

abbrev Assignment (G : Type*) [Zero G] (L : Live) :=
  { x : BoundaryEnd → G // Supported L x }

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

noncomputable instance assignmentFintype (L : Live) : Fintype (Assignment G L) := Fintype.ofFinite _

private noncomputable def blockPosition (bs : Blocks) := (i : Fin bs.length) × Fin (bs.get i).length

private noncomputable def atPosition (bs : Blocks) (u : blockPosition bs) := (bs.get u.1).get u.2

private noncomputable def positions (bs : Blocks) (L : Live)
    (nd : bs.flatten.Nodup) (cover : bs.flatten.toFinset = L) :
    ((i : Fin bs.length) × Fin (bs.get i).length) ≃ ↥L := by
  let f (u : (i : Fin bs.length) × Fin (bs.get i).length) : ↥L :=
    ⟨atPosition bs u, by
      rw [← cover]
      exact mem_toFinset.mpr (mem_flatten.mpr ⟨bs.get u.1, get_mem .., get_mem ..⟩)⟩
  apply Equiv.ofBijective f
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro e
    have hm : e.val ∈ bs.flatten := mem_toFinset.mp (cover ▸ e.property)
    obtain ⟨p, hp, he⟩ := mem_flatten.mp hm
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp he
    exact ⟨⟨i,j⟩, Subtype.ext hj⟩
  · rw [Fintype.card_sigma, Fintype.card_coe, ← cover, List.toFinset_card_of_nodup nd,
      List.length_flatten]
    simp only [card_fin]
    conv_rhs => rw [← List.ofFn_get (l := bs), List.map_ofFn, List.sum_ofFn]
    rfl

private noncomputable def coordinates (bs : Blocks) (L : Live)
    (nd : bs.flatten.Nodup) (cover : bs.flatten.toFinset = L) :
    Assignment G L ≃ ((i : Fin bs.length) → Fin (bs.get i).length → Letter G) := by
  let pos := positions bs L nd cover
  let read : Assignment G L ≃ (↥L → Letter G) := {
    toFun := fun x e => ⟨x.val e.val, Finset.mem_erase.mpr ⟨(x.property e.val).mpr e.property,
      mem_univ _⟩⟩
    invFun := fun y => ⟨fun e => if h : e ∈ L then (y ⟨e,h⟩).val else 0, by
      intro e
      by_cases h : e ∈ L
      · simpa [h] using (Finset.mem_erase.mp (y ⟨e,h⟩).property).1
      · simp [h]⟩
    left_inv := by
      intro x
      apply Subtype.ext
      funext e
      by_cases h : e ∈ L
      · simp [h]
      · have hz := not_ne_iff.mp (fun he => h ((x.property e).mp he))
        simp [h, hz]
    right_inv := by intro y; funext e; apply Subtype.ext; simp [e.property] }
  exact read.trans ((Equiv.arrowCongr pos.symm (Equiv.refl _)).trans
    (Equiv.piCurry (fun _ _ => Letter G)))

theorem cap_assignments (S : Boundary) (L : Live)
    (nd : S.blocks.flatten.Nodup) (cover : S.blocks.flatten.toFinset = L)
    (pos : ∀ p ∈ S.blocks, 0 < p.length) (size : L.card = 3) :
    let q : ℤ := Fintype.card G
    cap (2*q) 2 S.packed = (2*q)^3 * 2^3 *
      ∑ x : Assignment G L, indicator S.blocks x.val := by
  classical
  have ends : S.blocks.flatten.length = 3 := by
    rw [← List.toFinset_card_of_nodup nd, cover, size]
  dsimp only
  rw [cap_tuple_count (G := G) S (nodup_flatten.mp nd).1 pos ends]
  congr 1
  let bs := S.blocks
  let E := coordinates (G := G) bs L nd cover
  let term (i : Fin bs.length) (v : Fin (bs.get i).length → Letter G) :=
    flag ((∑ j, (v j).val) = 0)
  change (bs.map _).prod = ∑ x : Assignment G L, indicator bs x.val
  have byBlock (f : Block → ℤ) : (bs.map f).prod = ∏ i, f (bs.get i) := by
    conv_lhs => rw [← List.ofFn_get (l := bs), List.map_ofFn, List.prod_ofFn]
    rfl
  rw [byBlock]
  change (∏ i, ∑ v, term i v) = _
  rw [Fintype.prod_sum, ← E.sum_comp]
  apply sum_congr rfl
  intro x _
  unfold indicator
  rw [byBlock]
  apply Finset.prod_congr rfl
  intro i _
  change flag ((∑ j, x.val ((bs.get i).get j)) = 0) = _
  congr 2
  conv_rhs => rw [← List.ofFn_get (l := bs.get i), List.map_ofFn, List.sum_ofFn]
  rfl

end MoharTerminal

namespace MoharTerminal

open MoharBridge MoharInvariant

noncomputable def afterPair (L : Live) (a b : BoundaryEnd) : Live := (L.erase a).erase b

@[simp] theorem afterPair_mem (L : Live) (a b e : BoundaryEnd) :
    e ∈ afterPair L a b ↔ e ≠ b ∧ e ≠ a ∧ e ∈ L := by simp [afterPair]

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

noncomputable def opposite (x : BoundaryEnd → G) (a b : BoundaryEnd) : Prop := x a ≠ 0 ∧ x b = -x a

private theorem trim_pair (L : Live) (a b : BoundaryEnd) (x : Assignment G L) :
    Supported (afterPair L a b) (pairValues x.val a b 0) := by
  intro e
  by_cases ha : e = a <;> by_cases hb : e = b <;> simp [pairValues, ha, hb, x.property]
  exact x.property e

private theorem restore_pair (L : Live) (a b : BoundaryEnd) (different : a ≠ b)
    (ha : a ∈ L) (hb : b ∈ L) (y : Assignment G (afterPair L a b)) (z : Letter G) :
    Supported L (pairValues y.val a b z.val) := by
  intro e
  have nz := (Finset.mem_erase.mp z.property).1
  by_cases ea : e = a
  · subst e; simp [pairValues, ha, nz]
  by_cases eb : e = b
  · subst e; simp [pairValues, different.symm, hb, nz]
  simpa [pairValues, ea, eb] using (y.property e)

noncomputable def oppositeEquiv (L : Live) (a b : BoundaryEnd) (different : a ≠ b) (ha : a ∈ L) (hb : b ∈ L) :
    (Assignment G (afterPair L a b) × Letter G) ≃ {x : Assignment G L // opposite x.val a b} where
  toFun yz := ⟨⟨pairValues yz.1.val a b yz.2.val, restore_pair L a b different ha hb yz.1 yz.2⟩,
    by simp [opposite, pairValues, different.symm, (Finset.mem_erase.mp yz.2.property).1]⟩
  invFun x := (⟨pairValues x.val.val a b 0, trim_pair L a b x.val⟩,
    ⟨x.val.val a, Finset.mem_erase.mpr ⟨x.property.1, mem_univ _⟩⟩)
  left_inv yz := by
    apply Prod.ext
    · apply Subtype.ext
      funext e
      have h := yz.1.property e
      by_cases ea : e = a <;> by_cases eb : e = b <;> simp_all [pairValues]
    · apply Subtype.ext
      simp [pairValues]
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    funext e
    have h := x.property.2
    by_cases ea : e = a <;> by_cases eb : e = b <;> simp_all [pairValues]

open scoped Classical

theorem sum_glue (L : Live) (a b : BoundaryEnd) (different : a ≠ b) (ha : a ∈ L) (hb : b ∈ L)
    (d : Focus) (clean : ∀ p ∈ d.residual, a ∉ p ∧ b ∉ p)
    (K : Assignment G (afterPair L a b) → ℤ) :
    2 * (∑ x : {x : Assignment G L // opposite x.val a b},
      indicator (d.glueSource a b) x.val.val * K ((oppositeEquiv L a b different ha hb).symm x).1) =
    ∑ y : Assignment G (afterPair L a b),
      d.glue (2*(Fintype.card G : ℤ)) 2 (fun bs => indicator bs y.val) * K y := by
  classical
  let E := oppositeEquiv (G := G) L a b different ha hb
  let f (x : {x : Assignment G L // opposite x.val a b}) :=
    indicator (d.glueSource a b) x.val.val * K (E.symm x).1
  change 2 * (∑ x, f x) = _
  rw [← Equiv.sum_comp E f, sum_prod_type, mul_sum]
  apply sum_congr rfl
  intro y _
  have each (z : Letter G) : f (E (y,z)) =
      indicator (d.glueSource a b) (pairValues y.val a b z.val) * K y := by
    unfold f
    rw [Equiv.symm_apply_apply]
    rfl
  have hs : (∑ z : Letter G, indicator (d.glueSource a b) (pairValues y.val a b z.val)) =
      ∑ z : G, flag (z ≠ 0) * indicator (d.glueSource a b) (pairValues y.val a b z) := by
    rw [Finset.sum_coe_sort (f := fun z : G =>
      indicator (d.glueSource a b) (pairValues y.val a b z)) (s := univ.erase 0)]
    simp only [flag, ite_mul, one_mul, zero_mul, ← sum_filter]
    have domain : univ.filter (fun z : G => z ≠ 0) = univ.erase 0 := by
      ext z
      simp
    rw [domain]
  simp_rw [each, ← sum_mul, hs, ← mul_assoc, glue_currents a b different d y.val clean]

theorem ordered_pair_count {A : Type} [DecidableEq A] (members : Finset A) (weight : ℤ) :
    (∑ a ∈ members, ∑ _ ∈ members.erase a, weight) =
      ((members.card * (members.card-1) : Nat) : ℤ) * weight := by
  have each (a : A) (ha : a ∈ members) :
      (∑ _ ∈ members.erase a, weight) = ((members.card-1 : Nat) : ℤ) * weight := by
    simp [Finset.card_erase_of_mem ha, nsmul_eq_mul]
  calc
    _ = ∑ _ ∈ members, ((members.card-1 : Nat) : ℤ) * weight := sum_congr rfl each
    _ = _ := by simp [nsmul_eq_mul, Nat.cast_mul, mul_assoc]

theorem indexed_pair_count {I A : Type} [Fintype I] [DecidableEq A] [DecidableEq I]
    (hubFirst : Bool) (left right : I → Finset A) (weight : I → I → ℤ)
    (offDiag : ∀ i j, i ≠ j → Disjoint (left i) (right j))
    (diag : ∀ i, if hubFirst then Disjoint (left i) (right i) else left i = right i) :
    (∑ i, ∑ x ∈ left i, ∑ j, ∑ _ ∈ (right j).erase x, weight i j) =
      ∑ i, ∑ j, (((left i).card *
        ((right j).card - if !hubFirst && i == j then 1 else 0) : Nat) : ℤ) * weight i j := by
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  have independent (different : Disjoint (left i) (right j)) :
      (∑ x ∈ left i, ∑ _ ∈ (right j).erase x, weight i j) =
        (((left i).card * (right j).card : Nat) : ℤ) * weight i j := by
    have keep (x : A) (hx : x ∈ left i) :=
      Finset.erase_eq_of_notMem (fun hy => Finset.disjoint_left.mp different hx hy)
    calc
      _ = ∑ _ ∈ left i, ∑ _ ∈ right j, weight i j :=
        sum_congr rfl fun x hx => by rw [keep x hx]
      _ = _ := by simp [Nat.cast_mul, mul_assoc]
  by_cases hij : i = j
  · subst j
    cases h : hubFirst
    · have eq : left i = right i := by simpa [h] using diag i
      simpa [h, eq] using ordered_pair_count (right i) (weight i i)
    · have disjoint : Disjoint (left i) (right i) := by simpa [h] using diag i
      simpa [h] using independent disjoint
  · simpa [hij] using independent (offDiag i j hij)

end MoharTerminal

namespace MoharInvariant

open MoharBridge

noncomputable def orderedBlocks (S : Boundary) : Blocks :=
  S.blocks.mergeSort (fun x y => decide (pack S.seen x ≤ pack S.seen y))

theorem orderedBlocks_perm (S : Boundary) : (orderedBlocks S).Perm S.blocks :=
  List.mergeSort_perm _ _

theorem orderedBlocks_packed (S : Boundary) : (orderedBlocks S).map (pack S.seen) = S.packed := by
  unfold orderedBlocks Boundary.packed
  exact List.map_mergeSort (fun _ _ _ _ => rfl)

theorem sum_zipIdx {A R : Type*} [AddCommMonoid R] (xs : List A) (f : A × Nat → R) :
    (xs.zipIdx.map f).sum = ∑ i : Fin xs.length, f (xs.get i, i.val) := by
  have asFn : xs.zipIdx = List.ofFn (fun i : Fin xs.length => (xs.get i, i.val)) := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp [List.getElem_zipIdx, List.get_eq_getElem]
  rw [asFn, List.map_ofFn, List.sum_ofFn]
  rfl

theorem sum_mapped_zipIdx {A B R : Type*} [AddCommMonoid R] (xs : List A)
    (e : A → B) (f : B × Nat → R) :
    ((xs.map e).zipIdx.map f).sum = ∑ i : Fin xs.length, f (e (xs.get i), i.val) := by
  rw [List.zipIdx_map, List.map_map, sum_zipIdx]
  rfl

theorem focusPair_flatten (bs : Blocks) (i j : Fin bs.length) (a b : BoundaryEnd) (ne : a ≠ b)
    (ha : a ∈ bs.get i) (hb : b ∈ bs.get j) :
    ((focusPair bs i j a b).glueSource a b).flatten.Perm bs.flatten :=
  (selectedPairAt bs i j a b ne ha hb).flatten_perm.symm

theorem focusPair_indicator {G : Type*} [AddCommGroup G] [DecidableEq G]
    (bs : Blocks) (i j : Fin bs.length) (a b : BoundaryEnd) (ne : a ≠ b)
    (ha : a ∈ bs.get i) (hb : b ∈ bs.get j) (x : BoundaryEnd → G) :
    indicator ((focusPair bs i j a b).glueSource a b) x = indicator bs x :=
  ((selectedPairAt bs i j a b ne ha hb).indicator_eq x).symm

theorem pair_repack {R : Type*} [Zero R] (v : Seen) (f : State → R)
    (r m : Blocks) (rs : State) (hr : rs.Perm (r.map (pack v)))
    (good : ∀ p ∈ r, p.length ≠ 1) (nd : ∀ p ∈ m, p.Nodup) :
    replaceBlocks rs (m.map (pack v)) id f = clean v (fun S => f S.packed) (m ++ r) :=
  repackWith v v id f r m rs hr good nd (fun _ _ => rfl)

theorem pair_same_code {R : Type*} [CommRing R] (a b : R) (v : Seen) (f : State → R)
    (left right : BoundaryEnd) (p : Block) (r : Blocks) (rs : State)
    (hr : rs.Perm (r.map (pack v))) (good : ∀ q ∈ r, q.length ≠ 1) (nd : p.Nodup) :
    (a-b) * replaceBlocks rs [pack v (left :: right :: p) - pack v [left] - pack v [right]] id f =
      (Focus.same p r).glue a b (clean v (fun S => f S.packed)) := by
  have rem : pack v (left :: right :: p) - pack v [left] - pack v [right] = pack v p := by
    rw [pack_cons, pack_cons v right]
    omega
  rw [rem]
  unfold Focus.glue
  exact congrArg ((a-b) * ·) (pair_repack v f r [p] rs hr good (by simpa using nd))

theorem pair_apart_code {R : Type*} [CommRing R] (a b : R) (v : Seen) (f : State → R)
    (left right : BoundaryEnd) (p h : Block) (r : Blocks) (rs : State)
    (hr : rs.Perm (r.map (pack v))) (good : ∀ q ∈ r, q.length ≠ 1)
    (nd : (p ++ h).Nodup) :
    let x := pack v (left :: p)
    let y := pack v (right :: h)
    b * (replaceBlocks rs [x+y-pack v [left]-pack v [right]] id f -
      replaceBlocks rs [x-pack v [left], y-pack v [right]] id f) =
      (Focus.apart p h r).glue a b (clean v (fun S => f S.packed)) := by
  have both : pack v (left :: p) + pack v (right :: h) - pack v [left] - pack v [right] =
      pack v (p ++ h) := by
    rw [pack_cons, pack_cons v right, pack_append]
    omega
  have one : pack v (left :: p) - pack v [left] = pack v p := by rw [pack_cons]; omega
  have two : pack v (right :: h) - pack v [right] = pack v h := by rw [pack_cons]; omega
  dsimp only
  rw [both, one, two]
  unfold Focus.glue
  have together := pair_repack v f r [p ++ h] rs hr good (by simpa using nd)
  have separate := pair_repack v f r [p,h] rs hr good (by
    simpa [nd.of_append_left, nd.of_append_right])
  exact congrArg (b * ·) (congrArg₂ (· - ·) together separate)

end MoharInvariant

namespace MoharTerminal

open MoharBridge MoharInvariant
open scoped Classical

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

noncomputable def AgreesOn (L : Live) (f : State → ℤ) (K : Assignment G L → ℤ) : Prop :=
  ∀ bs : Blocks, bs.flatten.Nodup → bs.flatten.toFinset = L →
    (∀ p ∈ bs, 2 ≤ p.length) →
    f (Boundary.packed ⟨fun _ => false, bs⟩) =
      ∑ x : Assignment G L, indicator bs x.val * K x

theorem residual_live (L : Live) (d : Focus) (a b : BoundaryEnd)
    (nd : (d.glueSource a b).flatten.Nodup) (cover : (d.glueSource a b).flatten.toFinset = L) :
    d.residual.flatten.Nodup ∧ d.residual.flatten.toFinset = afterPair L a b ∧
      ∀ p ∈ d.residual, a ∉ p ∧ b ∉ p := by
  have perm : (d.glueSource a b).flatten.Perm (a :: b :: d.residual.flatten) := by
    apply perm_iff_count.mpr
    intro e
    cases d <;> simp [Focus.glueSource, Focus.residual, count_cons, Nat.add_assoc]
  have h := perm.nodup_iff.mp nd
  have noA : a ∉ d.residual.flatten := fun m => (nodup_cons.mp h).1 (mem_cons_of_mem _ m)
  have noB := (nodup_cons.mp (nodup_cons.mp h).2).1
  have newCover : d.residual.flatten.toFinset = afterPair L a b := by
    have fullCover := (List.toFinset_eq_of_perm _ _ perm).symm.trans cover
    rw [← fullCover]
    ext e
    simp only [mem_toFinset, afterPair_mem, List.mem_cons]
    constructor
    · intro m
      refine ⟨?_, ?_, Or.inr (Or.inr m)⟩
      · intro eq; exact noB (eq ▸ m)
      · intro eq; exact noA (eq ▸ m)
    · rintro ⟨noB, noA, ma | mb | rest⟩
      · exact False.elim (noA ma)
      · exact False.elim (noB mb)
      · exact rest
  refine ⟨(nodup_cons.mp (nodup_cons.mp h).2).2, newCover, ?_⟩
  intro p hp
  exact ⟨fun m => noA (mem_flatten.mpr ⟨p,hp,m⟩), fun m => noB (mem_flatten.mpr ⟨p,hp,m⟩)⟩

theorem clean_on_live (L : Live) (f : State → ℤ) (K : Assignment G L → ℤ)
    (agrees : AgreesOn L f K) (bs : Blocks) (nd : bs.flatten.Nodup) (cover : bs.flatten.toFinset = L) :
    clean (fun _ => false) (fun S => f S.packed) bs =
      ∑ x : Assignment G L, indicator bs x.val * K x := by
  classical
  unfold clean
  split
  · rename_i singleton
    obtain ⟨p, hp, size⟩ := List.any_eq_true.mp singleton
    obtain ⟨e, rfl⟩ := List.length_eq_one_iff.mp (beq_iff_eq.mp size)
    have ea : e ∈ L := by
      rw [← cover]
      exact mem_toFinset.mpr (mem_flatten.mpr ⟨[e],hp,by simp⟩)
    refine (Finset.sum_eq_zero fun x _ => ?_).symm
    have perm := ((perm_cons_erase hp).map (fun b => flag ((b.map x.val).sum = 0))).prod_eq
    have z : indicator bs x.val = 0 := by
      change indicator bs x.val = _
      rw [show indicator bs x.val = indicator ([e] :: bs.erase [e]) x.val from perm]
      simp only [indicator_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      simp [flag, (x.property e).mpr ea]
    simp [z]
  · rename_i noSingleton
    have flatten := clean_flatten bs
    have size := clean_sizes bs noSingleton
    dsimp only
    rw [agrees _ (flatten ▸ nd) (flatten ▸ cover) size]
    apply sum_congr rfl
    intro x _
    congr 1
    clear noSingleton cover nd size flatten agrees
    induction bs with
    | nil => rfl
    | cons p rest ih =>
      cases p with
      | nil => exact ih.trans (empty_neutral x.val rest).symm
      | cons e p => exact congrArg (flag (((e :: p).map x.val).sum = 0) * ·) ih

theorem glue_on_live (L : Live) (a b : BoundaryEnd) (different : a ≠ b) (ha : a ∈ L) (hb : b ∈ L)
    (d : Focus) (cleanEnds : ∀ p ∈ d.residual, a ∉ p ∧ b ∉ p)
    (nd : d.residual.flatten.Nodup) (cover : d.residual.flatten.toFinset = afterPair L a b)
    (f : State → ℤ) (K : Assignment G (afterPair L a b) → ℤ)
    (agrees : AgreesOn (afterPair L a b) f K) :
    d.glue (2*(Fintype.card G : ℤ)) 2 (clean (fun _ => false) (fun S => f S.packed)) =
      2 * (∑ x : {x : Assignment G L // opposite x.val a b},
        indicator (d.glueSource a b) x.val.val * K ((oppositeEquiv L a b different ha hb).symm x).1) := by
  rw [sum_glue L a b different ha hb d cleanEnds K]
  cases d with
  | same p r =>
    rw [Focus.glue, clean_on_live _ _ _ agrees (p :: r) nd cover, mul_sum]
    exact sum_congr rfl (fun y _ => by rw [Focus.glue, mul_assoc])
  | apart p h r =>
    have eq : ((p ++ h) :: r).flatten = (p :: h :: r).flatten := by simp [List.append_assoc]
    rw [Focus.glue, clean_on_live _ _ _ agrees ((p ++ h) :: r) (eq ▸ nd) (eq ▸ cover),
      clean_on_live _ _ _ agrees (p :: h :: r) nd cover, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl (fun y _ => by rw [Focus.glue, ← sub_mul, mul_assoc])

end MoharTerminal

namespace MoharTerminal

open MoharBridge MoharInvariant

noncomputable def freshPack : Block → Nat := pack (fun _ => false)

noncomputable def pickEnd (p : Block) (kind : Nat) : Finset BoundaryEnd :=
  (selectedEnds (fun _ => false) p kind).toFinset

theorem pickEnd_mem (p : Block) (k : Nat) (a : BoundaryEnd) :
    a ∈ pickEnd p k ↔ a ∈ p ∧ freshPack [a] = k := by
  simp only [pickEnd, List.mem_toFinset, selected_mem, freshPack]

private theorem pickEnd_card (p : Block) (h : p.Nodup) (k : Nat) (hk : k = 1 ∨ k = 16) :
    (pickEnd p k).card = digit (freshPack p) k :=
  (List.toFinset_card_of_nodup (h.filter _)).trans (selected_count _ _ h k hk)

theorem get_disjoint (bs : Blocks) (nd : bs.flatten.Nodup) (i j : Fin bs.length) (ne : i ≠ j) :
    (bs.get i).Disjoint (bs.get j) := by
  have h := List.pairwise_iff_get.mp (nodup_flatten.mp nd).2
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact h i j lt
  · exact (h j i gt).symm

private noncomputable def packedTerm (a b : ℤ) (f : State → ℤ) (s : State) (first : Nat)
    (x y i j : Nat) : ℤ :=
  let k more := replaceBlocks (dropPositions s i j) more id f
  if i = j then (a-b) * k [x-first-1]
  else b * (k [x+y-first-1] - k [x-first,y-1])

private theorem code_term (a b : ℤ) (f : State → ℤ) (bs : Blocks)
    (nd : bs.flatten.Nodup) (good : ∀ p ∈ bs, 2 ≤ p.length)
    (first : Nat) (i j : Fin bs.length) (u v : BoundaryEnd) (ne : u ≠ v)
    (hu : u ∈ pickEnd (bs.get i) first) (hv : v ∈ pickEnd (bs.get j) 1) :
    packedTerm a b f (bs.map freshPack) first (freshPack (bs.get i)) (freshPack (bs.get j)) i j =
      (focusPair bs i j u v).glue a b (clean (fun _ => false) (fun S => f S.packed)) := by
  obtain ⟨hu, uCode⟩ := (pickEnd_mem _ _ _).mp hu
  obtain ⟨hv, vCode⟩ := (pickEnd_mem _ _ _).mp hv
  let r := dropPositions bs i j
  have hrest : (dropPositions (bs.map freshPack) i j).Perm (r.map freshPack) :=
    List.Perm.of_eq (map_dropPositions _ _ _ _)
  by_cases same : i = j
  · subst j
    have goodRest : ∀ p ∈ r, p.length ≠ 1 := by
      intro p hp
      have hp' := (drop_same_perm bs i).mem_iff.mp (mem_cons_of_mem _ hp)
      have := good p hp'
      omega
    let p := ((bs.get i).erase u).erase v
    have ndP : p.Nodup := List.Nodup.erase _ (List.Nodup.erase _ ((nodup_flatten.mp nd).1 _ (get_mem ..)))
    have hp := (perm_cons_erase hu).trans
      ((perm_cons_erase ((List.mem_erase_of_ne ne.symm).mpr hv)).cons u)
    have code : freshPack (bs.get i) = freshPack (u :: v :: p) := pack_perm _ hp
    unfold packedTerm focusPair
    simp only [if_pos rfl]
    have term := pair_same_code a b (fun _ => false) f u v p r _ hrest goodRest ndP
    change (a-b) * replaceBlocks (dropPositions (bs.map freshPack) i i)
      [freshPack (u :: v :: p) - freshPack [u] - freshPack [v]] id f = _ at term
    rw [← code, uCode, vCode] at term
    exact term
  · have distinct := get_disjoint bs nd i j same
    have goodRest : ∀ p ∈ r, p.length ≠ 1 := by
      intro p hp
      have hp' := (drop_apart_perm bs i j same).mem_iff.mp
        (mem_cons_of_mem _ (mem_cons_of_mem _ hp))
      have := good p hp'
      omega
    let p := (bs.get i).erase u
    let h := (bs.get j).erase v
    have ndP : p.Nodup := List.Nodup.erase _ ((nodup_flatten.mp nd).1 _ (get_mem ..))
    have ndH : h.Nodup := List.Nodup.erase _ ((nodup_flatten.mp nd).1 _ (get_mem ..))
    have ndPH : (p ++ h).Nodup :=
      ndP.append ndH (fun _ ep eh => distinct (List.mem_of_mem_erase ep) (List.mem_of_mem_erase eh))
    have xCode : freshPack (bs.get i) = freshPack (u :: p) := pack_perm _ (perm_cons_erase hu)
    have yCode : freshPack (bs.get j) = freshPack (v :: h) := pack_perm _ (perm_cons_erase hv)
    have term := pair_apart_code a b (fun _ => false) f u v p h r _ hrest goodRest ndPH
    dsimp only at term
    change b * (replaceBlocks (dropPositions (bs.map freshPack) i j)
      [freshPack (u :: p)+freshPack (v :: h)-freshPack [u]-freshPack [v]] id f -
      replaceBlocks (dropPositions (bs.map freshPack) i j)
        [freshPack (u :: p)-freshPack [u],freshPack (v :: h)-freshPack [v]] id f) = _ at term
    rw [← xCode, ← yCode, uCode, vCode] at term
    have ij : i.val ≠ j.val := fun eq => same (Fin.ext eq)
    simpa only [packedTerm, focusPair, if_neg same, if_neg ij] using term

theorem closePair_blocks (hubFirst : Bool) (a b : ℤ) (f : State → ℤ) (bs : Blocks)
    (nd : bs.flatten.Nodup) (good : ∀ p ∈ bs, 2 ≤ p.length) :
    let first := if hubFirst then 16 else 1
    closePair hubFirst a b f (bs.map freshPack) =
      ∑ i : Fin bs.length, ∑ u ∈ pickEnd (bs.get i) first,
        ∑ j : Fin bs.length, ∑ v ∈ (pickEnd (bs.get j) 1).erase u,
          (focusPair bs i j u v).glue a b (clean (fun _ => false) (fun S => f S.packed)) := by
  let first := if hubFirst then 16 else 1
  let term (i j : Fin bs.length) := packedTerm a b f (bs.map freshPack) first
    (freshPack (bs.get i)) (freshPack (bs.get j)) i j
  let left (i : Fin bs.length) := pickEnd (bs.get i) first
  let right (j : Fin bs.length) := pickEnd (bs.get j) 1
  change _ = ∑ i, ∑ u ∈ left i, ∑ j, ∑ v ∈ (right j).erase u, _
  have repack : (∑ i, ∑ u ∈ left i, ∑ j, ∑ v ∈ (right j).erase u, term i j) =
      ∑ i, ∑ j, (((left i).card *
        ((right j).card - if !hubFirst && i == j then 1 else 0) : Nat) : ℤ) * term i j := by
    apply indexed_pair_count
    · intro i j ne
      apply Finset.disjoint_left.mpr
      intro e hi hj
      exact get_disjoint bs nd i j ne ((pickEnd_mem _ _ _).mp hi).1 ((pickEnd_mem _ _ _).mp hj).1
    · intro i
      cases hubFirst
      · rfl
      · apply Finset.disjoint_left.mpr
        intro e hl hr
        have h₁ := ((pickEnd_mem _ _ _).mp hl).2
        have h₂ := ((pickEnd_mem _ _ _).mp hr).2
        change freshPack [e] = 16 at h₁
        change freshPack [e] = 1 at h₂
        omega
  calc
    _ = ∑ i, ∑ j, (((left i).card *
        ((right j).card - if !hubFirst && i == j then 1 else 0) : Nat) : ℤ) * term i j := by
      simp only [closePair, sum_mapped_zipIdx]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      have hFirst : first = 1 ∨ first = 16 := by cases hubFirst <;> decide
      rw [show (left i).card = _ from pickEnd_card _ ((nodup_flatten.mp nd).1 _ (get_mem ..)) _ hFirst,
        show (right j).card = _ from pickEnd_card _ ((nodup_flatten.mp nd).1 _ (get_mem ..)) _ (.inl rfl)]
      have same : (i.val == j.val) = (i == j) := by
        apply Bool.eq_iff_iff.mpr
        simp [Fin.val_inj]
      simp only [same]
      let w := digit (freshPack (bs.get i)) first *
        (digit (freshPack (bs.get j)) 1 - (if !hubFirst && i == j then 1 else 0))
      change (if w == 0 then 0 else (w : ℤ) * term i j) = (w : ℤ) * term i j
      simp only [beq_iff_eq]
      split_ifs with h
      · simp [h]
      · rfl
    _ = ∑ i, ∑ u ∈ left i, ∑ j, ∑ v ∈ (right j).erase u, term i j := repack.symm
    _ = _ := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro u hu
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro v hv
      obtain ⟨different, hv⟩ := Finset.mem_erase.mp hv
      exact code_term a b f bs nd good first i j u v different.symm hu hv

end MoharTerminal

namespace MoharTerminal

open MoharBridge MoharInvariant
open scoped Classical

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

abbrev Family (G : Type) [Zero G] := ∀ L : Live, Assignment G L → ℤ

noncomputable def pairAt (K : Family G) (L : Live) (x : Assignment G L) (a b : BoundaryEnd) : ℤ :=
  if h : a ∈ L ∧ b ∈ L ∧ a ≠ b ∧ opposite x.val a b then
    K (afterPair L a b) ((oppositeEquiv L a b h.2.2.1 h.1 h.2.1).symm ⟨x,h.2.2.2⟩).1
  else 0

noncomputable def pairFamily (hubFirst : Bool) (K : Family G) : Family G :=
  fun L x =>
    let first := if hubFirst then 16 else 1
    2 * ∑ a ∈ L.filter (fun a => freshPack [a] = first),
      ∑ b ∈ (L.filter (fun b => freshPack [b] = 1)).erase a, pairAt K L x a b

theorem sum_blocks {R : Type*} [AddCommMonoid R]
    (bs : Blocks) (nd : bs.flatten.Nodup) (L : Live) (cover : bs.flatten.toFinset = L)
    (p : BoundaryEnd → Prop) [DecidablePred p] (f : BoundaryEnd → R) :
    (∑ i : Fin bs.length, ∑ a ∈ (bs.get i).toFinset.filter p, f a) = ∑ a ∈ L.filter p, f a := by
  classical
  let parts (i : Fin bs.length) := (bs.get i).toFinset.filter p
  have disj : Set.PairwiseDisjoint (↑(univ : Finset (Fin bs.length)) : Set _) parts := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact get_disjoint bs nd i j ne (mem_toFinset.mp (mem_filter.mp ha).1)
      (mem_toFinset.mp (mem_filter.mp hb).1)
  rw [← Finset.sum_biUnion disj]
  congr 1
  ext a
  simp only [parts, Finset.mem_biUnion, mem_univ, true_and, mem_filter, mem_toFinset]
  rw [← cover, mem_toFinset, mem_flatten]
  constructor
  · rintro ⟨i, hi, hp⟩
    exact ⟨⟨bs.get i, get_mem .., hi⟩, hp⟩
  · rintro ⟨⟨b, hb, ha⟩, hp⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hb
    exact ⟨i, ha, hp⟩

private theorem sum_pairAt (L : Live) (a b : BoundaryEnd) (ne : a ≠ b) (ha : a ∈ L) (hb : b ∈ L)
    (bs : Blocks) (K : Family G) :
    (∑ x : {x : Assignment G L // opposite x.val a b},
      indicator bs x.val.val * K _ ((oppositeEquiv L a b ne ha hb).symm x).1) =
    ∑ x : Assignment G L, indicator bs x.val * pairAt K L x a b := by
  classical
  let Q (x : Assignment G L) := opposite x.val a b
  let f (x : Assignment G L) := indicator bs x.val * pairAt K L x a b
  have reindex := Finset.sum_subtype (p := Q) (F := inferInstance) ((univ : Finset (Assignment G L)).filter Q)
    (fun x => by simp only [mem_filter, mem_univ, true_and]) f
  have term (x : {x : Assignment G L // opposite x.val a b}) :
      f x.val = indicator bs x.val.val * K _ ((oppositeEquiv L a b ne ha hb).symm x).1 := by
    dsimp only [f]
    rw [pairAt, dif_pos ⟨ha,hb,ne,x.property⟩]
  rw [← show (∑ x : Subtype Q, f x.val) = _ from sum_congr rfl (fun x _ => term x)]
  rw [← reindex, sum_filter]
  apply sum_congr rfl
  intro x _
  change (if Q x then f x else 0) = f x
  by_cases hx : Q x
  · rw [if_pos hx]
  · have no : ¬ (a ∈ L ∧ b ∈ L ∧ a ≠ b ∧ opposite x.val a b) := fun h => hx h.2.2.2
    simp [f, hx, pairAt, no]

theorem agrees_pair (hubFirst : Bool) (L : Live) (f : State → ℤ) (K : Family G)
    (agreements : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → AgreesOn (afterPair L a b) f (K (afterPair L a b))) :
    AgreesOn L (closePair hubFirst (2*(Fintype.card G : ℤ)) 2 f) (pairFamily hubFirst K L) := by
  classical
  intro bs nd cover good
  let S : Boundary := ⟨fun _ => false, bs⟩
  let xs := orderedBlocks S
  have perm : xs.Perm bs := orderedBlocks_perm S
  have n : xs.flatten.Nodup := perm.flatten.nodup_iff.mpr nd
  have c : xs.flatten.toFinset = L := (List.toFinset_eq_of_perm _ _ perm.flatten).trans cover
  have g : ∀ p ∈ xs, 2 ≤ p.length := fun p hp => good p (perm.mem_iff.mp hp)
  let first := if hubFirst then 16 else 1
  have pck : xs.map freshPack = S.packed := orderedBlocks_packed S
  change closePair hubFirst _ _ _ S.packed = _
  rw [← pck, closePair_blocks hubFirst _ 2 f xs n g]
  have each (i j : Fin xs.length) (a b : BoundaryEnd) (ha : a ∈ pickEnd (xs.get i) first)
      (hb : b ∈ (pickEnd (xs.get j) 1).erase a) :
      (focusPair xs i j a b).glue (2*(Fintype.card G : ℤ)) 2
        (clean (fun _ => false) (fun T => f T.packed)) =
        2 * ∑ x : Assignment G L, indicator bs x.val * pairAt K L x a b := by
    obtain ⟨hne,hb⟩ := Finset.mem_erase.mp hb
    have ne := hne.symm
    have hae := ((pickEnd_mem ..).mp ha).1
    have hbe := ((pickEnd_mem ..).mp hb).1
    have present (k : Fin xs.length) (a : BoundaryEnd) (m : a ∈ xs.get k) : a ∈ L := by
      rw [← c]
      exact mem_toFinset.mpr (mem_flatten.mpr ⟨_, get_mem .., m⟩)
    have hA := present i a hae
    have hB := present j b hbe
    let d := focusPair xs i j a b
    have source := (focusPair_flatten xs i j a b ne hae hbe).trans perm.flatten
    obtain ⟨res, stays, cleanEnds⟩ := residual_live L d a b (source.nodup_iff.mpr nd)
      ((List.toFinset_eq_of_perm _ _ source).trans cover)
    rw [glue_on_live L a b ne hA hB d cleanEnds res stays f _ (agreements a hA b hB ne),
      sum_pairAt L a b ne hA hB _ K]
    congr 1
    apply sum_congr rfl
    intro x _
    have indicator_eq := (focusPair_indicator xs i j a b ne hae hbe x.val).trans
      ((perm.map (fun p : Block => flag ((p.map x.val).sum = 0))).prod_eq)
    rw [indicator_eq]
    rfl
  have pairSum : (∑ i, ∑ a ∈ pickEnd (xs.get i) first, ∑ j, ∑ b ∈ (pickEnd (xs.get j) 1).erase a,
        (focusPair xs i j a b).glue (2*(Fintype.card G : ℤ)) 2
          (clean (fun _ => false) (fun T => f T.packed))) =
      ∑ i, ∑ a ∈ pickEnd (xs.get i) first, ∑ j, ∑ b ∈ (pickEnd (xs.get j) 1).erase a,
        2 * ∑ x : Assignment G L, indicator bs x.val * pairAt K L x a b := by
    exact sum_congr rfl fun i _ => sum_congr rfl fun a ha =>
      sum_congr rfl fun j _ => sum_congr rfl fun b hb => each i j a b ha hb
  rw [pairSum]
  have erase (B : Block) (a : BoundaryEnd) :
      (pickEnd B 1).erase a = B.toFinset.filter (fun b => freshPack [b] = 1 ∧ b ≠ a) := by
    ext b
    simp [pickEnd_mem, and_comm, and_left_comm]
  simp only [erase]
  have asFilter (p : Block) (k : Nat) : pickEnd p k = p.toFinset.filter (fun e => freshPack [e] = k) := by
    ext e
    simp [pickEnd_mem]
  simp_rw [sum_blocks xs n L c, asFilter, sum_blocks xs n L c]
  have eraseL (a : BoundaryEnd) :
      (L.filter (fun b => freshPack [b] = 1)).erase a = L.filter (fun b => freshPack [b] = 1 ∧ b ≠ a) := by
    ext b
    simp [and_comm, and_left_comm]
  simp only [pairFamily, eraseL, ← mul_sum]
  let A := L.filter (fun a => freshPack [a] = first)
  let B (a : BoundaryEnd) := L.filter (fun b => freshPack [b] = 1 ∧ b ≠ a)
  let t (x : Assignment G L) (a b : BoundaryEnd) := indicator bs x.val * pairAt K L x a b
  change 2 * (∑ a ∈ A, ∑ b ∈ B a, ∑ x, t x a b) =
    ∑ x : Assignment G L, indicator bs x.val * (2 * ∑ a ∈ A, ∑ b ∈ B a, pairAt K L x a b)
  have flip : (∑ a ∈ A, ∑ b ∈ B a, ∑ x, t x a b) = ∑ x, ∑ a ∈ A, ∑ b ∈ B a, t x a b := by
    calc
      _ = ∑ a ∈ A, ∑ x, ∑ b ∈ B a, t x a b := sum_congr rfl fun a _ => sum_comm
      _ = _ := sum_comm
  rw [flip, mul_sum]
  apply sum_congr rfl
  intro x _
  simp only [t, ← mul_sum]
  ring

theorem agrees_cap (L : Live) (size : L.card = 3) :
    AgreesOn (G := G) L (cap (2*(Fintype.card G : ℤ)) 2)
      (fun _ => (2*(Fintype.card G : ℤ))^3 * 2^3) := by
  intro bs nd cover good
  rw [cap_assignments ⟨fun _ => false, bs⟩ L nd cover (fun b hb => by have := good b hb; omega) size,
    mul_sum]
  exact sum_congr rfl fun x _ => mul_comm _ _

noncomputable def baseFamily : Family G :=
  fun _ x => (2*(Fintype.card G : ℤ))^3 * 2^3 * flag ((∑ e, x.val e) = 0)

theorem block_total (L : Live) (bs : Blocks) (nd : bs.flatten.Nodup) (cover : bs.flatten.toFinset = L)
    (x : Assignment G L) (zeroBlocks : ∀ p ∈ bs, (p.map x.val).sum = 0) :
    (∑ e, x.val e) = 0 := by
  classical
  have restrict :=
    Finset.sum_subset L.subset_univ (fun e _ notLive => not_ne_iff.mp (notLive ∘ (x.property e).mp))
  have byBlocks := sum_blocks bs nd L cover (fun _ => True) x.val
  simp only [Finset.filter_true] at byBlocks
  rw [← restrict, ← byBlocks]
  apply Finset.sum_eq_zero
  intro i _
  have ni := (nodup_flatten.mp nd).1 (bs.get i) (get_mem ..)
  rw [List.sum_toFinset _ ni]
  exact zeroBlocks _ (get_mem ..)

theorem agrees_base (L : Live) (size : L.card = 3) :
    AgreesOn (G := G) L (cap (2*(Fintype.card G : ℤ)) 2) (baseFamily L) := by
  intro bs nd cover good
  rw [agrees_cap (G := G) L size bs nd cover good]
  apply sum_congr rfl
  intro x _
  by_cases allZero : ∀ p ∈ bs, (p.map x.val).sum = 0
  · simp [baseFamily, flag, block_total L bs nd cover x allZero]
  · have z : indicator bs x.val = 0 := by
      obtain ⟨p, h⟩ := not_forall.mp allZero
      obtain ⟨hp, nonzero⟩ := Classical.not_imp.mp h
      have eq := ((perm_cons_erase hp).map (fun b : Block => flag ((b.map x.val).sum = 0))).prod_eq
      change indicator bs x.val = indicator (p :: bs.erase p) x.val at eq
      rw [eq, indicator_cons]
      simp [flag, nonzero]
    simp [z]

theorem afterPair_card (L : Live) (a b : BoundaryEnd) (ha : a ∈ L) (hb : b ∈ L) (ne : a ≠ b) :
    (afterPair L a b).card = L.card - 2 := by
  unfold afterPair
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne.symm,hb⟩), Finset.card_erase_of_mem ha]
  omega

theorem agrees_iteratedPairs (m : Nat) (L : Live) (size : L.card = 3+2*m) :
    AgreesOn (G := G) L
      ((closePair false (2*(Fintype.card G : ℤ)) 2)^[m] (cap (2*(Fintype.card G : ℤ)) 2))
      ((pairFamily (G := G) false)^[m] baseFamily L) := by
  induction m generalizing L with
  | zero => exact agrees_base (G := G) L size
  | succ m ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    apply (agrees_pair (G := G))
    intro a ha b hb different
    apply ih
    rw [afterPair_card L a b ha hb different, size]
    omega

theorem agrees_finish (L : Live) (size : L.card = 15) :
    AgreesOn (G := G) L (finish (2*(Fintype.card G : ℤ)) 2)
      (pairFamily (G := G) true ((pairFamily false)^[5] baseFamily) L) := by
  unfold finish
  apply (agrees_pair (G := G))
  intro a ha b hb different
  apply (agrees_iteratedPairs (G := G))
  rw [afterPair_card L a b ha hb different, size]

end MoharTerminal

namespace MoharTerminal

abbrev Other {W : Type*} (w : W) := {v : W // v ≠ w}

noncomputable def consChoice {W : Type*} {n : Nat} (w : W) (p : Fin n ↪ Other w) : Fin (n+1) ↪ W where
  toFun := Fin.cons w (fun i => (p i).val)
  inj' := by
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · intro; rfl
    · intro h; exact False.elim ((p j).property h.symm)
    · intro h; exact False.elim ((p i).property h)
    · intro h
      exact congrArg Fin.succ (p.injective (Subtype.ext h))

@[simp] theorem consChoice_zero {W : Type*} {n : Nat} (w : W) (p : Fin n ↪ Other w) :
    consChoice w p 0 = w := rfl

@[simp] theorem consChoice_succ {W : Type*} {n : Nat} (w : W) (p : Fin n ↪ Other w) (i : Fin n) :
    consChoice w p i.succ = (p i).val := by
  change (Fin.cons (α := fun _ => W) w (fun j => (p j).val) i.succ) = _
  rw [Fin.cons_succ]

noncomputable def tailChoice {W : Type*} {n : Nat} (p : Fin (n+1) ↪ W) : Fin n ↪ Other (p 0) where
  toFun i := ⟨p i.succ, fun h => Fin.succ_ne_zero i (p.injective h)⟩
  inj' i j h := Fin.succ_injective _ (p.injective (congrArg Subtype.val h))

noncomputable def firstChoice {W : Type*} (n : Nat) : (Fin (n+1) ↪ W) ≃ Σ w : W, Fin n ↪ Other w where
  toFun p := ⟨p 0, tailChoice p⟩
  invFun s := consChoice s.1 s.2
  left_inv p := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact consChoice_succ _ _ _
  right_inv := by
    rintro ⟨w, p⟩
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      ext i
      change consChoice w p i.succ = (p i).val
      exact consChoice_succ _ _ _

open scoped Classical in
theorem sum_firstChoice {W : Type*} [Fintype W] [DecidableEq W] {R : Type*} [AddCommMonoid R]
    (n : Nat) (f : (Fin (n+1) ↪ W) → R) :
    (∑ p, f p) = ∑ w : W, ∑ p : Fin n ↪ Other w, f (consChoice w p) := by
  rw [← Fintype.sum_sigma']
  exact ((firstChoice n).symm.sum_comp f).symm

end MoharTerminal

namespace MoharTerminal

open MoharBridge MoharInvariant
open scoped Classical

abbrev LiveWire (L : Live) := {w : Fin 14 // BoundaryEnd.wire w ∈ L}

noncomputable def availableWire (L : Live) (a : LiveWire L) :
    Other a ≃ LiveWire (L.erase (.wire a.val)) where
  toFun w := ⟨w.val.val, Finset.mem_erase.mpr ⟨by
    intro h
    exact w.property (Subtype.ext (BoundaryEnd.wire.inj h)), w.val.property⟩⟩
  invFun w := ⟨⟨w.val, (Finset.mem_erase.mp w.property).2⟩, by
    intro eq
    exact (Finset.mem_erase.mp w.property).1 (congrArg (fun x : LiveWire L => BoundaryEnd.wire x.val) eq)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem wire_filter (L : Live) (f : BoundaryEnd → ℤ) :
    (∑ a ∈ L.filter (fun a => freshPack [a] = 1), f a) = ∑ w : LiveWire L, f (.wire w.val) := by
  classical
  let d := L.filter (fun a => freshPack [a] = 1)
  let select (w : LiveWire L) : ↥d := ⟨.wire w.val, mem_filter.mpr ⟨w.property, rfl⟩⟩
  have bij : Function.Bijective select := by
    constructor
    · intro w v eq
      exact Subtype.ext (BoundaryEnd.wire.inj (congrArg Subtype.val eq))
    · intro z
      obtain ⟨live, code⟩ := mem_filter.mp z.property
      cases view : z.val with
      | hub => exact False.elim ((by decide : freshPack [BoundaryEnd.hub] ≠ 1) (view ▸ code))
      | wire w => exact ⟨⟨w, view ▸ live⟩, Subtype.ext view.symm⟩
  let E := Equiv.ofBijective select bij
  change (∑ a ∈ d, f a) = _
  rw [← Finset.sum_coe_sort]
  exact (E.sum_comp (fun z => f z.val)).symm

theorem hub_filter (L : Live) (hasHub : BoundaryEnd.hub ∈ L) :
    L.filter (fun a => freshPack [a] = 16) = {BoundaryEnd.hub} := by
  ext e
  cases e <;> simp [hasHub, freshPack, pack]

theorem wire_remove (L : Live) (e : BoundaryEnd) :
    (L.filter (fun a => freshPack [a] = 1)).erase e =
      (L.erase e).filter (fun a => freshPack [a] = 1) := by
  ext a
  simp [and_assoc, and_left_comm]

noncomputable def afterWirePair (L : Live) (a : LiveWire L) (b : Other a) :
    Other b ≃ LiveWire (afterPair L (.wire a.val) (.wire b.val.val)) :=
  ((availableWire L a).subtypeEquiv (fun w => by
    change w ≠ b ↔ availableWire L a w ≠ availableWire L a b
    exact not_congr (availableWire L a).injective.eq_iff.symm)).trans
    (availableWire _ (availableWire L a b))

noncomputable def choosePair (L : Live) (a : LiveWire L) (b : Other a) {n : Nat}
    (p : Fin n ↪ LiveWire (afterPair L (.wire a.val) (.wire b.val.val))) :
    Fin (n+2) ↪ LiveWire L :=
  consChoice a (consChoice b (p.trans (afterWirePair L a b).symm.toEmbedding))

theorem sum_choosePair (L : Live) (n : Nat) (f : (Fin (n+2) ↪ LiveWire L) → ℤ) :
    (∑ p, f p) = ∑ a : LiveWire L, ∑ b : Other a,
      ∑ p : Fin n ↪ LiveWire (afterPair L (.wire a.val) (.wire b.val.val)), f (choosePair L a b p) := by
  rw [sum_firstChoice]
  apply sum_congr rfl
  intro a _
  rw [sum_firstChoice]
  apply sum_congr rfl
  intro b _
  let E := Equiv.embeddingCongr (Equiv.refl (Fin n)) (afterWirePair L a b).symm
  exact (E.sum_comp (fun p => f (consChoice a (consChoice b p)))).symm

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

noncomputable def wireTests (w : Fin 14 → G) : (n : Nat) → (Fin (2*n) → Fin 14) → Prop
  | 0, _ => True
  | n+1, p => w (p 0) + w (p 1) = 0 ∧ wireTests w n (fun i => p i.succ.succ)

theorem wireTests_ext (w v : Fin 14 → G) (n : Nat) (p : Fin (2*n) → Fin 14)
    (same : ∀ i, w (p i) = v (p i)) : wireTests w n p ↔ wireTests v n p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [wireTests]
    rw [same 0, same 1, ih _ (fun i => same i.succ.succ)]

theorem sum_trim (L : Live) (a b : BoundaryEnd) (ne : a ≠ b) (x : Assignment G L)
    (opp : opposite x.val a b) :
    (∑ e, pairValues x.val a b 0 e) = ∑ e, x.val e := by
  classical
  let uncut := (univ : Finset BoundaryEnd).erase a
  let rest := uncut.erase b
  have hA : a ∈ (univ : Finset BoundaryEnd) := mem_univ _
  have hB : b ∈ uncut := Finset.mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  have splitTotal (f : BoundaryEnd → G) :
      (∑ e ∈ rest, f e) + f b + f a = ∑ e, f e :=
    (congrArg (· + f a) (Finset.sum_erase_add uncut f hB)).trans (Finset.sum_erase_add univ f hA)
  have trimOff : (∑ e ∈ rest, pairValues x.val a b 0 e) = ∑ e ∈ rest, x.val e := by
    apply sum_congr rfl
    intro e he
    have h₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
    have h₂ := (Finset.mem_erase.mp he).1
    simp [pairValues, h₁, h₂]
  calc
    _ = (∑ e ∈ rest, pairValues x.val a b 0 e) +
        pairValues x.val a b 0 b + pairValues x.val a b 0 a := (splitTotal _).symm
    _ = (∑ e ∈ rest, x.val e) + x.val b + x.val a := by
      rw [trimOff]
      simp only [pairValues, if_pos rfl, if_neg ne.symm, neg_zero, add_zero, opp.2]
      abel
    _ = _ := splitTotal _

private noncomputable def wireLaw (L : Live) (x : Assignment G L) (n : Nat) (p : Fin (2*n) ↪ LiveWire L) : Prop :=
  (∑ e, x.val e) = 0 ∧ wireTests (fun w => x.val (.wire w)) n (fun j => (p j).val)

private theorem flag_iff {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) : flag P = flag Q := by
  by_cases hp : P
  · simp only [flag, if_pos hp, if_pos (h.mp hp)]
  · simp only [flag, if_neg hp, if_neg (fun hq => hp (h.mpr hq))]

private theorem choosePair_wire (L : Live) (a : LiveWire L) (b : Other a) (n : Nat)
    (p : Fin n ↪ LiveWire (afterPair L (.wire a.val) (.wire b.val.val))) (i : Fin n) :
    (choosePair L a b p i.succ.succ).val = (p i).val := by
  simp only [choosePair, consChoice_succ, Embedding.trans_apply, Equiv.toEmbedding_apply]
  let E := afterWirePair L a b
  have h := congrArg Subtype.val (E.apply_symm_apply (p i))
  exact h

private theorem pairAt_count (n : Nat) (K : Family G) (c : ℤ)
    (L : Live) (x : Assignment G L) (a b : BoundaryEnd)
    (ha : a ∈ L) (hb : b ∈ L) (ne : a ≠ b)
    (P : (Fin (2*n) ↪ LiveWire (afterPair L a b)) → Prop) [DecidablePred P]
    (law : ∀ p, P p ↔ (∑ e, x.val e) = 0 ∧ x.val a + x.val b = 0 ∧
      wireTests (fun w => x.val (.wire w)) n (fun i => (p i).val))
    (tailCount : ∀ y, K (afterPair L a b) y = c *
      ∑ p : Fin (2*n) ↪ LiveWire (afterPair L a b), flag (wireLaw _ y n p)) :
    pairAt K L x a b = c * ∑ p, flag (P p) := by
  by_cases h : opposite x.val a b
  · rw [pairAt, dif_pos ⟨ha, hb, ne, h⟩, tailCount]
    apply congrArg (c * ·)
    apply sum_congr rfl
    intro p _
    let y := ((oppositeEquiv L a b ne ha hb).symm ⟨x, h⟩).1
    have tests : wireTests (fun w => y.val (.wire w)) n (fun i => (p i).val) ↔
        wireTests (fun w => x.val (.wire w)) n (fun i => (p i).val) := by
      apply wireTests_ext
      intro i
      have mem := (afterPair_mem L a b (.wire (p i).val)).mp (p i).property
      change pairValues x.val a b 0 (.wire (p i).val) = _
      simp [pairValues, mem.1, mem.2.1]
    have total : (∑ e, y.val e) = ∑ e, x.val e := sum_trim L a b ne x h
    apply flag_iff
    change ((∑ e, y.val e) = 0 ∧ wireTests (fun w => y.val (.wire w)) n (fun i => (p i).val)) ↔ P p
    simp only [total, tests, law, h.2, add_neg_cancel, true_and]
  · rw [pairAt, dif_neg (fun hp => h hp.2.2.2)]
    have hz : x.val a + x.val b ≠ 0 := fun eq =>
      h ⟨(x.property a).mpr ha, eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans eq)⟩
    have none : ∀ p, ¬ P p := fun p ok => hz ((law p).mp ok).2.1
    simp [flag, none]


set_option maxHeartbeats 800000 in
theorem iterated_wireFamily (n : Nat) (L : Live) (x : Assignment G L) :
    ((pairFamily false)^[n] baseFamily) L x =
      ((2*(Fintype.card G : ℤ))^3 * 2^(n+3)) *
        ∑ p : Fin (2*n) ↪ LiveWire L, flag (wireLaw L x n p) := by
  classical
  induction n generalizing L with
  | zero =>
    letI : IsEmpty (Fin (2*0)) := ⟨fun i => Fin.elim0 i⟩
    letI : Unique (Fin (2*0) ↪ LiveWire L) :=
      ⟨⟨Embedding.ofIsEmpty⟩, fun _ => Embedding.ext (fun i => isEmptyElim i)⟩
    rw [Fintype.sum_unique]
    simp [baseFamily, wireLaw, wireTests]
  | succ n ih =>
    let K := (pairFamily (G := G) false)^[n] baseFamily
    let c := (2*(Fintype.card G : ℤ))^3 * 2^(n+3)
    rw [iterate_succ_apply']
    simp only [pairFamily, Bool.false_eq_true, if_false]
    simp_rw [wire_remove, wire_filter]
    change 2 * (∑ a : LiveWire L, ∑ b : LiveWire (L.erase (.wire a.val)),
      pairAt K L x (.wire a.val) (.wire b.val)) = _
    have expand (a : LiveWire L) :
        (∑ b : LiveWire (L.erase (.wire a.val)), pairAt K L x (.wire a.val) (.wire b.val)) =
          ∑ b : Other a, pairAt K L x (.wire a.val) (.wire b.val.val) :=
      ((availableWire L a).sum_comp (fun b => pairAt K L x (.wire a.val) (.wire b.val))).symm
    simp only [expand]
    erw [sum_choosePair L (2*n) (fun p => flag (wireLaw L x (n+1) p))]
    have each (a : LiveWire L) (b : Other a) :
        pairAt K L x (.wire a.val) (.wire b.val.val) =
          c * ∑ p : Fin (2*n) ↪ LiveWire (afterPair L (.wire a.val) (.wire b.val.val)),
            flag (wireLaw L x (n+1) (choosePair L a b p)) := by
      let A := BoundaryEnd.wire a.val
      let B := BoundaryEnd.wire b.val.val
      have ne : A ≠ B := fun h => b.property (Subtype.ext (BoundaryEnd.wire.inj h.symm))
      have ha : A ∈ L := a.property
      have hb : B ∈ L := b.val.property
      have first (p : Fin (2*n) ↪ LiveWire (afterPair L A B)) :
          wireLaw L x (n+1) (choosePair L a b p) ↔
            (∑ e, x.val e) = 0 ∧ x.val A + x.val B = 0 ∧
              wireTests (fun w => x.val (.wire w)) n (fun j => (p j).val) := by
        simp only [wireLaw, wireTests, choosePair, consChoice_zero, consChoice_succ]
        have tail (i : Fin (2*n)) : (((choosePair L a b p) i.succ.succ).val) = (p i).val :=
          choosePair_wire L a b _ p i
        exact and_congr_right fun _ => and_congr_right fun _ =>
          wireTests_ext _ _ _ _ (fun i => congrArg (fun w => x.val (.wire w)) (tail i))
      exact pairAt_count n K c L x A B ha hb ne _ first (ih _)
    simp_rw [each, ← mul_sum]
    rw [show n+1+3 = (n+3)+1 by omega, pow_succ]
    change 2 * (c * _) = _
    ring

noncomputable def afterHubPair (L : Live) (a : LiveWire L) :
    Other a ≃ LiveWire (afterPair L .hub (.wire a.val)) where
  toFun w := ⟨w.val.val, (afterPair_mem ..).mpr ⟨fun h => w.property (Subtype.ext (BoundaryEnd.wire.inj h)),
    by simp, w.val.property⟩⟩
  invFun w := ⟨⟨w.val, ((afterPair_mem ..).mp w.property).2.2⟩, fun h =>
    ((afterPair_mem ..).mp w.property).1 (congrArg (fun t : LiveWire L => BoundaryEnd.wire t.val) h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def chooseHub (L : Live) (a : LiveWire L) {n : Nat}
    (p : Fin n ↪ LiveWire (afterPair L .hub (.wire a.val))) : Fin (n+1) ↪ LiveWire L :=
  consChoice a (p.trans (afterHubPair L a).symm.toEmbedding)

theorem sum_chooseHub (L : Live) (n : Nat) (f : (Fin (n+1) ↪ LiveWire L) → ℤ) :
    (∑ p, f p) = ∑ a : LiveWire L,
      ∑ p : Fin n ↪ LiveWire (afterPair L .hub (.wire a.val)), f (chooseHub L a p) := by
  rw [sum_firstChoice]
  apply sum_congr rfl
  intro a _
  let E := Equiv.embeddingCongr (Equiv.refl (Fin n)) (afterHubPair L a).symm
  exact (E.sum_comp (fun p => f (consChoice a p))).symm

noncomputable def hubLaw (L : Live) (x : Assignment G L) (n : Nat) (p : Fin (2*n+1) ↪ LiveWire L) : Prop :=
  (∑ e, x.val e) = 0 ∧ x.val .hub + x.val (.wire (p 0).val) = 0 ∧
    wireTests (fun w => x.val (.wire w)) n (fun i => (p i.succ).val)

private theorem chooseHub_law (n : Nat) (L : Live) (x : Assignment G L) (a : LiveWire L)
    (p : Fin (2*n) ↪ LiveWire (afterPair L .hub (.wire a.val))) :
    hubLaw L x n (chooseHub L a p) ↔
      (∑ e, x.val e) = 0 ∧ x.val .hub + x.val (.wire a.val) = 0 ∧
        wireTests (fun w => x.val (.wire w)) n (fun i => (p i).val) := by
  simp only [hubLaw, chooseHub, consChoice_zero, consChoice_succ, Embedding.trans_apply, Equiv.toEmbedding_apply]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  exact wireTests_ext _ _ _ _ (fun i => rfl)

set_option maxHeartbeats 700000 in
theorem hub_wireFamily (n : Nat) (L : Live) (hasHub : BoundaryEnd.hub ∈ L) (x : Assignment G L) :
    pairFamily true ((pairFamily false)^[n] baseFamily) L x =
      ((2*(Fintype.card G : ℤ))^3 * 2^(n+4)) *
        ∑ p : Fin (2*n+1) ↪ LiveWire L, flag (hubLaw L x n p) := by
  classical
  let K := (pairFamily (G := G) false)^[n] baseFamily
  let c := (2*(Fintype.card G : ℤ))^3 * 2^(n+3)
  have keep : (L.filter (fun a => freshPack [a] = 1)).erase .hub = L.filter (fun a => freshPack [a] = 1) :=
    Finset.erase_eq_of_notMem (fun h => (by decide : freshPack [BoundaryEnd.hub] ≠ 1) (mem_filter.mp h).2)
  simp only [pairFamily, if_true, hub_filter L hasHub, Finset.sum_singleton, keep, wire_filter]
  change 2 * (∑ a : LiveWire L, pairAt K L x .hub (.wire a.val)) = _
  rw [sum_chooseHub L (2*n)]
  have each (a : LiveWire L) :
      pairAt K L x .hub (.wire a.val) =
        c * ∑ p : Fin (2*n) ↪ LiveWire (afterPair L .hub (.wire a.val)),
          flag (hubLaw L x n (chooseHub L a p)) := by
    exact pairAt_count n K c L x .hub (.wire a.val) hasHub a.property (by simp) _
      (chooseHub_law n L x a) (iterated_wireFamily n _)
  simp_rw [each, ← mul_sum]
  rw [show n+4 = (n+3)+1 by omega, pow_succ]
  change 2 * (c * _) = _
  ring

end MoharTerminal

namespace MoharTerminal

open MoharBridge MoharInvariant MoharTrace
open scoped Classical

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

noncomputable def allWires : LiveWire univ ≃ Wire :=
  ⟨Subtype.val, fun w => ⟨w,mem_univ _⟩, fun _ => rfl, fun _ => rfl⟩

private theorem wireTests_sum (w : Wire → G) (n : Nat) (p : Fin (2*n) → Wire)
    (valid : wireTests w n p) : (∑ i, w (p i)) = 0 := by
  induction n with
  | zero => exact Fin.sum_univ_zero _
  | succ n ih =>
    simp only [wireTests] at valid
    have first := Fin.sum_univ_succ (fun i : Fin ((2*n+1)+1) => w (p i))
    have second := Fin.sum_univ_succ (fun i : Fin (2*n+1) => w (p i.succ))
    refine first.trans ((congrArg (w (p 0) + ·) second).trans ?_)
    rw [ih _ valid.2, add_zero]
    exact valid.1

theorem hubLaw_partial (x : Assignment G univ) (p : Fin 11 ↪ LiveWire univ) :
    hubLaw univ x 5 p ↔
      PartialFarLaw (p.trans allWires.toEmbedding) (x.val .hub) (fun w => x.val (.wire w)) := by
  let w := fun j : Wire => x.val (.wire j)
  let a := p.trans allWires.toEmbedding
  let h := x.val .hub
  let ok := wireTests w 5 (fun i => a i.succ)
  have matchPairs : ok ↔
      ∀ j : Fin 5, w (a ⟨1+2*j.val, by have := j.isLt; omega⟩) +
        w (a ⟨2+2*j.val, by have := j.isLt; omega⟩) = 0 := by
    dsimp only [ok]
    simp only [wireTests]
    constructor
    · rintro ⟨h0,h1,h2,h3,h4,_⟩ j
      fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4
    · intro pairs
      exact ⟨pairs 0, pairs 1, pairs 2, pairs 3, pairs 4, trivial⟩
  have total : (∑ e, x.val e) = h + ∑ j, w j := by
    rw [← boundaryNames.sum_comp x.val, Fintype.sum_option]
    rfl
  have used (pairs : ok) : (∑ j, w (a j)) = w (a 0) := by
    rw [Fin.sum_univ_succ, wireTests_sum w 5 (fun j => a j.succ) pairs, add_zero]
  change ((∑ e, x.val e) = 0 ∧ h + w (a 0) = 0 ∧ ok) ↔ PartialFarLaw a h w
  rw [total]
  constructor
  · rintro ⟨H, hub, pairs⟩
    refine ⟨hub, matchPairs.mp pairs, ?_⟩
    rw [used pairs]
    have hh := eq_neg_iff_add_eq_zero.mpr hub
    rw [hh, neg_add_eq_sub] at H
    exact H
  · rintro ⟨hub, pairs, residual⟩
    have hk := matchPairs.mpr pairs
    refine ⟨?_,hub,hk⟩
    rw [used hk] at residual
    rw [eq_neg_iff_add_eq_zero.mpr hub, neg_add_eq_sub]
    exact residual

private noncomputable def rootValues : Assignment G univ ≃
    {y : G × (Wire → G) // y.1 ≠ 0 ∧ ∀ j, y.2 j ≠ 0} where
  toFun x := ⟨(x.val .hub, fun w => x.val (.wire w)),
    ⟨(x.property _).mpr (mem_univ _), fun _ => (x.property _).mpr (mem_univ _)⟩⟩
  invFun y := ⟨endValues y.val.1 y.val.2, fun e => by
    cases e with
    | hub => simp [endValues, y.property.1]
    | wire w => simp [endValues, y.property.2 w]⟩
  left_inv x := by apply Subtype.ext; funext e; cases e <;> rfl
  right_inv _ := rfl

theorem sum_hubLaw (bs : Blocks) (p : Fin 11 ↪ LiveWire univ) :
    (∑ x : Assignment G univ, indicator bs x.val * flag (hubLaw univ x 5 p)) =
      closePartial (p.trans allWires.toEmbedding) (indicator (G := G) bs) := by
  classical
  let a := p.trans allWires.toEmbedding
  let F (y : G × (Wire → G)) :=
    if PartialFarLaw a y.1 y.2 then indicator bs (endValues y.1 y.2) else 0
  let Q (y : G × (Wire → G)) : Prop := y.1 ≠ 0 ∧ ∀ j, y.2 j ≠ 0
  have aligned (x : Assignment G univ) :
      indicator bs x.val * flag (hubLaw univ x 5 p) = F (rootValues x).val := by
    have eq : endValues (x.val .hub) (fun w => x.val (.wire w)) = x.val := by
      funext e
      cases e <;> rfl
    change indicator bs x.val * flag (hubLaw univ x 5 p) =
      if PartialFarLaw a (x.val .hub) (fun w => x.val (.wire w))
      then indicator bs (endValues (x.val .hub) (fun w => x.val (.wire w))) else 0
    rw [eq]
    by_cases ok : hubLaw univ x 5 p
    · simp [flag, ok, (hubLaw_partial x p).mp ok, a]
    · have fail : ¬ PartialFarLaw a (x.val .hub) (fun w => x.val (.wire w)) :=
        fun yes => ok ((hubLaw_partial x p).mpr yes)
      simp [flag,ok,fail]
  simp_rw [aligned]
  rw [Equiv.sum_comp (rootValues (G := G)) (fun y => F y.val)]
  have subset := Finset.sum_subtype (p := Q) (F := inferInstance)
    ((univ : Finset (G × (Wire → G))).filter Q) (fun y => by simp) F
  rw [← subset, sum_filter, closePartial]
  let term (y : G × (Wire → G)) :=
    if y.1 ≠ 0 ∧ (∀ j, y.2 j ≠ 0) ∧ PartialFarLaw a y.1 y.2
      then indicator bs (endValues y.1 y.2) else 0
  change (∑ y, if Q y then F y else 0) = ∑ h : G, ∑ w : Wire → G, term (h,w)
  rw [← sum_prod_type term]
  apply sum_congr rfl
  intro y _
  rcases y with ⟨h,w⟩
  by_cases H : h ≠ 0
  · by_cases W : ∀ j, w j ≠ 0 <;> simp [Q,F,H,W,term]
  · simp [Q,F,H,term]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
theorem terminalAgreement : TerminalAgreement G := by
  classical
  intro S full fresh
  let L : Live := univ
  have nd : S.blocks.flatten.Nodup := full.1.nodup_iff.mpr (by decide : initialBlocks.flatten.Nodup)
  have cover : S.blocks.flatten.toFinset = L :=
    (List.toFinset_eq_of_perm _ _ full.1).trans (by decide)
  have size : L.card = 15 := by decide
  have packed : S.packed = (Boundary.mk (fun _ => false) S.blocks).packed := by
    cases S
    cases fresh
    rfl
  rw [packed, agrees_finish (G := G) L size S.blocks nd cover full.2]
  simp_rw [hub_wireFamily 5 L (show BoundaryEnd.hub ∈ L from mem_univ _)]
  let c := (2*(Fintype.card G : ℤ))^3 * 2^9
  have factoring :
      (∑ x : Assignment G L, indicator S.blocks x.val *
        (c * ∑ p : Fin 11 ↪ LiveWire L, flag (hubLaw L x 5 p))) =
      c * ∑ p : Fin 11 ↪ LiveWire L, ∑ x : Assignment G L,
        indicator S.blocks x.val * flag (hubLaw L x 5 p) := by
    calc
      _ = c * ∑ x : Assignment G L, ∑ p : Fin 11 ↪ LiveWire L,
          indicator S.blocks x.val * flag (hubLaw L x 5 p) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro x _
        rw [← mul_sum]
        ring
      _ = _ := congrArg (c * ·) sum_comm
  change (∑ _, _ * (c * ∑ _, _)) = _
  rw [factoring]
  have replace : (∑ p : Fin 11 ↪ LiveWire L, ∑ x : Assignment G L,
      indicator S.blocks x.val * flag (hubLaw L x 5 p)) =
    ∑ p : Fin 11 ↪ LiveWire L, closePartial (p.trans allWires.toEmbedding) (indicator (G := G) S.blocks) :=
    sum_congr rfl (fun p _ => sum_hubLaw (G := G) S.blocks p)
  rw [replace]
  let E := Equiv.embeddingCongr (Equiv.refl (Fin 11)) allWires
  rw [show (∑ p : Fin 11 ↪ LiveWire L, closePartial (p.trans allWires.toEmbedding) (indicator S.blocks)) =
      ∑ p : Fin 11 ↪ Wire, closePartial p (indicator S.blocks) from
      E.sum_comp (fun p => closePartial p (indicator S.blocks))]
  simp only [seedTest, Test.times_apply, Test.total_apply, partialTest, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, c]

end MoharTerminal

namespace SwitchGraph.Witness

theorem integer_transfer : IntegerTransferAgreement :=
  integer_transfer_of_terminal (fun _ => MoharTerminal.terminalAgreement)

theorem coefficient_transfer :
    leading * (11^3 * 2^681) = 6 * ((MoharBridge.raw 11 2 48 : ℤ) : ℝ) :=
  scaled_leading_of_integer_transfer integer_transfer

end SwitchGraph.Witness

namespace SwitchGraph.Witness

private theorem linkEnds_shared (l : L) : linkEnds l = (SwitchGraph.start l, SwitchGraph.finish l) := by
  exact congrArg (fun j => (port (l.val/196) 0 j, port (l.val/196) 1 (l.val%14)))
    (show l.val/14%14 = l.val%196/14 by omega)

theorem coefficient_shared (A : Finset L) : SwitchResult.value A = coefficient A := by
  have ends : (SwitchResult.supportGraph A).ends = supportShape A := by
    funext e
    cases e with
    | inl f => rfl
    | inr l => exact (linkEnds_shared l.val).symm
  change OMA.S_opg_half_integral_flow_polynomial_values.flowPoly
    (LeafFlow.unordered _) _ = _
  rw [LeafFlow.value_eq]
  exact congrArg (fun pair => Mohar.flowPoly ⟨pair⟩ (11/2 : ℝ)) ends

theorem leading_shared : SwitchResult.leadingSum = leading :=
  Finset.sum_congr rfl (fun A _ => coefficient_shared A)

end SwitchGraph.Witness

namespace SwitchResult
open SwitchGraph.Witness

theorem small_zero (A : Finset L) (small : A.card < 686) : value A = 0 := by
  have miss : ∃ i : LeftIndex, i ∉ A.image leftIndex := by
    by_contra! covers
    have all := Finset.eq_univ_of_forall covers
    have bound := Finset.card_image_le (s := A) (f := leftIndex)
    rw [all, Finset.card_univ, Fintype.card_fin] at bound
    omega
  have h := congrArg (Rat.castHom ℝ) (supportValueZero A miss (11/2))
  rw [coefficient_shared]
  simpa only [coefficient, SwitchGraph.map_flowPoly, map_zero,
    show (Rat.castHom ℝ) (11/2 : ℚ) = (11/2 : ℝ) by norm_num] using h

end SwitchResult
namespace SwitchResult
open OMA.S_opg_half_integral_flow_polynomial_values SwitchGraph
theorem physical_negative (h : leadingSum < -1) :
    flowPoly ends (11/2) < 0 := by
  rw [SwitchExpansion.normalized]
  apply mul_neg_of_pos_of_neg (pow_pos (by norm_num) _)
  exact SwitchBound.supportSign (Fintype.card_fin 9604) 686 value absoluteBound small_zero h

theorem from_leading (h : leadingSum < -1) :
    ¬ (type_of% @OMA.S_opg_half_integral_flow_polynomial_values.main) := by
  intro positive
  exact (not_lt_of_ge (physical_negative h).le)
    (positive Vertex Edge ends eligible.1 eligible.2.1 eligible.2.2)

end SwitchResult

end

section
theorem OMA.disproof_of_raw_eq_recur
    (raw_eq_recur : (MoharBridge.raw 11 2 48 : Int) = CompPlain.recur 48 12935430914) :
    ¬ (type_of% @OMA.S_opg_half_integral_flow_polynomial_values.main) := by
  apply SwitchResult.from_leading
  rw [SwitchGraph.Witness.leading_shared]
  apply CompScale.negative_of_scale
  rw [mul_comm, SwitchGraph.Witness.coefficient_transfer, raw_eq_recur, CompPlain.scalar_endpoint]

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_opg_half_integral_flow_polynomial_values.main) := by
  exact OMA.disproof_of_raw_eq_recur Procedural.raw_recur
