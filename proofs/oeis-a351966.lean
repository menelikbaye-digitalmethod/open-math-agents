import OMAStatements.S_oeis_a351966
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Int.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-! # Lattice coordinates for the XXOXX tiling

The eight bounding rays split the period lattice into half-open sectors.
Two sectors have determinant three and each has three fundamental
representatives. Every nonzero lattice point therefore has a unique
description by one of twelve representatives and two nonnegative
translation counts.
-/

namespace Conjectures.XXOXX

abbrev Point := ℤ × ℤ
inductive Ray where
  | east | eastNorth | northEast | north | west | westSouth | southWest | south
  deriving DecidableEq, Repr

def Ray.vec : Ray → Point
  | .east => (1,0)
  | .eastNorth => (4,1)
  | .northEast => (1,1)
  | .north => (0,1)
  | .west => (-1,0)
  | .westSouth => (-4,-1)
  | .southWest => (-1,-1)
  | .south => (0,-1)

def Ray.cost : Ray → ℕ
  | .east => 1
  | .eastNorth => 4
  | .northEast => 2
  | .north => 2
  | .west => 1
  | .westSouth => 4
  | .southWest => 2
  | .south => 2

inductive Face where
  | east | rise2 | rise3 | rise4 | northEast | north | west | fall4 | fall3 | fall2 | southWest | south
  deriving DecidableEq, Repr

def Face.base : Face → Point
  | .east => (1,0)
  | .rise2 => (2,1)
  | .rise3 => (3,1)
  | .rise4 => (4,1)
  | .northEast => (1,1)
  | .north => (0,1)
  | .west => (-1,0)
  | .fall4 => (-4,-1)
  | .fall3 => (-3,-1)
  | .fall2 => (-2,-1)
  | .southWest => (-1,-1)
  | .south => (0,-1)

def Face.first : Face → Ray
  | .east => .east
  | .rise2 => .eastNorth
  | .rise3 => .eastNorth
  | .rise4 => .eastNorth
  | .northEast => .northEast
  | .north => .north
  | .west => .west
  | .fall4 => .westSouth
  | .fall3 => .westSouth
  | .fall2 => .westSouth
  | .southWest => .southWest
  | .south => .south

def Face.second : Face → Ray
  | .east => .eastNorth
  | .rise2 => .northEast
  | .rise3 => .northEast
  | .rise4 => .northEast
  | .northEast => .north
  | .north => .west
  | .west => .westSouth
  | .fall4 => .southWest
  | .fall3 => .southWest
  | .fall2 => .southWest
  | .southWest => .south
  | .south => .east

inductive Coord where
  | center
  | face (f : Face) (i j : ℕ)
  deriving DecidableEq, Repr

def advance (z : Point) (r : Ray) (i : ℕ) : Point :=
  (z.1 + r.vec.1*i, z.2 + r.vec.2*i)

def point : Coord → Point
  | .center => (0,0)
  | .face f i j => advance (advance f.base f.first i) f.second j

def decode (z : Point) : Coord :=
  let x := z.1
  let y := z.2
  if 0 ≤ y ∧ 4*y < x then .face .east (x-4*y-1).toNat y.toNat
  else if y < x ∧ x ≤ 4*y then
    .face (if (x-y)%3=1 then .rise2 else if (x-y)%3=2 then .rise3 else .rise4)
      ((x-y-1)/3).toNat ((4*y-x)/3).toNat
  else if 0 < x ∧ x ≤ y then .face .northEast (x-1).toNat (y-x).toNat
  else if x ≤ 0 ∧ 0 < y then .face .north (y-1).toNat (-x).toNat
  else if y ≤ 0 ∧ x < 4*y then .face .west (4*y-x-1).toNat (-y).toNat
  else if x < y ∧ 4*y ≤ x then
    .face (if (y-x)%3=1 then .fall2 else if (y-x)%3=2 then .fall3 else .fall4)
      ((y-x-1)/3).toNat ((x-4*y)/3).toNat
  else if x < 0 ∧ y ≤ x then .face .southWest (-x-1).toNat (x-y).toNat
  else if 0 ≤ x ∧ y < 0 then .face .south (-y-1).toNat x.toNat
  else .center

theorem point_decode (z : Point) : point (decode z)=z := by
  obtain ⟨x,y⟩ := z
  unfold decode
  dsimp only
  split_ifs <;> apply Prod.ext <;> simp only [point,advance,Face.base,Face.first,Face.second,Ray.vec] <;> omega

theorem decode_point (w : Coord) : decode (point w)=w := by
  cases w with
  | center => decide
  | face f i j =>
    cases f <;> simp (disch := omega) only [if_pos,if_neg,point,advance,Face.base,Face.first,Face.second,Ray.vec,decode,
      zero_mul,one_mul,neg_one_mul,zero_add,add_zero] <;>
      congr 1 <;> omega

def coordEquiv : Coord ≃ Point :=
  ⟨point,decode,decode_point,point_decode⟩

end Conjectures.XXOXX

/-! # Physical tiles and their edge neighbours

In Sigrist's coordinates the two period vectors are (4,−1) and (0,6).
The four horizontal and two vertical tiles in a period each contain four
unit squares. Adjacency means edge contact between squares in distinct
tiles. The finite move table below is checked against that definition.
-/

namespace Conjectures.XXOXX

abbrev Kind := Fin 6
abbrev Vertex := Kind × Point
abbrev Edge := Kind × Fin 3 × Fin 3

def cell : Kind → Fin 4 → Point := ![
  ![(0,0),(1,0),(3,0),(4,0)],
  ![(-1,2),(0,2),(2,2),(3,2)],
  ![(0,3),(1,3),(3,3),(4,3)],
  ![(-1,5),(0,5),(2,5),(3,5)],
  ![(1,1),(1,2),(1,4),(1,5)],
  ![(2,0),(2,1),(2,3),(2,4)]]

def physical (v : Vertex) (i : Fin 4) : Point :=
  let a := cell v.1 i
  (a.1+4*v.2.1,a.2-v.2.1+6*v.2.2)

def touch (p q : Point) : Prop :=
  ((p.1+1=q.1 ∨ q.1+1=p.1) ∧ p.2=q.2) ∨
  (p.1=q.1 ∧ (p.2+1=q.2 ∨ q.2+1=p.2))

instance (p q : Point) : Decidable (touch p q) := by unfold touch; infer_instance

def graph : SimpleGraph Vertex where
  Adj u v := u≠v ∧ ∃ i j : Fin 4, touch (physical u i) (physical v j)
  symm := by
    constructor
    rintro u v ⟨hn,i,j,h⟩
    exact ⟨hn.symm,j,i,by unfold touch at *; omega⟩
  loopless := by constructor; rintro u ⟨h,_⟩; exact h rfl

def origin (t : Kind) : Vertex := (t,(0,0))

def offset (i : Fin 3) : ℤ := (i.val:ℤ)-1

def moves : Kind → List Edge := ![
  [(0,0,1),(0,2,1),(1,2,1),(3,0,0),(3,1,0),(4,1,0),(4,1,1),(4,2,1),(5,1,1)],
  [(0,0,1),(1,0,1),(1,2,1),(2,1,1),(2,2,1),(4,1,1),(5,0,1),(5,1,1)],
  [(1,0,1),(1,1,1),(2,0,1),(2,2,1),(3,2,1),(4,1,1),(4,2,1),(5,1,1)],
  [(0,1,2),(0,2,2),(2,0,1),(3,0,1),(3,2,1),(4,1,1),(5,0,1),(5,1,1),(5,1,2)],
  [(0,0,1),(0,1,1),(0,1,2),(1,1,1),(2,0,1),(2,1,1),(3,1,1),(5,1,1)],
  [(0,1,1),(1,1,1),(1,2,1),(2,1,1),(3,1,0),(3,1,1),(3,2,1),(4,1,1)]]

def move (v : Vertex) (e : Edge) : Vertex :=
  (e.1,(v.2.1+offset e.2.1,v.2.2+offset e.2.2))

private theorem bounds : ∀ (t : Kind) (i : Fin 4), -1 ≤ (cell t i).1 ∧ (cell t i).1 ≤ 4 ∧
    0 ≤ (cell t i).2 ∧ (cell t i).2 ≤ 5 := by decide

theorem offset_bounds {v w : Vertex} (h : graph.Adj v w) :
    -1 ≤ w.2.1-v.2.1 ∧ w.2.1-v.2.1 ≤ 1 ∧ -1 ≤ w.2.2-v.2.2 ∧ w.2.2-v.2.2 ≤ 1 := by
  obtain ⟨_,i,j,h⟩ := h
  have hi:=bounds v.1 i
  have hj:=bounds w.1 j
  dsimp only [touch,physical] at h
  omega

private def contact (t s : Kind) (a b : Fin 3) : Prop :=
  (t ≠ s ∨ offset a ≠ 0 ∨ offset b ≠ 0) ∧
    ∃ i j : Fin 4, touch (cell t i) (physical (s,(offset a,offset b)) j)

private instance (t s : Kind) (a b : Fin 3) : Decidable (contact t s a b) := by
  unfold contact; infer_instance

private theorem listed : ∀ (t s : Kind) (a b : Fin 3),
    contact t s a b ↔ (s,a,b) ∈ moves t := by decide

theorem adj_move (v : Vertex) (e : Edge) : graph.Adj v (move v e) ↔ e∈moves v.1 := by
  obtain ⟨t,x,y⟩ := v
  obtain ⟨s,a,b⟩ := e
  rw [← listed]
  change ((t,x,y)≠move (t,x,y) (s,a,b) ∧ _) ↔ _
  unfold contact
  apply and_congr
  · simp [move,Prod.ext_iff]; tauto
  · apply exists_congr; intro i
    apply exists_congr; intro j
    dsimp only [move,touch,physical]
    omega

theorem adj_iff (v w : Vertex) :
    graph.Adj v w ↔ ∃ e∈moves v.1,move v e=w := by
  constructor
  · intro h
    obtain ⟨hx,hx',hy,hy'⟩:=offset_bounds h
    let a : Fin 3 := ⟨(w.2.1-v.2.1+1).toNat,by omega⟩
    let b : Fin 3 := ⟨(w.2.2-v.2.2+1).toNat,by omega⟩
    have eq : move v (w.1,a,b)=w := by
      apply Prod.ext
      · rfl
      · apply Prod.ext <;> dsimp [move,offset,a,b] <;> omega
    exact ⟨_,(adj_move v _).mp (eq.symm ▸ h),eq⟩
  · rintro ⟨e,he,rfl⟩
    exact (adj_move _ _).mpr he

end Conjectures.XXOXX

/-! # The tiling and its three base-tile classes

The 24 squares in a period have distinct residues modulo the lattice and
cover it. Period translations and the half-turn about (3/2,5/2) preserve
edge adjacency. The half-turn exchanges the two kinds of each colour.
-/

namespace Conjectures.XXOXX

def phase (p : Point) : Point := (p.1%4,(p.2+p.1/4)%6)

private theorem phase_physical (v : Vertex) (i : Fin 4) : phase (physical v i)=phase (cell v.1 i) := by
  apply Prod.ext <;> dsimp only [phase,physical] <;> omega

private theorem phase_unique : ∀ (t u : Kind) (i j : Fin 4),
    phase (cell t i)=phase (cell u j) → t=u ∧ i=j := by decide +kernel

private theorem phase_all : ∀ (x : Fin 4) (y : Fin 6), ∃ (t : Kind) (i : Fin 4),
    phase (cell t i)=((x.val:ℤ),(y.val:ℤ)) := by decide +kernel

theorem covers_once (p : Point) : ∃! z : Vertex × Fin 4, physical z.1 z.2=p := by
  obtain ⟨x,y⟩ := p
  let a : Fin 4 := ⟨(x%4).toNat,by omega⟩
  let b : Fin 6 := ⟨((y+x/4)%6).toNat,by omega⟩
  obtain ⟨t,i,hi⟩ := phase_all a b
  let u := (x-(cell t i).1)/4
  let v := (y-(cell t i).2+u)/6
  have hxy : physical (t,u,v) i=(x,y) := by
    simp only [phase,Prod.mk.injEq] at hi
    dsimp only [a,b] at hi
    apply Prod.ext <;> dsimp only [physical,u,v] <;> omega
  refine ⟨((t,u,v),i),hxy,?_⟩
  rintro ⟨⟨s,m,n⟩,j⟩ hj
  have eq : physical (s,m,n) j=physical (t,u,v) i := hj.trans hxy.symm
  have hph := congrArg phase eq
  rw [phase_physical,phase_physical] at hph
  obtain ⟨rfl,rfl⟩ := phase_unique _ _ _ _ hph
  simp only [physical,Prod.mk.injEq] at eq
  simp only [Prod.mk.injEq,true_and,and_true]
  omega

def mate : Kind → Kind := ![3,2,1,0,5,4]
theorem mate_mate : ∀ t : Kind, mate (mate t)=t := by decide

private theorem mate_cell : ∀ (t : Kind) (i : Fin 4),
    cell (mate t) i.rev=(3-(cell t i).1,5-(cell t i).2) := by decide

def flipV (v : Vertex) : Vertex := (mate v.1,(-v.2.1,-v.2.2))
theorem flip_flip (v : Vertex) : flipV (flipV v)=v := by simp [flipV,mate_mate]

theorem flip_physical (v : Vertex) (i : Fin 4) :
    physical (flipV v) i.rev=(3-(physical v i).1,5-(physical v i).2) := by
  simp only [physical,flipV,mate_cell]
  apply Prod.ext <;> dsimp <;> ring

theorem flip_adj {u v : Vertex} (h : graph.Adj u v) : graph.Adj (flipV u) (flipV v) := by
  obtain ⟨hn,i,j,h⟩ := h
  refine ⟨fun eq => hn (by simpa only [flip_flip] using congrArg flipV eq),i.rev,j.rev,?_⟩
  rw [flip_physical,flip_physical]
  dsimp only [touch] at *
  omega

def flipIso : SimpleGraph.Iso graph graph where
  toFun := flipV
  invFun := flipV
  left_inv := flip_flip
  right_inv := flip_flip
  map_rel_iff' := by
    intro v w
    change graph.Adj (flipV v) (flipV w) ↔ graph.Adj v w
    exact ⟨fun h => by simpa only [flip_flip] using flip_adj h,flip_adj⟩

def translate (z : Point) : Vertex ≃ Vertex where
  toFun v := (v.1,v.2+z)
  invFun v := (v.1,v.2-z)
  left_inv _ := by simp
  right_inv _ := by simp

theorem move_translate (z : Point) (v : Vertex) (e : Edge) :
    move (translate z v) e=translate z (move v e) := by
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> dsimp [move,translate] <;> ring

def translateIso (z : Point) : SimpleGraph.Iso graph graph where
  toEquiv := translate z
  map_rel_iff' := by
    intro v w
    rw [adj_iff,adj_iff]
    change (∃ e∈moves v.1, move (translate z v) e=translate z w) ↔ _
    simp_rw [move_translate,Equiv.apply_eq_iff_eq]

theorem iso_dist (e : SimpleGraph.Iso graph graph) (v w : Vertex) :
    graph.dist (e v) (e w)=graph.dist v w := by
  rw [SimpleGraph.dist_eq_sInf,SimpleGraph.dist_eq_sInf]
  congr 1
  ext n
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨(p.map e.symm.toHom).copy (e.symm_apply_apply v) (e.symm_apply_apply w),
      by simp only [SimpleGraph.Walk.length_copy,SimpleGraph.Walk.length_map]⟩
  · rintro ⟨p,rfl⟩
    exact ⟨p.map e.toHom,SimpleGraph.Walk.length_map ..⟩

end Conjectures.XXOXX

/-! # A distance candidate for the three tile orbits

The first two layers along either generator are exceptional. Beyond
them, translating along that generator increases the distance by its
cost. A five-bit digit records the value at a finite representative.
The metric proof checks these digits against every edge and supplies
a descending edge from every positive value.
-/

namespace Conjectures.XXOXX

abbrev Base := Fin 3

def baseKind : Base → Kind := ![3,5,1]

def Face.index : Face → ℕ
  | .east => 0
  | .rise2 => 1
  | .rise3 => 2
  | .rise4 => 3
  | .northEast => 4
  | .north => 5
  | .west => 6
  | .fall4 => 7
  | .fall3 => 8
  | .fall2 => 9
  | .southWest => 10
  | .south => 11

def central : Base → Kind → ℕ := ![
  ![2,2,2,0,1,1],
  ![1,1,1,1,1,0],
  ![2,0,1,2,1,1]]

/-- Nine five-bit digits, ordered by the two capped coordinates. -/
def digits : Base → Array ℕ := ![
  #[
    12340856759459,12339782984866,12339782984867,12338709210273,12339782984866,13473688955074,
    15816561203330,15816561203330,16951540948131,16951540948131,15816561203330,16951540948131,
    16951540948131,16951540948131,16951540948131,18086520692932,16951540948131,16952614722724,
    16952614722724,18086520692932,18086520692932,18086520692932,18086520692932,18087594467525,
    10141731755105,11276711499906,11277785274499,11276711499906,11276711499906,10142805529698,
    7908280601665,9043260346466,9043260346466,9043260346466,9043260346466,7908280601665,
    12338743847106,12338709211330,12338709210273,12338709210273,13473688955074,12338709210273,
    19221500437733,19221500437733,19221500437733,18086520692932,19221500437733,19221500437733,
    19221500437733,18086520692932,18086520692932,18086520692932,18086520692932,18086520692932,
    18086520692932,18086520692932,16951540948131,16951540948131,18086520692932,16951540948131,
    13546670989508,13546670989508,12411691244707,11276711499906,12411691244707,12411691244707,
    11313219836068,10179313865860,10213674652836,9043260346466,10178240091267,10178240091267],
  #[
    12339782984866,12338709210273,12338709210274,12338709210273,12338709243042,13473688955074,
    15816561203330,16951540948131,16951540949188,16951540948131,16951540948131,16951540948131,
    16951540948131,16951540948131,18086520692932,18086520692932,16951540948131,18086520692932,
    18086520692932,18086520692932,18086520692932,19221500437733,18086520692932,18087594467525,
    11276711499906,12411691244707,12411691244707,12411691244707,12411691244707,11276711499906,
    9043260346466,10178240091267,10178240091267,10178240091267,10178240091267,9043260346466,
    13473688955074,13473688955074,13473688955074,13473688955074,14608668699875,13473688955074,
    19221500437733,19221500437733,18087594467525,18087594467525,19222574212326,18087594467525,
    18086520692932,18086520692932,18086520692932,16952614722724,18087594467525,18086520692932,
    18086520692932,16951540948131,16951540948131,16951540948131,16952614722724,16951540948131,
    12411691244707,12411691244707,11276711499906,10142805529698,11277785274499,11276711499906,
    10178240091267,9044334121059,9078694908035,7908280601665,9043260346466,9043260346466],
  #[
    12339782984867,12338709210273,12338709210273,12338709211330,12338709210274,13473688955074,
    16951540948131,16951540949188,16951540949188,18086520692932,16951540949188,16951540948131,
    16951540948131,18086520692932,18086520693989,18086520692932,18086520692932,18086520692932,
    18086520692932,18086520692932,19221500437733,19221500437733,18086520692932,19221500437733,
    11277785274499,12411691244707,13546670989508,13546670989508,12411691244707,12411691244707,
    9043260346466,10179313865860,10179313865860,10179313865860,10178240091267,9044334121059,
    12338709210273,12338709210273,12339782984866,12339782984866,13473688955074,12338709210273,
    19221500437733,18086520692932,18086520692932,18086520692932,18087594467525,18086520692932,
    18086520692932,18086520692932,16951540948131,16951540948131,18086520692932,16951540948131,
    16951540948131,16951540949188,16951540948131,15816561203330,16951540948131,16951540948131,
    12411691244707,12411691244707,12411691244707,11276711499906,11276711499906,12411691244707,
    10213674652836,10179313865860,10213674652836,9043260346466,9078694908035,10178240091267]]

def seed (o : Base) (t : Kind) (f : Face) (i j : ℕ) : ℕ :=
  ((digits o).getD (6*f.index+t.val) 0 >>> (5*(3*i+j))) % 32

def potential (o : Base) (t : Kind) : Coord → ℕ
  | .center => central o t
  | .face f i j => seed o t f (min i 2) (min j 2) +
      (i-2)*f.first.cost + (j-2)*f.second.cost

def label (o : Base) (v : Vertex) : ℕ := potential o v.1 (decode v.2)

/-- A ray along which a chart is already in its affine region. -/
def Allows : Coord → Ray → Prop
  | .center,_ => False
  | .face f i j,r => (r=f.first ∧ 2 ≤ i) ∨ (r=f.second ∧ 2 ≤ j)

instance (q : Coord) (r : Ray) : Decidable (Allows q r) := by
  cases q <;> unfold Allows <;> infer_instance

def push (q : Coord) (r : Ray) (n : ℕ) : Coord :=
  match q with
  | .center => .center
  | .face f i j => if r=f.first then .face f (i+n) j else
      if r=f.second then .face f i (j+n) else q

theorem distinct_rays (f : Face) : f.first ≠ f.second := by cases f <;> decide

theorem push_zero (q : Coord) (r : Ray) : push q r 0=q := by
  cases q <;> simp [push]

theorem allows_push {q : Coord} {r : Ray} (h : Allows q r) (s : Ray) (n : ℕ) :
    Allows (push q s n) r := by
  cases q with
  | center => exact False.elim h
  | face f i j =>
    simp only [push]
    split_ifs <;> simp only [Allows] at * <;> rcases h with ⟨hr,hm⟩|⟨hr,hm⟩ <;> first | exact Or.inl ⟨hr,by omega⟩ | exact Or.inr ⟨hr,by omega⟩

theorem point_push (q : Coord) (r : Ray) (n : ℕ) (h : n=0 ∨ Allows q r) :
    point (push q r n)=advance (point q) r n := by
  rcases h with rfl|h
  · simp [push_zero,advance]
  cases q with
  | center => exact False.elim h
  | face f i j =>
    rcases h with ⟨rfl,_⟩|⟨rfl,_⟩
    · simp only [push,ite_true,point,advance,Nat.cast_add]
      apply Prod.ext <;> dsimp <;> ring
    · simp only [push,if_neg (distinct_rays f).symm,ite_true,point,advance,Nat.cast_add]
      apply Prod.ext <;> dsimp <;> ring

theorem potential_push (o : Base) (t : Kind) (q : Coord) (r : Ray) (n : ℕ)
    (h : n=0 ∨ Allows q r) :
    potential o t (push q r n)=potential o t q+n*r.cost := by
  rcases h with rfl|h
  · simp [push_zero]
  cases q with
  | center => exact False.elim h
  | face f i j =>
    rcases h with ⟨rfl,hi⟩|⟨rfl,hj⟩
    · simp only [push,ite_true,potential]
      rw [show min (i+n) 2=min i 2 by omega,show i+n-2=i-2+n by omega,add_mul]
      omega
    · simp only [push,if_neg (distinct_rays f).symm,ite_true,potential]
      rw [show min (j+n) 2=min j 2 by omega,show j+n-2=j-2+n by omega,add_mul]
      omega

end Conjectures.XXOXX

/-! # Translation of a whole edge neighbourhood

At index seven every neighbour already belongs to a chart permitting
the same ray. Each move changes both period coordinates by at most one.
Checking these boundary strips therefore covers all edges, including
those crossing between two sectors.
-/

namespace Conjectures.XXOXX

def shifted (p : Point) (a b : Fin 3) : Point := (p.1+offset a,p.2+offset b)

def chart (f : Face) (i j : ℕ) (a b : Fin 3) : Coord :=
  decode (shifted (point (.face f i j)) a b)

private def Strip (f : Face) : Prop :=
  ∀ (k : Fin 8) (a b : Fin 3),
    Allows (chart f 7 k.val a b) f.first ∧ Allows (chart f k.val 7 a b) f.second

private instance (f : Face) : Decidable (Strip f) := by unfold Strip; infer_instance

set_option maxHeartbeats 4000000 in
private theorem strips (f : Face) : Strip f := by cases f <;> decide +kernel

theorem extend_chart (o : Base) (t : Kind) (f : Face) (i j : ℕ) (a b : Fin 3) :
    potential o t (chart f i j a b) =
      potential o t (chart f (min i 7) (min j 7) a b) +
      (i-7)*f.first.cost+(j-7)*f.second.cost := by
  let q := chart f (min i 7) (min j 7) a b
  have h₁ : i-7=0 ∨ Allows q f.first := by
    by_cases h : i≤7
    · exact Or.inl (by omega)
    · right
      dsimp [q]
      rw [show min i 7=7 by omega]
      exact (strips f (⟨min j 7,by omega⟩ : Fin 8) a b).1
  have h₂ : j-7=0 ∨ Allows q f.second := by
    by_cases h : j≤7
    · exact Or.inl (by omega)
    · right
      dsimp [q]
      rw [show min j 7=7 by omega]
      exact (strips f (⟨min i 7,by omega⟩ : Fin 8) a b).2
  let q' := push q f.first (i-7)
  have h₂' : j-7=0 ∨ Allows q' f.second := h₂.imp_right (fun h => allows_push h _ _)
  have hp : point (push q' f.second (j-7))=shifted (point (.face f i j)) a b := by
    rw [point_push _ _ _ h₂',show point q'=advance (point q) f.first (i-7) from point_push _ _ _ h₁]
    dsimp only [q,chart]
    rw [point_decode]
    have hi : (i:ℤ)=(min i 7:ℕ)+(i-7:ℕ) := by omega
    have hj : (j:ℤ)=(min j 7:ℕ)+(j-7:ℕ) := by omega
    apply Prod.ext <;> dsimp only [advance,point,shifted] <;>
      first | linear_combination -f.first.vec.1*hi - f.second.vec.1*hj
            | linear_combination -f.first.vec.2*hi - f.second.vec.2*hj
  have hc : chart f i j a b=push q' f.second (j-7) := by
    unfold chart
    rw [← hp,decode_point]
  rw [hc,potential_push _ _ _ _ _ h₂']
  dsimp only [q']
  rw [potential_push _ _ _ _ _ h₁]

end Conjectures.XXOXX

/-! # Shortest paths in the XXOXX tile graph

Every edge changes the proposed distance by at most one. Every tile
other than the source has an edge decreasing the label by one. Finite
checks supply both facts on bounded representatives. Translation of
the entire neighbourhood extends them to the infinite graph.
-/

namespace Conjectures.XXOXX

def testMetric (o : Base) (t : Kind) (w : Coord) : Bool :=
  let k := potential o t w
  let ns := (moves t).map fun e => potential o e.1 (decode (shifted (point w) e.2.1 e.2.2))
  ns.all (fun m => decide (k ≤ m+1)) &&
    (decide (t=baseKind o ∧ w=.center) || ns.any (fun m => decide (m+1=k)))

theorem centers : ∀ (o : Base) (t : Kind), testMetric o t .center=true := by decide +kernel

end Conjectures.XXOXX

namespace Conjectures.XXOXX

theorem check_1_east_0 : ∀ (i j : Fin 8), testMetric 1 0 (.face .east i.val j.val)=true := by decide +kernel
theorem check_1_east_1 : ∀ (i j : Fin 8), testMetric 1 1 (.face .east i.val j.val)=true := by decide +kernel
theorem check_1_east_2 : ∀ (i j : Fin 8), testMetric 1 2 (.face .east i.val j.val)=true := by decide +kernel
theorem check_1_east_3 : ∀ (i j : Fin 8), testMetric 1 3 (.face .east i.val j.val)=true := by decide +kernel
theorem check_1_east_4 : ∀ (i j : Fin 8), testMetric 1 4 (.face .east i.val j.val)=true := by decide +kernel
theorem check_1_east_5 : ∀ (i j : Fin 8), testMetric 1 5 (.face .east i.val j.val)=true := by decide +kernel
theorem check_1_rise2_0 : ∀ (i j : Fin 8), testMetric 1 0 (.face .rise2 i.val j.val)=true := by decide +kernel
theorem check_1_rise2_1 : ∀ (i j : Fin 8), testMetric 1 1 (.face .rise2 i.val j.val)=true := by decide +kernel
theorem check_1_rise2_2 : ∀ (i j : Fin 8), testMetric 1 2 (.face .rise2 i.val j.val)=true := by decide +kernel
theorem check_1_rise2_3 : ∀ (i j : Fin 8), testMetric 1 3 (.face .rise2 i.val j.val)=true := by decide +kernel
theorem check_1_rise2_4 : ∀ (i j : Fin 8), testMetric 1 4 (.face .rise2 i.val j.val)=true := by decide +kernel
theorem check_1_rise2_5 : ∀ (i j : Fin 8), testMetric 1 5 (.face .rise2 i.val j.val)=true := by decide +kernel
theorem check_1_rise3_0 : ∀ (i j : Fin 8), testMetric 1 0 (.face .rise3 i.val j.val)=true := by decide +kernel
theorem check_1_rise3_1 : ∀ (i j : Fin 8), testMetric 1 1 (.face .rise3 i.val j.val)=true := by decide +kernel
theorem check_1_rise3_2 : ∀ (i j : Fin 8), testMetric 1 2 (.face .rise3 i.val j.val)=true := by decide +kernel
theorem check_1_rise3_3 : ∀ (i j : Fin 8), testMetric 1 3 (.face .rise3 i.val j.val)=true := by decide +kernel
theorem check_1_rise3_4 : ∀ (i j : Fin 8), testMetric 1 4 (.face .rise3 i.val j.val)=true := by decide +kernel
theorem check_1_rise3_5 : ∀ (i j : Fin 8), testMetric 1 5 (.face .rise3 i.val j.val)=true := by decide +kernel

end Conjectures.XXOXX

namespace Conjectures.XXOXX

theorem check_1_rise4_0 : ∀ (i j : Fin 8), testMetric 1 0 (.face .rise4 i.val j.val)=true := by decide +kernel
theorem check_1_rise4_1 : ∀ (i j : Fin 8), testMetric 1 1 (.face .rise4 i.val j.val)=true := by decide +kernel
theorem check_1_rise4_2 : ∀ (i j : Fin 8), testMetric 1 2 (.face .rise4 i.val j.val)=true := by decide +kernel
theorem check_1_rise4_3 : ∀ (i j : Fin 8), testMetric 1 3 (.face .rise4 i.val j.val)=true := by decide +kernel
theorem check_1_rise4_4 : ∀ (i j : Fin 8), testMetric 1 4 (.face .rise4 i.val j.val)=true := by decide +kernel
theorem check_1_rise4_5 : ∀ (i j : Fin 8), testMetric 1 5 (.face .rise4 i.val j.val)=true := by decide +kernel
theorem check_1_northEast_0 : ∀ (i j : Fin 8), testMetric 1 0 (.face .northEast i.val j.val)=true := by decide +kernel
theorem check_1_northEast_1 : ∀ (i j : Fin 8), testMetric 1 1 (.face .northEast i.val j.val)=true := by decide +kernel
theorem check_1_northEast_2 : ∀ (i j : Fin 8), testMetric 1 2 (.face .northEast i.val j.val)=true := by decide +kernel
theorem check_1_northEast_3 : ∀ (i j : Fin 8), testMetric 1 3 (.face .northEast i.val j.val)=true := by decide +kernel
theorem check_1_northEast_4 : ∀ (i j : Fin 8), testMetric 1 4 (.face .northEast i.val j.val)=true := by decide +kernel
theorem check_1_northEast_5 : ∀ (i j : Fin 8), testMetric 1 5 (.face .northEast i.val j.val)=true := by decide +kernel
theorem check_1_north_0 : ∀ (i j : Fin 8), testMetric 1 0 (.face .north i.val j.val)=true := by decide +kernel
theorem check_1_north_1 : ∀ (i j : Fin 8), testMetric 1 1 (.face .north i.val j.val)=true := by decide +kernel
theorem check_1_north_2 : ∀ (i j : Fin 8), testMetric 1 2 (.face .north i.val j.val)=true := by decide +kernel
theorem check_1_north_3 : ∀ (i j : Fin 8), testMetric 1 3 (.face .north i.val j.val)=true := by decide +kernel
theorem check_1_north_4 : ∀ (i j : Fin 8), testMetric 1 4 (.face .north i.val j.val)=true := by decide +kernel
theorem check_1_north_5 : ∀ (i j : Fin 8), testMetric 1 5 (.face .north i.val j.val)=true := by decide +kernel

end Conjectures.XXOXX

namespace Conjectures.XXOXX

theorem check_1_west_0 : ∀ (i j : Fin 8), testMetric 1 0 (.face .west i.val j.val)=true := by decide +kernel
theorem check_1_west_1 : ∀ (i j : Fin 8), testMetric 1 1 (.face .west i.val j.val)=true := by decide +kernel
theorem check_1_west_2 : ∀ (i j : Fin 8), testMetric 1 2 (.face .west i.val j.val)=true := by decide +kernel
theorem check_1_west_3 : ∀ (i j : Fin 8), testMetric 1 3 (.face .west i.val j.val)=true := by decide +kernel
theorem check_1_west_4 : ∀ (i j : Fin 8), testMetric 1 4 (.face .west i.val j.val)=true := by decide +kernel
theorem check_1_west_5 : ∀ (i j : Fin 8), testMetric 1 5 (.face .west i.val j.val)=true := by decide +kernel
theorem check_1_fall4_0 : ∀ (i j : Fin 8), testMetric 1 0 (.face .fall4 i.val j.val)=true := by decide +kernel
theorem check_1_fall4_1 : ∀ (i j : Fin 8), testMetric 1 1 (.face .fall4 i.val j.val)=true := by decide +kernel
theorem check_1_fall4_2 : ∀ (i j : Fin 8), testMetric 1 2 (.face .fall4 i.val j.val)=true := by decide +kernel
theorem check_1_fall4_3 : ∀ (i j : Fin 8), testMetric 1 3 (.face .fall4 i.val j.val)=true := by decide +kernel
theorem check_1_fall4_4 : ∀ (i j : Fin 8), testMetric 1 4 (.face .fall4 i.val j.val)=true := by decide +kernel
theorem check_1_fall4_5 : ∀ (i j : Fin 8), testMetric 1 5 (.face .fall4 i.val j.val)=true := by decide +kernel
theorem check_1_fall3_0 : ∀ (i j : Fin 8), testMetric 1 0 (.face .fall3 i.val j.val)=true := by decide +kernel
theorem check_1_fall3_1 : ∀ (i j : Fin 8), testMetric 1 1 (.face .fall3 i.val j.val)=true := by decide +kernel
theorem check_1_fall3_2 : ∀ (i j : Fin 8), testMetric 1 2 (.face .fall3 i.val j.val)=true := by decide +kernel
theorem check_1_fall3_3 : ∀ (i j : Fin 8), testMetric 1 3 (.face .fall3 i.val j.val)=true := by decide +kernel
theorem check_1_fall3_4 : ∀ (i j : Fin 8), testMetric 1 4 (.face .fall3 i.val j.val)=true := by decide +kernel
theorem check_1_fall3_5 : ∀ (i j : Fin 8), testMetric 1 5 (.face .fall3 i.val j.val)=true := by decide +kernel

end Conjectures.XXOXX

namespace Conjectures.XXOXX

theorem check_1_fall2_0 : ∀ (i j : Fin 8), testMetric 1 0 (.face .fall2 i.val j.val)=true := by decide +kernel
theorem check_1_fall2_1 : ∀ (i j : Fin 8), testMetric 1 1 (.face .fall2 i.val j.val)=true := by decide +kernel
theorem check_1_fall2_2 : ∀ (i j : Fin 8), testMetric 1 2 (.face .fall2 i.val j.val)=true := by decide +kernel
theorem check_1_fall2_3 : ∀ (i j : Fin 8), testMetric 1 3 (.face .fall2 i.val j.val)=true := by decide +kernel
theorem check_1_fall2_4 : ∀ (i j : Fin 8), testMetric 1 4 (.face .fall2 i.val j.val)=true := by decide +kernel
theorem check_1_fall2_5 : ∀ (i j : Fin 8), testMetric 1 5 (.face .fall2 i.val j.val)=true := by decide +kernel
theorem check_1_southWest_0 : ∀ (i j : Fin 8), testMetric 1 0 (.face .southWest i.val j.val)=true := by decide +kernel
theorem check_1_southWest_1 : ∀ (i j : Fin 8), testMetric 1 1 (.face .southWest i.val j.val)=true := by decide +kernel
theorem check_1_southWest_2 : ∀ (i j : Fin 8), testMetric 1 2 (.face .southWest i.val j.val)=true := by decide +kernel
theorem check_1_southWest_3 : ∀ (i j : Fin 8), testMetric 1 3 (.face .southWest i.val j.val)=true := by decide +kernel
theorem check_1_southWest_4 : ∀ (i j : Fin 8), testMetric 1 4 (.face .southWest i.val j.val)=true := by decide +kernel
theorem check_1_southWest_5 : ∀ (i j : Fin 8), testMetric 1 5 (.face .southWest i.val j.val)=true := by decide +kernel
theorem check_1_south_0 : ∀ (i j : Fin 8), testMetric 1 0 (.face .south i.val j.val)=true := by decide +kernel
theorem check_1_south_1 : ∀ (i j : Fin 8), testMetric 1 1 (.face .south i.val j.val)=true := by decide +kernel
theorem check_1_south_2 : ∀ (i j : Fin 8), testMetric 1 2 (.face .south i.val j.val)=true := by decide +kernel
theorem check_1_south_3 : ∀ (i j : Fin 8), testMetric 1 3 (.face .south i.val j.val)=true := by decide +kernel
theorem check_1_south_4 : ∀ (i j : Fin 8), testMetric 1 4 (.face .south i.val j.val)=true := by decide +kernel
theorem check_1_south_5 : ∀ (i j : Fin 8), testMetric 1 5 (.face .south i.val j.val)=true := by decide +kernel

end Conjectures.XXOXX

namespace Conjectures.XXOXX

/-- The two local metric conditions on a bounded set of representatives. -/
def Checked (o : Base) : Prop := ∀ (f : Face) (t : Kind) (i j : Fin 8),
    testMetric o t (.face f i.val j.val)=true

private theorem read_test {o : Base} {t : Kind} {w : Coord} (h : testMetric o t w=true) :
    (∀ e∈moves t, potential o t w ≤ potential o e.1 (decode (shifted (point w) e.2.1 e.2.2))+1) ∧
    ((t=baseKind o ∧ w=.center) ∨ ∃ e∈moves t,
      potential o e.1 (decode (shifted (point w) e.2.1 e.2.2))+1=potential o t w) := by
  simpa [testMetric,List.all_map,List.any_map,Function.comp_def] using h

theorem labels (o : Base) (verified : Checked o) (v : Vertex) :
    (∀ e ∈ moves v.1, label o v ≤ label o (move v e)+1) ∧
    (v=origin (baseKind o) ∨ ∃ e∈moves v.1,label o (move v e)+1=label o v) := by
  obtain ⟨t,p⟩ := v
  rw [← point_decode p]
  generalize decode p=w
  cases w with
  | center =>
    simpa only [label,decode_point,move,shifted,origin,point,show decode (0,0)=Coord.center by decide,Prod.mk.injEq,and_true] using
      read_test (centers o t)
  | face f i j =>
    let I : Fin 8 := ⟨min i 7,by omega⟩
    let J : Fin 8 := ⟨min j 7,by omega⟩
    obtain ⟨hb,ha⟩ := read_test (verified f t I J)
    have self (u v : ℕ) : chart f u v 1 1=.face f u v := by
      unfold chart
      rw [show shifted (point (.face f u v)) 1 1=point (.face f u v) by simp [shifted,offset],decode_point]
    have hself := extend_chart o t f i j 1 1
    rw [self,self] at hself
    have move_eq (e : Edge) : label o (move (t,point (.face f i j)) e)=
        potential o e.1 (chart f i j e.2.1 e.2.2) := rfl
    have lab_eq : label o (t,point (.face f i j))=potential o t (.face f i j) := by
      simp only [label,decode_point]
    constructor
    · intro e he
      have h := hb e he
      change potential o t (.face f I.val J.val) ≤ potential o e.1 (chart f I.val J.val e.2.1 e.2.2)+1 at h
      rw [move_eq,lab_eq,extend_chart,hself]
      dsimp only [I,J] at h
      omega
    · right
      rcases ha with ⟨_,bad⟩|⟨e,he,hd⟩
      · cases bad
      refine ⟨e,he,?_⟩
      change potential o e.1 (chart f I.val J.val e.2.1 e.2.2)+1=potential o t (.face f I.val J.val) at hd
      rw [move_eq,lab_eq,extend_chart,hself]
      dsimp only [I,J] at hd
      omega

theorem base_zero : ∀ o : Base, label o (origin (baseKind o))=0 := by decide

theorem exists_walk (o : Base) (verified : Checked o) (v : Vertex) :
    ∃ w : graph.Walk v (origin (baseKind o)), w.length=label o v := by
  generalize he : label o v=n
  induction n using Nat.strong_induction_on generalizing v with
  | h n ih =>
    rcases (labels o verified v).2 with rfl|⟨e,he',hd⟩
    · exact ⟨.nil,(base_zero o).symm.trans he⟩
    obtain ⟨w,hw⟩ := ih _ (by omega : label o (move v e)<n) (move v e) rfl
    exact ⟨.cons ((adj_move _ _).mpr he') w,by simp only [SimpleGraph.Walk.length_cons,hw]; omega⟩

theorem walk_bound (o : Base) (verified : Checked o) {u v : Vertex} (w : graph.Walk u v) :
    label o u ≤ w.length+label o v := by
  induction w with
  | nil => simp
  | cons ha w ih =>
    obtain ⟨e,he,hv⟩ := (adj_iff _ _).mp ha
    have hh := (labels o verified _).1 e he
    rw [hv] at hh
    simp only [SimpleGraph.Walk.length_cons]
    omega

theorem metric_of_checks (o : Base) (verified : Checked o) (v : Vertex) : graph.dist (origin (baseKind o)) v=label o v := by
  rw [SimpleGraph.dist_comm]
  obtain ⟨w,hw⟩ := exists_walk o verified v
  apply le_antisymm (hw ▸ graph.dist_le w)
  obtain ⟨u,hu⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist
    (show graph.Reachable v (origin (baseKind o)) from ⟨w⟩)
  simpa only [hu,base_zero,add_zero] using walk_bound o verified u

private theorem verifiedColor : Checked 1 := by
  intro f t i j
  cases f
  · fin_cases t
    · exact check_1_east_0 i j
    · exact check_1_east_1 i j
    · exact check_1_east_2 i j
    · exact check_1_east_3 i j
    · exact check_1_east_4 i j
    · exact check_1_east_5 i j
  · fin_cases t
    · exact check_1_rise2_0 i j
    · exact check_1_rise2_1 i j
    · exact check_1_rise2_2 i j
    · exact check_1_rise2_3 i j
    · exact check_1_rise2_4 i j
    · exact check_1_rise2_5 i j
  · fin_cases t
    · exact check_1_rise3_0 i j
    · exact check_1_rise3_1 i j
    · exact check_1_rise3_2 i j
    · exact check_1_rise3_3 i j
    · exact check_1_rise3_4 i j
    · exact check_1_rise3_5 i j
  · fin_cases t
    · exact check_1_rise4_0 i j
    · exact check_1_rise4_1 i j
    · exact check_1_rise4_2 i j
    · exact check_1_rise4_3 i j
    · exact check_1_rise4_4 i j
    · exact check_1_rise4_5 i j
  · fin_cases t
    · exact check_1_northEast_0 i j
    · exact check_1_northEast_1 i j
    · exact check_1_northEast_2 i j
    · exact check_1_northEast_3 i j
    · exact check_1_northEast_4 i j
    · exact check_1_northEast_5 i j
  · fin_cases t
    · exact check_1_north_0 i j
    · exact check_1_north_1 i j
    · exact check_1_north_2 i j
    · exact check_1_north_3 i j
    · exact check_1_north_4 i j
    · exact check_1_north_5 i j
  · fin_cases t
    · exact check_1_west_0 i j
    · exact check_1_west_1 i j
    · exact check_1_west_2 i j
    · exact check_1_west_3 i j
    · exact check_1_west_4 i j
    · exact check_1_west_5 i j
  · fin_cases t
    · exact check_1_fall4_0 i j
    · exact check_1_fall4_1 i j
    · exact check_1_fall4_2 i j
    · exact check_1_fall4_3 i j
    · exact check_1_fall4_4 i j
    · exact check_1_fall4_5 i j
  · fin_cases t
    · exact check_1_fall3_0 i j
    · exact check_1_fall3_1 i j
    · exact check_1_fall3_2 i j
    · exact check_1_fall3_3 i j
    · exact check_1_fall3_4 i j
    · exact check_1_fall3_5 i j
  · fin_cases t
    · exact check_1_fall2_0 i j
    · exact check_1_fall2_1 i j
    · exact check_1_fall2_2 i j
    · exact check_1_fall2_3 i j
    · exact check_1_fall2_4 i j
    · exact check_1_fall2_5 i j
  · fin_cases t
    · exact check_1_southWest_0 i j
    · exact check_1_southWest_1 i j
    · exact check_1_southWest_2 i j
    · exact check_1_southWest_3 i j
    · exact check_1_southWest_4 i j
    · exact check_1_southWest_5 i j
  · fin_cases t
    · exact check_1_south_0 i j
    · exact check_1_south_1 i j
    · exact check_1_south_2 i j
    · exact check_1_south_3 i j
    · exact check_1_south_4 i j
    · exact check_1_south_5 i j

end Conjectures.XXOXX

/-! # Arithmetic of finite integer coefficient lists

Entries are in ascending degree. Trailing zeros represent the same
polynomial. These operations are shared by the rational polynomial
certificates and by the XXOXX generating-series computation.
-/

namespace Conjectures.IntegerPolynomial
abbrev Coeffs := List ℤ

def add : Coeffs → Coeffs → Coeffs
  | [],b => b
  | a,[] => a
  | a::as,b::bs => (a+b)::add as bs

def scale (c : ℤ) (a : Coeffs) : Coeffs := a.map (c*·)

def mul : Coeffs → Coeffs → Coeffs
  | [],_ => []
  | a::as,b => add (scale a b) (0::mul as b)

def equal : Coeffs → Coeffs → Bool
  | [],bs => bs.all (· == 0)
  | as,[] => as.all (· == 0)
  | a::as,b::bs => (a==b) && equal as bs

end Conjectures.IntegerPolynomial

/-! # Generating series for finite fibres of a nonnegative weight

Disjoint unions add the series, Cartesian products multiply them, and
a constant shift multiplies by a monomial. Coefficients count the
actual elements in each fibre.
-/

namespace Conjectures.Graded
open PowerSeries Finset
open scoped PowerSeries
noncomputable section

def series {A : Type*} (w : A → ℕ) : ℤ⟦X⟧ :=
  mk fun n => (Nat.card {x : A // w x=n} : ℤ)

theorem congr_series {A B : Type*} (e : A ≃ B) (w : A → ℕ) (v : B → ℕ)
    (h : ∀ x,w x=v (e x)) : series w=series v := by
  ext n
  simp only [series,coeff_mk]
  exact_mod_cast Nat.card_congr (e.subtypeEquiv (fun x => by rw [← h x]) :
    {x : A // w x=n} ≃ {y : B // v y=n})

def sigmaFiber {I : Type*} {A : I → Type*} (w : ∀ i,A i → ℕ) (n : ℕ) :
    {u : Σ i,A i // w u.1 u.2=n} ≃ (Σ i,{x : A i // w i x=n}) where
  toFun u := ⟨u.1.1,⟨u.1.2,u.2⟩⟩
  invFun u := ⟨⟨u.1,u.2.1⟩,u.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem sigma_series {I : Type*} [Fintype I] {A : I → Type*} (w : ∀ i,A i → ℕ)
    [∀ i n,Finite {x : A i // w i x=n}] :
    series (fun u : Σ i,A i => w u.1 u.2)=∑ i,series (w i) := by
  ext n
  simp only [map_sum,series,coeff_mk]
  rw [Nat.card_congr (sigmaFiber w n),Nat.card_sigma,Nat.cast_sum]

def productFiber {A B : Type*} (w : A → ℕ) (v : B → ℕ) (n : ℕ) :
    {p : A × B // w p.1+v p.2=n} ≃
    (Σ i : Fin (n+1), {a : A // w a=i.val} × {b : B // v b=n-i.val}) where
  toFun p := ⟨⟨w p.1.1,by have := p.2; omega⟩,⟨p.1.1,rfl⟩,⟨p.1.2,by have := p.2; dsimp; omega⟩⟩
  invFun p := ⟨(p.2.1.1,p.2.2.1),by rw [p.2.1.2,p.2.2.2]; have := p.1.isLt; omega⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨i,hi⟩,⟨a,ha⟩,⟨b,hb⟩⟩
    dsimp at ha
    subst i
    rfl

instance productFinite {A B : Type*} (w : A → ℕ) (v : B → ℕ)
    [∀ n,Finite {a : A // w a=n}] [∀ n,Finite {b : B // v b=n}] (n : ℕ) :
    Finite {p : A × B // w p.1+v p.2=n} :=
  Finite.of_equiv _ (productFiber w v n).symm

theorem product_series {A B : Type*} (w : A → ℕ) (v : B → ℕ)
    [∀ n,Finite {a : A // w a=n}] [∀ n,Finite {b : B // v b=n}] :
    series (fun p : A × B => w p.1+v p.2)=series w*series v := by
  ext n
  simp only [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,series,coeff_mk]
  rw [Nat.card_congr (productFiber w v n),Nat.card_sigma,Nat.cast_sum,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [Nat.card_prod,Nat.cast_mul]

theorem shift_series {A : Type*} (w : A → ℕ) (k : ℕ) :
    series (fun a => k+w a)=X^k*series w := by
  ext n
  rw [coeff_X_pow_mul']
  simp only [series,coeff_mk]
  by_cases h : k ≤ n
  · rw [if_pos h]
    exact_mod_cast Nat.card_congr (Equiv.subtypeEquivProp (funext fun a => propext (by omega)) :
      {a : A // k+w a=n} ≃ {a : A // w a=n-k})
  · rw [if_neg h]
    haveI : IsEmpty {a : A // k+w a=n} := ⟨fun a => by have := a.2; omega⟩
    simp

end
end Conjectures.Graded

/-! # Enumeration along the eight rays

A capped coordinate of zero or one has no free index. A capped coordinate
of two has one arbitrary nonnegative index. The latter contributes the
geometric series in the power of x given by the translation cost.
-/

namespace Conjectures.XXOXX
open PowerSeries
open scoped PowerSeries
noncomputable section
abbrev S := ℤ⟦X⟧

abbrev Axis (q : Fin 3) := {n : ℕ // q=2 ∨ n=0}
def component (r : Ray) {q : Fin 3} (a : Axis q) := a.val*r.cost

theorem cost_pos (r : Ray) : 0<r.cost := by cases r <;> decide
theorem component_inj (r : Ray) (q : Fin 3) : Function.Injective (@component r q) := by
  intro a b h
  apply Subtype.ext
  exact Nat.eq_of_mul_eq_mul_right (cost_pos r) h

instance axisSubsingleton (r : Ray) (q : Fin 3) (n : ℕ) :
    Subsingleton {a : Axis q // component r a=n} :=
  ⟨fun a b => Subtype.ext ((component_inj r q) (a.2.trans b.2.symm))⟩

def geom (r : Ray) : S :=
  expand r.cost (cost_pos r).ne' (invOneSubPow ℤ 1).val

theorem geom_coeff (r : Ray) (n : ℕ) : coeff n (geom r)=if r.cost ∣ n then 1 else 0 := by
  rw [geom,coeff_expand]
  split_ifs
  · rw [invOneSubPow_val_succ_eq_mk_add_choose ℤ 0,coeff_mk]
    simp
  · rfl

theorem axis_series (q : Fin 3) (r : Ray) : Graded.series (@component r q)=
    if q=2 then geom r else 1 := by
  ext n
  simp only [Graded.series,coeff_mk]
  by_cases hq : q=2
  · rw [if_pos hq,geom_coeff]
    by_cases h : r.cost ∣ n
    · obtain ⟨k,hk⟩ := h
      rw [if_pos (show r.cost ∣ n from ⟨k,hk⟩)]
      have z : Nonempty {a : Axis q // component r a=n} := ⟨⟨⟨k,Or.inl hq⟩,
        (Nat.mul_comm k r.cost).trans hk.symm⟩⟩
      exact_mod_cast (Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,z⟩ : Nat.card {a : Axis q // component r a=n}=1)
    · rw [if_neg h]
      haveI : IsEmpty {a : Axis q // component r a=n} := ⟨fun a =>
        h ⟨a.1.1,a.2.symm.trans (Nat.mul_comm _ _)⟩⟩
      simp
  · rw [if_neg hq,coeff_one]
    by_cases hn : n=0
    · subst n
      rw [if_pos rfl]
      have z : Nonempty {a : Axis q // component r a=0} := ⟨⟨⟨0,Or.inr rfl⟩,by simp [component]⟩⟩
      exact_mod_cast (Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,z⟩ : Nat.card {a : Axis q // component r a=0}=1)
    · rw [if_neg hn]
      haveI : IsEmpty {a : Axis q // component r a=n} := ⟨fun a =>
        hn (by have h:=a.2; unfold component at h; rw [a.1.2.resolve_left hq,zero_mul] at h; exact h.symm)⟩
      simp

def D : S := 1-X^4

def short (r : Ray) : S :=
  if r.cost=1 then 1+X+X^2+X^3 else if r.cost=2 then 1+X^2 else 1

theorem geom_inv (r : Ray) : (1-X^r.cost)*geom r=1 := by
  have h := (invOneSubPow ℤ 1).inv_val
  rw [invOneSubPow_inv_eq_one_sub_pow,pow_one] at h
  have e := congrArg (expand r.cost (cost_pos r).ne') h
  simpa only [map_mul,map_sub,map_one,expand_X,geom] using e

theorem geom_short (r : Ray) : D*geom r=short r := by
  have e : D=short r*(1-X^r.cost) := by
    cases r <;> norm_num [D,short,Ray.cost] <;> ring
  rw [e,mul_assoc,geom_inv,mul_one]

def axisFactor (q : Fin 3) (r : Ray) : S := if q=2 then short r else D

theorem axis_factor (q : Fin 3) (r : Ray) :
    D*Graded.series (@component r q)=axisFactor q r := by
  rw [axis_series,axisFactor]
  split_ifs <;> simp [geom_short]

end
end Conjectures.XXOXX

/-! # Finite representatives of the infinite tile set

Each chart index is its cap in {0,1,2} plus a free index, which can
be positive only when the cap is two. This gives a disjoint union of
products of rays, one for every chart, tile kind and pair of caps.
-/

namespace Conjectures.XXOXX

def faceOf : Fin 12 → Face := ![.east,.rise2,.rise3,.rise4,.northEast,.north,
  .west,.fall4,.fall3,.fall2,.southWest,.south]

def number (f : Face) : Fin 12 := ⟨f.index,by cases f <;> decide⟩
theorem number_face (i : Fin 12) : number (faceOf i)=i := by fin_cases i <;> decide
theorem face_number (f : Face) : faceOf (number f)=f := by cases f <;> decide

abbrev Key := Option (Fin 12 × Fin 3 × Fin 3)
abbrev Box := Kind × Key

def cap₁ : Key → Fin 3
  | none => 0
  | some (_,a,_) => a

def cap₂ : Key → Fin 3
  | none => 0
  | some (_,_,b) => b

def ray₁ : Key → Ray
  | none => .east
  | some (f,_,_) => (faceOf f).first

def ray₂ : Key → Ray
  | none => .north
  | some (f,_,_) => (faceOf f).second

abbrev Contents (b : Box) := Axis (cap₁ b.2) × Axis (cap₂ b.2)

def clip (n : ℕ) : Fin 3 := ⟨min n 2,by omega⟩
def remainder (n : ℕ) : Axis (clip n) := ⟨n-2,by
  by_cases h : n < 2
  · right; omega
  · left; apply Fin.ext; change min n 2=2; omega⟩

private theorem clip_add (q : Fin 3) (a : Axis q) : min (q.val+a.val) 2=q.val ∧
    q.val+a.val-2=a.val := by
  rcases a.2 with h|h
  · subst q; change min (2+a.val) 2=2 ∧ 2+a.val-2=a.val; omega
  · have := q.isLt; omega

def assemble : (Σ b : Box, Contents b) → Kind × Coord
  | ⟨(t,none),_⟩ => (t,.center)
  | ⟨(t,some (s,q,p)),a,b⟩ => (t,.face (faceOf s) (q.val+a.val) (p.val+b.val))

theorem assemble_inj : Function.Injective assemble := by
  rintro ⟨⟨t,k⟩,a,b⟩ ⟨⟨u,l⟩,c,d⟩ h
  cases k with
  | none =>
    cases l with
    | none =>
      obtain rfl : t=u := congrArg Prod.fst h
      have z (v : Axis (0:Fin 3)) : v.val=0 := v.2.resolve_left (by decide)
      have e₁ : a=c := Subtype.ext ((z a).trans (z c).symm)
      have e₂ : b=d := Subtype.ext ((z b).trans (z d).symm)
      subst c; subst d; rfl
    | some l => cases (congrArg Prod.snd h)
  | some k =>
    obtain ⟨s,p,q⟩ := k
    cases l with
    | none => cases (congrArg Prod.snd h)
    | some l =>
      obtain ⟨s',p',q'⟩ := l
      change (t,Coord.face (faceOf s) (p.val+a.val) (q.val+b.val)) =
        (u,Coord.face (faceOf s') (p'.val+c.val) (q'.val+d.val)) at h
      simp only [Prod.mk.injEq,Coord.face.injEq] at h
      obtain ⟨rfl,hs,hx,hy⟩ := h
      have es : s=s' := (number_face s).symm.trans ((congrArg number hs).trans (number_face s'))
      subst s'
      have ep : p=p' := Fin.ext ((clip_add p a).1.symm.trans ((congrArg (min · 2) hx).trans (clip_add p' c).1))
      have eq : q=q' := Fin.ext ((clip_add q b).1.symm.trans ((congrArg (min · 2) hy).trans (clip_add q' d).1))
      subst p'; subst q'
      have ea : a=c := Subtype.ext (by omega)
      have eb : b=d := Subtype.ext (by omega)
      subst c; subst d; rfl

theorem assemble_surj : Function.Surjective assemble := by
  rintro ⟨t,w⟩
  cases w with
  | center => exact ⟨⟨(t,none),⟨0,Or.inr rfl⟩,⟨0,Or.inr rfl⟩⟩,rfl⟩
  | face f i j =>
    refine ⟨⟨(t,some (number f,clip i,clip j)),remainder i,remainder j⟩,?_⟩
    simp only [assemble,face_number,remainder,clip]
    congr 2 <;> omega

noncomputable def tiles : (Σ b : Box, Contents b) ≃ Vertex :=
  (Equiv.ofBijective assemble ⟨assemble_inj,assemble_surj⟩).trans
    (Equiv.prodCongr (Equiv.refl Kind) coordEquiv)

def lead (o : Base) : Box → ℕ
  | (t,none) => central o t
  | (t,some (s,p,q)) => seed o t (faceOf s) p.val q.val

def weight (o : Base) (b : Box) (z : Contents b) : ℕ :=
  lead o b+(component (ray₁ b.2) z.1+component (ray₂ b.2) z.2)

theorem tile_weight (o : Base) (u : Σ b : Box, Contents b) : label o (tiles u)=weight o u.1 u.2 := by
  rcases u with ⟨⟨t,k⟩,a,b⟩
  cases k with
  | none =>
    have z (v : Axis (0:Fin 3)) : v.val=0 := v.2.resolve_left (by decide)
    change potential o t (decode (point .center))=central o t+(a.val*Ray.east.cost+b.val*Ray.north.cost)
    rw [decode_point,z a,z b]; simp [potential]
  | some k =>
    obtain ⟨s,p,q⟩ := k
    change potential o t (decode (point (.face (faceOf s) (p.val+a.val) (q.val+b.val)))) =
      seed o t (faceOf s) p.val q.val+(a.val*(faceOf s).first.cost+b.val*(faceOf s).second.cost)
    rw [decode_point,potential,(clip_add p a).1,(clip_add q b).1,(clip_add p a).2,(clip_add q b).2,
      Nat.add_assoc]

end Conjectures.XXOXX

/-! # Summing the chart generating functions

Multiplication by (1−x⁴) clears either ray denominator, since every
translation cost divides four. Clearing both factors leaves a finite
sum of explicit polynomials, checked by integer coefficient arithmetic.
-/

namespace Conjectures.XXOXX
open PowerSeries Finset
open scoped PowerSeries
noncomputable section

private instance weightFinite (o : Base) (b : Box) (n : ℕ) : Finite {p : Contents b // weight o b p=n} := by
  let k := lead o b
  let w := @component (ray₁ b.2) (cap₁ b.2)
  let v := @component (ray₂ b.2) (cap₂ b.2)
  let F := {p : Contents b // w p.1+v p.2=n-k}
  haveI : Finite F := Graded.productFinite w v (n-k)
  let f (p : {p : Contents b // weight o b p=n}) : F := ⟨p.1,by
    have h : k+(w p.1.1+v p.1.2)=n := p.2; omega⟩
  exact Finite.of_injective f (fun _ _ h => Subtype.ext (congrArg (fun u : F => u.val) h))

theorem inventory (o : Base) : Graded.series (label o)=∑ b : Box,
    X^(lead o b)*(Graded.series (@component (ray₁ b.2) (cap₁ b.2))*
      Graded.series (@component (ray₂ b.2) (cap₂ b.2))) := by
  rw [← Graded.congr_series tiles (fun u => weight o u.1 u.2) (label o) (fun u => (tile_weight o u).symm),
    Graded.sigma_series]
  apply sum_congr rfl
  intro b _
  unfold weight
  rw [Graded.shift_series,Graded.product_series]

theorem cleared (o : Base) : D^2*Graded.series (label o)=∑ b : Box,
    X^(lead o b)*(axisFactor (cap₁ b.2) (ray₁ b.2)*axisFactor (cap₂ b.2) (ray₂ b.2)) := by
  rw [inventory,mul_sum]
  apply sum_congr rfl
  intro b _
  rw [← axis_factor,← axis_factor]
  ring

open Conjectures.IntegerPolynomial

def interpret : Coeffs → S
  | [] => 0
  | c::cs => (c:S)+X*interpret cs

private theorem interpret_add (a b : Coeffs) : interpret (add a b)=interpret a+interpret b := by
  induction a generalizing b with
  | nil => simp [add,interpret]
  | cons c cs ih =>
    cases b with
    | nil => simp [add,interpret]
    | cons d ds => simp only [add,interpret,Int.cast_add,ih]; ring

private theorem interpret_scale (c : ℤ) (a : Coeffs) : interpret (scale c a)=c*interpret a := by
  induction a with
  | nil => simp [scale,interpret]
  | cons d ds ih =>
    change (↑(c*d):S)+X*interpret (scale c ds)= (c:S)*((d:S)+X*interpret ds)
    rw [ih,Int.cast_mul]; ring

private theorem interpret_mul (a b : Coeffs) : interpret (mul a b)=interpret a*interpret b := by
  induction a with
  | nil => simp [mul,interpret]
  | cons c cs ih => simp only [mul,interpret_add,interpret_scale,interpret,Int.cast_zero,zero_add,ih]; ring

private theorem interpret_zero (a : Coeffs) (h : a.all (· == 0)=true) : interpret a=0 := by
  induction a with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    simp [interpret,h.1,ih h.2]

private theorem interpret_eq (a b : Coeffs) (h : equal a b=true) : interpret a=interpret b := by
  induction a generalizing b with
  | nil => exact (interpret_zero b h).symm
  | cons c cs ih =>
    cases b with
    | nil => exact interpret_zero _ h
    | cons d ds =>
      simp only [equal,Bool.and_eq_true,beq_iff_eq] at h
      simp only [interpret,h.1,ih _ h.2]

def factorList (q : Fin 3) (r : Ray) : Coeffs :=
  if q=2 then if r.cost=1 then [1,1,1,1] else if r.cost=2 then [1,0,1] else [1]
  else [1,0,0,0,-1]

theorem interpret_factor (q : Fin 3) (r : Ray) : interpret (factorList q r)=axisFactor q r := by
  unfold factorList axisFactor short D
  split_ifs <;> simp [interpret] <;> ring

def shiftList : ℕ → Coeffs → Coeffs
  | 0,cs => cs
  | n+1,cs => 0::shiftList n cs

private theorem interpret_shift (n : ℕ) (cs : Coeffs) : interpret (shiftList n cs)=X^n*interpret cs := by
  induction n with
  | zero => simp [shiftList]
  | succ n ih => simp only [shiftList,interpret,Int.cast_zero,zero_add,ih,pow_succ']; ring

def piece (o : Base) (b : Box) : Coeffs :=
  shiftList (lead o b) (mul (factorList (cap₁ b.2) (ray₁ b.2)) (factorList (cap₂ b.2) (ray₂ b.2)))

def finiteSum : (n : ℕ) → (Fin n → Coeffs) → Coeffs
  | 0,_ => []
  | n+1,f => add (f 0) (finiteSum n (fun i => f i.succ))

private theorem interpret_sum (n : ℕ) (f : Fin n → Coeffs) :
    interpret (finiteSum n f)=∑ i,interpret (f i) := by
  induction n with
  | zero => simp [finiteSum,interpret]
  | succ n ih => rw [finiteSum,interpret_add,Fin.sum_univ_succ,ih]

def total (o : Base) : Coeffs :=
  finiteSum 6 fun t => add (piece o (t,none)) (finiteSum 12 fun f =>
    finiteSum 3 fun i => finiteSum 3 fun j => piece o (t,some (f,i,j)))

theorem interpret_total (o : Base) : interpret (total o)=D^2*Graded.series (label o) := by
  rw [cleared]
  simp only [total,interpret_sum,interpret_add,Fintype.sum_prod_type,Fintype.sum_option,
    piece,interpret_shift,interpret_mul,interpret_factor]

def numerator : Base → Coeffs := ![
  [1,9,28,33,33,24,6,-2],
  [1,8,22,38,32,25,11,-4,-2,1],
  [1,8,19,30,37,27,13,5,-6,-2]]

set_option maxHeartbeats 3000000 in
theorem totals (o : Base) : equal (total o) (mul [1,0,1] (numerator o))=true := by
  fin_cases o <;> decide +kernel

theorem series_formula (o : Base) : (1-X^2)*(1-X^4)*Graded.series (label o)=interpret (numerator o) := by
  have h:=interpret_eq _ _ (totals o)
  rw [interpret_total,interpret_mul] at h
  have e : interpret [1,0,1]=1+X^2 := by simp [interpret]; ring
  rw [e] at h
  have nz : (1+X^2:S)≠0 := by
    intro z
    have u:=congrArg constantCoeff z
    simp at u
  apply mul_left_cancel₀ nz
  unfold D at h
  linear_combination h

end
end Conjectures.XXOXX

/-! # Coordination generating functions of the XXOXX tiling -/

namespace Conjectures.XXOXX
open PowerSeries
open scoped PowerSeries
noncomputable section

def coordination (v : Vertex) (n : ℕ) := Nat.card {w : Vertex // graph.dist v w=n}
def gf (v : Vertex) : S := mk fun n => (coordination v n : ℤ)

theorem gf_iso (e : SimpleGraph.Iso graph graph) (v : Vertex) : gf (e v)=gf v :=
  (Graded.congr_series e.toEquiv (graph.dist v) (graph.dist (e v))
    (fun w => (iso_dist e v w).symm)).symm

theorem gf_translate (t : Kind) (p : Point) : gf (t,p)=gf (origin t) := by
  have h := gf_iso (translateIso p) (origin t)
  simpa only [translateIso,translate,origin,RelIso.coe_fn_mk,Equiv.coe_fn_mk,Prod.zero_eq_mk,
    ← Prod.zero_eq_mk,zero_add] using h

theorem gf_mate (t : Kind) : gf (origin (mate t))=gf (origin t) := by
  have h := gf_iso flipIso (origin t)
  simpa [flipIso,flipV,origin] using h

theorem color_formula (o : Base)
    (hm : ∀ v : Vertex,graph.dist (origin (baseKind o)) v=label o v)
    (v : Vertex) (hv : v.1=baseKind o ∨ v.1=mate (baseKind o)) :
    (1-X^2)*(1-X^4)*gf v=interpret (numerator o) := by
  obtain ⟨t,p⟩ := v
  rw [gf_translate]
  have hg : gf (origin (baseKind o))=Graded.series (label o) := by
    change Graded.series (graph.dist (origin (baseKind o)))=_
    rw [funext hm]
  rcases hv with rfl|rfl
  · rw [hg,series_formula]
  · rw [gf_mate,hg,series_formula]

end
end Conjectures.XXOXX

/-! # Sloane's green XXOXX coordination generating function

Every translate of either green tile kind has the claimed generating
function. The coefficients count vertices at the actual shortest-path
distance in the edge-contact graph.
-/

namespace Conjectures.XXOXX
open PowerSeries
open scoped PowerSeries
noncomputable section

theorem green_formula (v : Vertex) (hv : v.1=5 ∨ v.1=4) :
    (1-X^2)*(1-X^4)*gf v=1+8*X+22*X^2+38*X^3+32*X^4+25*X^5+11*X^6-4*X^7-2*X^8+X^9 := by
  apply (color_formula 1 (metric_of_checks 1 verifiedColor) v hv).trans
  change interpret [1, 8, 22, 38, 32, 25, 11, -4, -2, 1]=_
  simp [interpret]
  ring

end
end Conjectures.XXOXX

open Conjectures.XXOXX in
theorem OMA.solution : type_of% @OMA.S_oeis_a351966.main := by
  constructor
  · exact covers_once
  · intro v hv
    exact green_formula v hv
