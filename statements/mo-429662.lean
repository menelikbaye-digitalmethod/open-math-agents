import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Pairing
import Mathlib.GroupTheory.FinitelyPresentedGroup
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Logic.Equiv.List
import Mathlib.Topology.MetricSpace.Basic

/-!
# Order type of monotone functions up to affine conjugation

Source: Denis T, https://mathoverflow.net/questions/429662
Credit: @Groundfrontdev

The comparison has no additive linear error. Infinite sets are compared by their
prefix counts. The geometric statements apply at every growth rate.

For Dehn functions we use the combinatorial area of a group presentation and
consider natural-valued profiles. The generators and relators may have arbitrary
cardinality. We give separate criteria for a finite presentation and for an
arbitrary presentation of an abstractly finitely presented group. For background see
https://arxiv.org/abs/2606.01290 .

For the Cheeger question we use counting measure and the edge boundary at a fixed
positive distance scale. We specify the whole two-parameter isoperimetric inequality,
which covers both the reciprocal volume profile (rounded down) and the least-volume
Følner function when they take natural values. Quasi-homogeneous means that
uniform quasi-isometries can carry any given point to any other. See
https://www.numdam.org/articles/10.5802/aif.3541/ ,
https://doi.org/10.1007/s41468-023-00153-6 and
https://www.math.ucdavis.edu/~kapovich/EPR/pd3.pdf .

The source leaves finite terms open to interpretation. Here the comparison has a
fixed finite formula and explicit transformations on representatives. The final
clause treats the stricter requirement of observing finitely many input values.
-/

namespace OMA.S_mo_429662

namespace GrowthInterval

open Filter

/-- The affine comparison in the question, with the smaller function first. -/
def AffineLE (f g : ℕ → ℕ) : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ n, f n ≤ c * g (c * n + c) + c

/-- A representative of a growth type. -/
structure Rate where
  toFun : ℕ → ℕ
  mono : Monotone toFun

instance : CoeFun Rate (fun _ => ℕ → ℕ) := ⟨Rate.toFun⟩

/-- Pointwise maximum of two representatives. -/
def Rate.pointwiseMax (f g : Rate) : Rate :=
  ⟨fun n => max (f n) (g n), fun _ _ h => max_le_max (f.mono h) (g.mono h)⟩

/-- Pointwise minimum of two representatives. -/
def Rate.pointwiseMin (f g : Rate) : Rate :=
  ⟨fun n => min (f n) (g n), fun _ _ h => min_le_min (f.mono h) (g.mono h)⟩

end GrowthInterval

namespace GrowthInterval.Dehn

/-- Equality in the free group to a product of exactly `k` conjugates of signed relators. -/
inductive Filling {α : Type*} (R : Set (FreeGroup α)) : FreeGroup α → ℕ → Prop
  | empty : Filling R 1 0
  | cons {g : FreeGroup α} {k : ℕ} (u r : FreeGroup α) (positive : Bool)
      (hr : r ∈ R) (tail : Filling R g k) :
      Filling R (u * (if positive then r else r⁻¹) * u⁻¹ * g) (k + 1)

/-- The exact Dehn function. Its value at `n` is the least uniform area bound
for all null words of length at most `n` in this presentation. -/
def IsDehnFunction {α : Type*} (R : Set (FreeGroup α)) (δ : ℕ → ℕ) : Prop :=
  ∀ n k, δ n ≤ k ↔
    ∀ w : List (α × Bool), w.length ≤ n → PresentedGroup.mk R (FreeGroup.mk w) = 1 →
      ∃ m ≤ k, Filling R (FreeGroup.mk w) m

/-- A finite presentation is encoded by its number of generators and a finite
list of finite words over those generators and their inverses. -/
abbrev PresentationCode := Σ g : ℕ, List (List (Fin g × Bool))

def relators (P : PresentationCode) : Set (FreeGroup (Fin P.1)) :=
  {r | ∃ w ∈ P.2, FreeGroup.mk w = r}

end GrowthInterval.Dehn

namespace GrowthInterval.Dehn

namespace FiniteTable

abbrev Word (d : ℕ) := List (Fin d × Bool)

abbrev Factor (d : ℕ) := Word d × Word d × Bool

abbrev Certificate (d : ℕ) := List (Factor d)

/-- All input words of length at most n. -/
def words (d : ℕ) : ℕ → Finset (Word d)
  | 0 => {[]}
  | n + 1 => insert [] (Finset.univ.biUnion fun a : Fin d × Bool =>
      (words d n).image (fun w => a :: w))

def evaluate {d : ℕ} : Certificate d → FreeGroup (Fin d)
  | [] => 1
  | (u, r, b) :: cs =>
    FreeGroup.mk u * (if b then FreeGroup.mk r else (FreeGroup.mk r)⁻¹) *
      (FreeGroup.mk u)⁻¹ * evaluate cs

def allowed {d : ℕ} (S : Word d → Bool) (cs : Certificate d) : Bool :=
  cs.all fun a => S a.2.1

def Certified {d : ℕ} (S : Word d → Bool) (g : FreeGroup (Fin d)) : Prop :=
  ∃ cs : Certificate d, allowed S cs = true ∧ evaluate cs = g

/-- One finite free-reduction test. A successful certificate reports its number of factors. -/
def testCode {d : ℕ} (S : Word d → Bool) (w : Word d) (j : ℕ) : Finset ℕ :=
  match Encodable.decode (α := Certificate d) j with
  | none => ∅
  | some cs => if allowed S cs = true ∧ evaluate cs = FreeGroup.mk w then {cs.length} else ∅

def costs {d : ℕ} (S : Word d → Bool) (w : Word d) (t : ℕ) : Finset ℕ :=
  (Finset.range t).biUnion (testCode S w)

/-- Current best cost. Zero is also the convention for an input with no known certificate. -/
def stageCost {d : ℕ} (S : Word d → Bool) (w : Word d) (t : ℕ) : ℕ :=
  if h : (costs S w t).Nonempty then (costs S w t).min' h else 0

/-- Each entry requires a finite search. Infinite relator sets are supplied as a membership oracle. -/
def table {d : ℕ} (S : Word d → Bool) (n t : ℕ) : ℕ :=
  (words d n).sup fun w => stageCost S w t

/-- Arithmetic comparison of a rate with a table, using eventual bounds separately at each input. -/
def Matches (f : Rate) (D : ℕ → ℕ → ℕ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ ∀ n, ∃ T, ∀ t ≥ T,
    f n ≤ a * D (a * n + a) t + a ∧ D n t ≤ b * f (b * n + b) + b

def readPresentation (e : ℕ) : PresentationCode :=
  (Encodable.decode (α := PresentationCode) e).getD ⟨0, []⟩

def tableOfPresentation (P : PresentationCode) : ℕ → ℕ → ℕ :=
  table (fun w => decide (w ∈ P.2))

/-- A single table of natural numbers for all finite presentations. -/
def numberTable (e : ℕ) : ℕ → ℕ → ℕ := tableOfPresentation (readPresentation e)

end FiniteTable

end GrowthInterval.Dehn

namespace GrowthInterval.Dehn.FiniteTable

def listOracle {d : ℕ} (L : List (Word d)) (w : Word d) := decide (w ∈ L)

def substitution {α : Type*} {m : ℕ} (F : α → Word m) : FreeGroup α →* FreeGroup (Fin m) :=
  FreeGroup.lift (fun i => FreeGroup.mk (F i))

def FiniteQuotientCode {α : Type*} (isNull : List (α × Bool) → Prop) : Prop :=
  ∃ (m : ℕ) (L : List (Word m)) (F : α → Word m),
    (∀ w : List (α × Bool), isNull w ↔
      Certified (listOracle L) (substitution F (FreeGroup.mk w))) ∧
    ∀ z : Word m, ∃ w : List (α × Bool),
      Certified (listOracle L) (substitution F (FreeGroup.mk w) * (FreeGroup.mk z)⁻¹)

def HasFiniteModel {d : ℕ} (S : Word d → Bool) : Prop :=
  FiniteQuotientCode fun w : Word d => Certified S (FreeGroup.mk w)

end GrowthInterval.Dehn.FiniteTable

namespace GrowthInterval.Consistency

inductive Query (α : Type) where
  | pure (x : α)
  | read (i : ℕ) (next : ℕ → Query α)

namespace Query

def bind {α β : Type} : Query α → (α → Query β) → Query β
  | .pure x, f => f x
  | .read i next, f => .read i (fun j => (next j).bind f)

instance : Monad Query where
  pure := Query.pure
  bind := Query.bind

def get (i : ℕ) : Query ℕ := .read i .pure

def run {α : Type} (a : ℕ → ℕ) : Query α → α
  | .pure x => x
  | .read i next => (next (a i)).run a

/-- A coordinate bound for every run whose answers at coordinate i are at most b(i). -/
def radius {α : Type} (b : ℕ → ℕ) : Query α → ℕ
  | .pure _ => 0
  | .read i next => max (i + 1) ((Finset.range (b i + 1)).sup (fun j => (next j).radius b))

end Query

def prefixLength (tests : ℕ → Query Bool) (b : ℕ → ℕ) (n : ℕ) : ℕ :=
  (Finset.range n).sup fun j => (tests j).radius b

def padded {m : ℕ} {b : ℕ → ℕ} (p : (i : Fin m) → Fin (b i + 1)) (j : ℕ) : ℕ :=
  if h : j < m then p ⟨j,h⟩ else 0

/-- A finite problem for each n. Its possible assignments and tests are finite,
and the number of coordinates is calculated from the tests and the upper bounds. -/
def FinitePass (tests : ℕ → Query Bool) (b : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ p : (i : Fin (prefixLength tests b n)) → Fin (b i + 1),
    ∀ j : Fin n, (tests j).run (padded p) = true

end GrowthInterval.Consistency

namespace GrowthInterval.Cheeger.Realization

open Consistency

def decodeSet (j : ℕ) : Finset ℕ := ((Encodable.decode (α := List ℕ) j).getD []).toFinset

def folnerCuts (F : ℕ → ℕ) (k v : ℕ) : Bool := decide (F k ≤ v)

def volumeCuts (J : ℕ → ℕ) (k v : ℕ) : Bool := if k = 0 then decide (0 < v) else decide (k ≤ J v)

end GrowthInterval.Cheeger.Realization

namespace GrowthInterval.Cheeger.GraphCuts

noncomputable def outside {V : Type*} (G : SimpleGraph V) (A T : Finset V) (x : V) : Finset V := by
  classical exact T.filter fun y => y ∉ A ∧ G.Adj x y

noncomputable def observed {V : Type*} (G : SimpleGraph V) (A T : Finset V) : ℕ :=
  A.sum fun x => (outside G A T x).card

def HasCut {V : Type*} (G : SimpleGraph V) (k v : ℕ) : Prop :=
  ∃ A : Finset V, A.Nonempty ∧ A.card ≤ v ∧ ∀ T, k * observed G A T ≤ A.card

end GrowthInterval.Cheeger.GraphCuts

namespace GrowthInterval.Cheeger.GraphCuts

open Consistency

open Realization (decodeSet)

def domainKey (x : ℕ) := Nat.pair 0 x

def edgeKey (x y : ℕ) := Nat.pair 1 (Nat.pair (min x y) (max x y))

def witnessKey (k v : ℕ) := Nat.pair 2 (Nat.pair k v)

def counterKey (k v j : ℕ) := Nat.pair 3 (Nat.pair k (Nat.pair v j))

def sample (a : ℕ → ℕ) (A T : Finset ℕ) : ℕ := A.sum fun x =>
  (T.filter fun y => y ∉ A ∧ x ≠ y ∧ 0 < a (edgeKey x y)).card

def testAt (a : ℕ → ℕ) (k v : ℕ) (A T : Finset ℕ) : Bool :=
  decide (A.Nonempty ∧ A.card ≤ v ∧ (∀ x ∈ A, 0 < a (domainKey x)) ∧
    ((∀ y ∈ T, 0 < a (domainKey y)) → k * sample a A T ≤ A.card))

def keys (A T : Finset ℕ) : Finset ℕ :=
  (A ∪ T).image domainKey ∪ A.biUnion fun x => T.image (edgeKey x)

def readList : List ℕ → Query (ℕ → ℕ)
  | [] => pure (fun _ => 0)
  | i :: tail => do
    let v ← Query.get i
    let f ← readList tail
    pure (fun j => if j = i then v else f j)

def checkQuery (k v : ℕ) (A T : Finset ℕ) : Query Bool := do
  let a ← readList ((keys A T).sort (· ≤ ·))
  pure (testAt a k v A T)

def cutTest (W : ℕ → ℕ → Bool) (k v j t : ℕ) : Query Bool :=
  if W k v then do
    let p ← Query.get (witnessKey k v)
    checkQuery k v (decodeSet p) (decodeSet t)
  else do
    let c ← Query.get (counterKey k v j)
    let ok ← checkQuery k v (decodeSet j) (decodeSet c)
    pure (!ok)

def cutTests (W : ℕ → ℕ → Bool) (i : ℕ) : Query Bool :=
  cutTest W i.unpair.1 i.unpair.2.unpair.1 i.unpair.2.unpair.2.unpair.1 i.unpair.2.unpair.2.unpair.2

end GrowthInterval.Cheeger.GraphCuts

namespace GrowthInterval.Cheeger.MetricGeometry

open GraphCuts

def atScale (V : Type*) [MetricSpace V] (r : ℝ) : SimpleGraph V where
  Adj x y := x ≠ y ∧ dist x y ≤ r
  symm := ⟨fun x y ⟨hn,hd⟩ => ⟨hn.symm,by rwa [dist_comm]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Uniform quasi-isometry constants, exact transport of the chosen point,
and coarse surjectivity. Increasing the constants permits a common C. -/
def QuasiHomogeneous (V : Type*) [MetricSpace V] : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ x y : V, ∃ m : V → V, m x = y ∧
    (∀ u v, dist (m u) (m v) ≤ C * dist u v + C ∧ dist u v ≤ C * dist (m u) (m v) + C) ∧
    ∀ v, ∃ u, dist (m u) v ≤ C

def Geometric (W : ℕ → ℕ → Bool) : Prop :=
  ∃ (V : Type) (_ : MetricSpace V), Nonempty V ∧ DiscreteTopology V ∧ QuasiHomogeneous V ∧
    ∃ r : ℝ, 0 < r ∧ ∀ k v, W k v = true ↔ HasCut (atScale V r) k v

end GrowthInterval.Cheeger.MetricGeometry

namespace GrowthInterval.Dehn.CountableAlphabet

abbrev Words (α : Type*) := List (α × Bool)

abbrev Trace := List (Words ℕ × Words ℕ × Bool)

def value : Trace → FreeGroup ℕ
  | [] => 1
  | (u,r,b)::xs => FreeGroup.mk u * (if b then FreeGroup.mk r else (FreeGroup.mk r)⁻¹) *
      (FreeGroup.mk u)⁻¹ * value xs

def reports (S : Words ℕ → Bool) (w : Words ℕ) (k : ℕ) : Prop :=
  ∃ t : Trace, (t.all fun p => S p.2.1) = true ∧ value t = FreeGroup.mk w ∧ t.length = k

/-- All predicates inside the quantified lists use finite free reductions and
queries about membership of individual relator words. -/
def WordTest (S : Words ℕ → Bool) (g : ℕ → ℕ) : Prop :=
  (∀ (w : Words ℕ) n, w.length ≤ n → (∃ j, reports S w j) → ∃ j ≤ g n, reports S w j) ∧
  ∀ n k, k < g n → ∃ w : Words ℕ, w.length ≤ n ∧ (∃ j, reports S w j) ∧ ∀ j ≤ k, ¬ reports S w j

def FiniteModel (S : Words ℕ → Bool) : Prop :=
  FiniteTable.FiniteQuotientCode fun w : Words ℕ => ∃ k, reports S w k

end GrowthInterval.Dehn.CountableAlphabet

namespace GrowthInterval.Answer

open Dehn Dehn.FiniteTable Cheeger Cheeger.GraphCuts Cheeger.MetricGeometry Consistency

def Equivalent (f g : Rate) : Prop := AffineLE f g ∧ AffineLE g f

def positions (f : Rate) : Set ℕ := Set.range fun i : ℕ => i + Nat.log 2 (f (2^i) + 1)

noncomputable def count (A : Set ℕ) (t : ℕ) : ℕ := by classical exact Nat.count (· ∈ A) t

def deficit (A B : Set ℕ) : Prop := ∃ b : ℕ, ∀ t, count B t ≤ count A t + b

def below (f : Rate) := AffineLE f (fun n => 2^n)

def markTest (f : Rate) (t : ℕ) : Bool :=
  decide (∃ i : Fin (t+1), (i : ℕ) + Nat.log 2 (f (2^(i : ℕ)) + 1) = t)

def fromPositions (u : ℕ → ℕ) (n : ℕ) : ℕ := 2^(u (Nat.log 2 n) - Nat.log 2 n) - 1

/-- In the exponential initial segment comparison is a uniform one-sided
bound on prefix counts. Exactly the infinite sets in the powers-of-two cut occur. -/
def OrderDescription : Prop :=
  (∀ f g : Rate, below f → below g → (AffineLE f g ↔ deficit (positions f) (positions g))) ∧
  (∀ A : Set ℕ, A.Infinite → deficit A (Set.range (fun i : ℕ => 2^i)) →
    ∃ f : Rate, below f ∧ positions f = A) ∧
  ∀ f : Rate, below f ↔ deficit (positions f) (Set.range (fun i : ℕ => 2^i))

/-- Monotonicity makes the label constant on each mutual-domination class.
The two remaining laws are the join and meet laws on the quotient. -/
def ChainLabel {L : Type} [LinearOrder L] (H : Rate → L) : Prop :=
  ∀ f g, below f → below g →
    (AffineLE f g → H f ≤ H g) ∧
    H (f.pointwiseMax g) = max (H f) (H g) ∧ H (f.pointwiseMin g) = min (H f) (H g)

/-- A two-valued height exists. Every chain-valued lattice height identifies
two distinct comparable classes below exponential. -/
def ChainDescription : Prop :=
  (∃ H : Rate → Bool, ChainLabel H ∧ (∀ b, ∃ f, below f ∧ H f = b)) ∧
  ∀ (L : Type) [LinearOrder L] (H : Rate → L), ChainLabel H →
    ∃ f g, below f ∧ below g ∧ AffineLE f g ∧ ¬ AffineLE g f ∧ H f = H g

/-- Five realization criteria, in order: arbitrary presentations, finite
generating sets, finite presentations, finite generating sets of abstractly
finitely presented groups, and arbitrary presentations of those groups. -/
def DehnDescription : Prop := ∀ f : Rate,
  ((∃ (α : Type) (R : Set (FreeGroup α)) (g : Rate), IsDehnFunction R g ∧ Equivalent g f) ↔
    (∃ (d : ℕ) (S : Word d → Bool), Matches f (table S)) ∨
      ∃ (S : CountableAlphabet.Words ℕ → Bool) (g : Rate), CountableAlphabet.WordTest S g ∧ Equivalent g f) ∧
  ((∃ (d : ℕ) (R : Set (FreeGroup (Fin d))) (g : Rate), IsDehnFunction R g ∧ Equivalent g f) ↔
    ∃ (d : ℕ) (S : Word d → Bool), Matches f (table S)) ∧
  ((∃ (P : PresentationCode) (g : Rate), IsDehnFunction (relators P) g ∧ Equivalent g f) ↔
    ∃ e : ℕ, Matches f (numberTable e)) ∧
  ((∃ (d : ℕ) (R : Set (FreeGroup (Fin d))) (g : Rate),
      Group.IsFinitelyPresented (PresentedGroup R) ∧ IsDehnFunction R g ∧ Equivalent g f) ↔
    ∃ (d : ℕ) (S : Word d → Bool), HasFiniteModel S ∧ Matches f (table S)) ∧
  ((∃ (α : Type) (R : Set (FreeGroup α)) (g : Rate),
      Group.IsFinitelyPresented (PresentedGroup R) ∧ IsDehnFunction R g ∧ Equivalent g f) ↔
    (∃ (d : ℕ) (S : Word d → Bool), HasFiniteModel S ∧ Matches f (table S)) ∨
      ∃ (S : CountableAlphabet.Words ℕ → Bool) (g : Rate),
        CountableAlphabet.FiniteModel S ∧ CountableAlphabet.WordTest S g ∧ Equivalent g f)

/-- A Følner function records the least volume at each threshold. A reciprocal
volume profile records the largest integer threshold at each positive volume. -/
def cuts (useFolner : Bool) (g : Rate) : ℕ → ℕ → Bool :=
  if useFolner then Realization.folnerCuts g else Realization.volumeCuts g

/-- A numerical realization test for either natural-valued edge profile up
to affine comparison. The coordinate bounds are chosen once for all stages. -/
def CheegerDescription : Prop :=
  ∀ (f : Rate) (useFolner : Bool),
    (∃ g : Rate, Equivalent g f ∧ Geometric (cuts useFolner g)) ↔
      ∃ g : Rate, Equivalent g f ∧ cuts useFolner g 0 1 = true ∧
        ∃ b : ℕ → ℕ, ∀ n, FinitePass (cutTests (cuts useFolner g)) b n

/-- Finite formulas on representatives, the finest equivalence compatible with
an order-preserving map into a partial order, and the finite-observation obstruction. -/
def FiniteDescription : Prop :=
  (∀ (f : Rate) t, below f → (markTest f t = true ↔ t ∈ positions f)) ∧
  (∀ u : ℕ → ℕ, StrictMono u → deficit (Set.range u) (Set.range (fun i : ℕ => 2^i)) →
    ∃ f : Rate, below f ∧ f.toFun = fromPositions u ∧ positions f = Set.range u) ∧
  (∀ (L : Type) [PartialOrder L] (q : Rate → L),
    (∀ f g, below f → below g → AffineLE f g → q f ≤ q g) →
    ∀ f g, below f → below g → deficit (positions f) (positions g) →
      deficit (positions g) (positions f) → q f = q g) ∧
  ∀ (f g : Rate) (N : ℕ), below f → below g →
    ∃ h : Rate, below h ∧ (∀ n ≤ N, h n = f n) ∧ Equivalent h g

end GrowthInterval.Answer

open GrowthInterval.Answer

theorem main :
    OrderDescription ∧ ChainDescription ∧ DehnDescription ∧ CheegerDescription ∧ FiniteDescription := by
  sorry

end OMA.S_mo_429662
