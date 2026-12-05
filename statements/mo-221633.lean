import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Real.Basic
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Exact sliding weighted medians

Source: Bill Bradley, https://mathoverflow.net/questions/221633/weighted-median-filtering

The lower weighted median is the least value whose cumulative weight reaches half the
total. The two displayed inequalities in the post have incompatible complementary sides.
The definition below uses the conventional lower median, with ties and zero weights allowed.

Sort at most two windows' worth of occurrences, grouping consecutive ranks. Reversed positional
weights and group indicators are multiplied once per group. A coefficient gives the weight of
that group in a given window. Only the first group to cross the threshold is scanned.
The operation counters record scalar arithmetic in dense polynomial multiplication and
the number of group probes and individual occurrences examined during selection.
-/

open Polynomial
open scoped BigOperators

namespace OMA.S_mo_221633
noncomputable section

abbrev Poly := Polynomial ℝ

/-- Balanced arrays of exactly two to the height coefficients. -/
def Coeffs : ℕ → Type
  | 0 => ℝ
  | h+1 => Coeffs h × Coeffs h

def pack : (h : ℕ) → (ℕ → ℝ) → Coeffs h
  | 0, f => f 0
  | h+1, f => (pack h f, pack h (fun i => f (2^h+i)))

def decode : (h : ℕ) → Coeffs h → Poly
  | 0, a => C a
  | h+1, a => decode h a.1 + X^(2^h) * decode h a.2

def zipCoeffs (op : ℝ → ℝ → ℝ) : (h : ℕ) → Coeffs h → Coeffs h → Coeffs h
  | 0, a, b => op a b
  | h+1, a, b => (zipCoeffs op h a.1 b.1, zipCoeffs op h a.2 b.2)

/-- Three half-size products. The second component counts scalar additions,
subtractions and multiplications, including every entry of each vector operation. -/
def multiply : (h : ℕ) → Coeffs h → Coeffs h → Coeffs (h+1) × ℕ
  | 0, a, b => ((@HMul.hMul ℝ ℝ ℝ inferInstance a b, (0 : ℝ)), 1)
  | h+1, a, b =>
    let l := multiply h a.1 b.1
    let u := multiply h a.2 b.2
    let m := multiply h (zipCoeffs (·+·) h a.1 a.2) (zipCoeffs (·+·) h b.1 b.2)
    let cross := zipCoeffs (·-·) (h+1) (zipCoeffs (·-·) (h+1) m.1 l.1) u.1
    (((l.1.1, zipCoeffs (·+·) h l.1.2 cross.1),
      (zipCoeffs (·+·) h u.1.1 cross.2, u.1.2)), l.2+u.2+m.2+8*2^h)

def groupPoly (g : List ℕ) : Poly := (g.map (fun i => X^i)).sum

def weightPoly (k : ℕ) (w : ℕ → ℝ) : Poly :=
  ∑ q ∈ Finset.range k, monomial q (w (k-1-q))

/-- The dense output coefficient array. It is computed once per group and shared by all starts. -/
def groupTable (h k : ℕ) (w : ℕ → ℝ) (g : List ℕ) : Poly :=
  decode (h+1) (multiply h (pack h (groupPoly g).coeff) (pack h (weightPoly k w).coeff)).1

def charge (k t : ℕ) (w : ℕ → ℝ) (i : ℕ) : ℝ :=
  if t ≤ i ∧ i < t+k then w (i-t) else 0

def mass (f : ℕ → ℝ) (xs : List ℕ) : ℝ := (xs.map f).sum

def scan (f : ℕ → ℝ) : List ℕ → ℝ → Option ℕ × ℕ
  | [], _ => (none, 0)
  | i::is, target =>
    if target ≤ f i then (some i, 1)
    else let r := scan f is (target - f i)
         (r.1, r.2+1)

def chooseGroup (f : ℕ → ℝ) (table : List ℕ → ℝ) :
    List (List ℕ) → ℝ → Option ℕ × ℕ
  | [], _ => (none, 0)
  | g::gs, target =>
    if target ≤ table g then
      let r := scan f g target
      (r.1, r.2+1)
    else let r := chooseGroup f table gs (target - table g)
         (r.1, r.2+1)

def buckets : ℕ → ℕ → List ℕ → List (List ℕ)
  | 0, _, _ => []
  | count+1, width, xs => xs.take width :: buckets count width (xs.drop width)

def inOrder (x : ℕ → ℝ) (m : ℕ) : List ℕ :=
  (List.range m).mergeSort (fun i j => decide (x i ≤ x j))

def lowerMedian (x f : ℕ → ℝ) (indices : List ℕ) (target : ℝ) (v : ℝ) : Prop :=
  mass (fun i => if x i < v then f i else 0) indices < target ∧
  target ≤ mass (fun i => if x i ≤ v then f i else 0) indices

/-- For a padded block size 4^d, buckets have at most 3^d occurrences each. -/
def groupCount (d : ℕ) : ℕ := 2 * 4^d / 3^d + 1

def triangleWeight (t r i : ℕ) : ℤ :=
  if t ≤ i ∧ i ≤ t+2*r then (r+1 - ((i-(t+r)) + (t+r-i)) : ℕ) else 0

/-- Counts and sums of positions on the left and right halves of the window. -/
abbrev Moments := (ℤ × ℤ) × (ℤ × ℤ)

def moments (t r i : ℕ) : Moments :=
  if t ≤ i ∧ i ≤ t+r then ((1,i),(0,0))
  else if t+r < i ∧ i ≤ t+2*r then ((0,0),(1,i)) else 0

def readMoments (t r : ℕ) (z : Moments) : ℝ :=
  (((1-(t : ℤ))*z.1.1 + z.1.2 + ((t : ℤ)+2*r+1)*z.2.1 - z.2.2 : ℤ) : ℝ)

inductive RankTree : ℕ → Type
  | leaf (index : ℕ) (s : Moments) : RankTree 0
  | fork {h : ℕ} (left right : RankTree h) (s : Moments) : RankTree (h+1)

def totals {h : ℕ} : RankTree h → Moments
  | .leaf _ s | .fork _ _ s => s

def joinTree {h : ℕ} (l u : RankTree h) : RankTree (h+1) := .fork l u (totals l + totals u)

def positions {h : ℕ} : RankTree h → List ℕ
  | .leaf i _ => [i]
  | .fork l u _ => positions l ++ positions u

/-- F maps a sorted rank and its original data position to the leaf's four counters. -/
def consistent (F : ℕ → ℕ → Moments) : (h offset : ℕ) → RankTree h → Prop
  | 0, off, .leaf i s => s = F off i
  | h+1, off, .fork l u s => s = totals l + totals u ∧
    consistent F h off l ∧ consistent F h (off+2^h) u

def buildTree (F : ℕ → ℕ → Moments) (labels : ℕ → ℕ) : (h off : ℕ) → RankTree h
  | 0, off => .leaf (labels off) (F off (labels off))
  | h+1, off => joinTree (buildTree F labels h off) (buildTree F labels h (off+2^h))

def rankSearch (t r : ℕ) : (h : ℕ) → RankTree h → ℝ → ℕ × ℕ
  | 0, .leaf i _, _ => (i,0)
  | h+1, .fork l u _, target =>
    let leftMass := readMoments t r (totals l)
    let found := if target ≤ leftMass then rankSearch t r h l target
                 else rankSearch t r h u (target-leftMass)
    (found.1, found.2+1)

/-- A point update rebuilds the cached sums on one root-to-leaf path. -/
def rankWrite (rank : ℕ) (z : ℕ → Moments) : (h off : ℕ) → RankTree h → RankTree h × ℕ
  | 0, off, .leaf i s => (.leaf i (if off = rank then z i else s),0)
  | h+1, off, .fork l u _ =>
    if rank < off+2^h then
      let a := rankWrite rank z h off l
      (joinTree a.1 u, a.2+1)
    else
      let a := rankWrite rank z h (off+2^h) u
      (joinTree l a.1, a.2+1)

/-- Each window uses one probe per visited group and one per visited occurrence. The
polynomial products are shared across all windows in a block. The explicit block bound
beats a quadratic-in-window-width sweep by a geometric factor (3/4)^d. -/
theorem main :
    (∀ (h : ℕ) (a b : Coeffs h),
      decode (h+1) (multiply h a b).1 = decode h a * decode h b ∧
      (multiply h a b).2 + 8*2^h = 9*3^h) ∧
    (∀ (d k m t : ℕ) (x w : ℕ → ℝ), 0 < k → k ≤ 4^d → m ≤ 2*4^d → t+k ≤ m →
      (∀ j < k, 0 ≤ w j) → 0 < (∑ j ∈ Finset.range k, w j) →
      let gs := buckets (groupCount d) (3^d) (inOrder x m)
      let f := charge k t w
      let half := (∑ j ∈ Finset.range k, w j) / 2
      let table := fun g => (groupTable (2*d+1) k w g).coeff (t+k-1)
      let out := chooseGroup f table gs half
      ∃ i, out.1 = some i ∧ t ≤ i ∧ i < t+k ∧
        lowerMedian x f (List.range m) half (x i) ∧ out.2 ≤ groupCount d + 3^d) ∧
    (∀ d : ℕ, groupCount d * (9*3^(2*d+1)) + 4^d * (groupCount d + 3^d)
      ≤ 85 * 4^d * 3^d) ∧
    (∀ (t r i : ℕ), triangleWeight t r i =
      (if t ≤ i ∧ i ≤ t+r then (i : ℤ) + 1 - t else 0) +
      (if t+r < i ∧ i ≤ t+2*r then (t : ℤ) + 2*r + 1 - i else 0)) ∧
    (∀ (F : ℕ → ℕ → Moments) (labels : ℕ → ℕ) (h off : ℕ),
      consistent F h off (buildTree F labels h off)) ∧
    (∀ (t r h off : ℕ) (tree : RankTree h) (x : ℕ → ℝ) (a : ℝ),
      consistent (fun _ => moments t r) h off tree →
      (positions tree).Pairwise (fun i j => x i ≤ x j) → 0 < a →
      a ≤ mass (fun i => (triangleWeight t r i : ℝ)) (positions tree) →
      let answer := rankSearch t r h tree a
      lowerMedian x (fun i => (triangleWeight t r i : ℝ)) (positions tree) a (x answer.1) ∧
        answer.2 = h) ∧
    (∀ (h off rank : ℕ) (z : ℕ → Moments) (F : ℕ → ℕ → Moments) (tree : RankTree h),
      consistent F h off tree →
      let updated := rankWrite rank z h off tree
      consistent (fun p i => if p = rank then z i else F p i) h off updated.1 ∧
        positions updated.1 = positions tree ∧ updated.2 = h) ∧
    (∀ (t r i : ℕ), i ≠ t → i ≠ t+r+1 → i ≠ t+2*r+1 →
      moments (t+1) r i = moments t r i) := by
  sorry

end
end OMA.S_mo_221633
