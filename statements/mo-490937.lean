import Mathlib

/-!
# Colored Schröder paths and a height-dependent continued fraction

Source: https://mathoverflow.net/questions/490937 (Mikhail Kurkov).
The first-return tree encodes horizontal steps and matched up/down steps.
Peak and valley tests discard horizontal steps. Each peak contributes all
slots below its height, and valleys identify slots below their heights.
The signed sum and the nonnegative cardinality versions are both stated.
-/
namespace OMA.S_mo_490937
open Finset PowerSeries
noncomputable section

/-- Unique first-return representation of a nonnegative excursion. -/
inductive Path where
  | empty
  | level (tail : Path)
  | arch (inside tail : Path)
  deriving DecidableEq, Repr

namespace Path

def size : Path → ℕ
  | .empty => 0
  | .level t => t.size+1
  | .arch u t => u.size+t.size+1

def rises : Path → ℕ
  | .empty => 0
  | .level t => t.rises
  | .arch u t => u.rises+t.rises+1

def vertical : Path → Bool
  | .empty => false
  | .level t => t.vertical
  | .arch _ _ => true

def levels (h : ℕ) : Path → Multiset ℕ
  | .empty => 0
  | .level t => h ::ₘ t.levels h
  | .arch u t => u.levels (h+1)+t.levels h

def upSteps (h : ℕ) : Path → Multiset ℕ
  | .empty => 0
  | .level t => t.upSteps h
  | .arch u t => h ::ₘ (u.upSteps (h+1)+t.upSteps h)

def peaks (h : ℕ) : Path → Multiset ℕ
  | .empty => 0
  | .level t => t.peaks h
  | .arch u t => (if u.vertical then u.peaks (h+1) else {h+1})+t.peaks h

def valleys (h : ℕ) : Path → Multiset ℕ
  | .empty => 0
  | .level t => t.valleys h
  | .arch u t => u.valleys (h+1)+t.valleys h+(if t.vertical then {h} else 0)
end Path

/-- All height slots in a multiset of peak or valley prefixes. -/
def slots (a : Multiset ℕ) : Multiset ℕ := a.bind Multiset.range

abbrev joinPath (p : Path × Path) := Path.arch p.1 p.2

/-- Every first-return split by the semilength of the enclosed excursion. -/
def family (n : ℕ) : Finset Path :=
  match n with
  | 0 => {.empty}
  | n+1 => (family n).image Path.level ∪
    univ.biUnion (fun i : Fin (n+1) =>
      ((family i.val) ×ˢ (family (n-i.val))).image joinPath)
termination_by n
decreasing_by all_goals omega

def peakWeight (f g : ℕ → ℤ) (p : Path) : ℤ :=
  ((p.levels 0).map f).prod * (((slots (p.peaks 0)-slots (p.valleys 0)).map g).prod)

inductive Step where
  | up | down | flat
  deriving DecidableEq, Repr

def Path.word : Path → List Step
  | .empty => []
  | .level t => .flat :: t.word
  | .arch u t => .up :: (u.word ++ .down :: t.word)

def displacement (w : List Step) : ℕ :=
  (w.map (fun s => if s=Step.flat then 2 else 1)).sum

/-- A raw word is a nonnegative path from height h to zero. A down-step
from zero is excluded by the positive-height condition. -/
def returns : ℕ → List Step → Prop
  | h, [] => h=0
  | h, .flat::w => returns h w
  | h, .up::w => returns (h+1) w
  | h, .down::w => ∃ j, h=j+1 ∧ returns j w

abbrev R := Polynomial ℤ
abbrev Series := PowerSeries R

def levelCoeff (f : ℕ → ℤ) (h : ℕ) : R := Polynomial.C (f h)
def archCoeff (g : ℕ → ℤ) (h : ℕ) : R := Polynomial.C (g h)*Polynomial.X

def denom (f g : ℕ → ℤ) (h : ℕ) (tail : Series) : Series :=
  1-X*(C (levelCoeff f h)+C (archCoeff g h)*tail)

/-- The finite continued fraction with d levels and a unit terminal tail. -/
def fraction (f g : ℕ → ℤ) : ℕ → ℕ → Series
  | 0,_ => 1
  | d+1,h => invOfUnit (denom f g h (fraction f g d (h+1))) 1

def pathCount (f g : ℕ → ℤ) (n k : ℕ) : ℤ :=
  ∑ p ∈ (family n).filter (fun p => p.rises=k), peakWeight f g p

/-- Independently choose one member of each finite palette, including empty palettes. -/
def Choices : List ℕ → Type
  | [] => PUnit
  | n::t => Fin n × Choices t

instance paletteFintype (a : List ℕ) : Fintype (Choices a) :=
  match a with
  | [] => inferInstanceAs (Fintype PUnit)
  | n::t => @instFintypeProd _ _ (Fin.fintype n) (paletteFintype t)

def palettes (f g : ℕ → ℕ) (p : Path) : Multiset ℕ :=
  (p.levels 0).map f+(slots (p.peaks 0)-slots (p.valleys 0)).map g

abbrev Colored (f g : ℕ → ℕ) (n k : ℕ) :=
  Σ p : ↥((family n).filter (fun p => p.rises=k)), Choices (palettes f g p.val).toList

theorem main :
    (∀ p n, p ∈ family n ↔ p.size=n) ∧
    (∀ w, returns 0 w ↔ ∃! p : Path, p.word=w) ∧
    (∀ p : Path, displacement p.word=2*p.size ∧ p.word.length=p.size+p.rises) ∧
    (∀ (f g : ℕ → ℤ) (n k d : ℕ), n≤d →
      (PowerSeries.coeff n (fraction f g d 0)).coeff k = pathCount f g n k) ∧
    (∀ (f g : ℕ → ℕ) (n k d : ℕ), n≤d →
      (PowerSeries.coeff n (fraction (fun h => (f h:ℤ)) (fun h => (g h:ℤ)) d 0)).coeff k =
        (Fintype.card (Colored f g n k):ℤ)) := by
  sorry

end
end OMA.S_mo_490937
