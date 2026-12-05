import Mathlib

/-!
# Extremal row sums of a symmetric matrix with randomly marked edges
Source: https://mathoverflow.net/questions/290624
Credit: @ihor-sokoliuk

Represent the vertices as p disjoint pairs and q further vertices, with edges
the unordered pairs of distinct vertices. Each k-subset H of edges is equally
likely. Marked edges have value one, and each remaining edge has an independent
uniform value. The diagonal is zero as in the body of the question. Half-open
unit intervals give the same uniform law as closed intervals.

A matching exposes p independent coordinates x separately from the other
coordinates y. The theorem integrates all p at once. With upper=true it
computes P(max ≤ t), and with upper=false it computes P(min > t).
-/

namespace OMA.S_mo_290624

open MeasureTheory Set
open scoped ENNReal Classical
noncomputable section

abbrev Vertex (p q : ℕ) := Fin p ⊕ (Fin p ⊕ Fin q)
abbrev Edge (p q : ℕ) := Sym2 (Vertex p q)

def edges (p q : ℕ) : Finset (Edge p q) := Finset.univ.filter (fun e => ¬e.IsDiag)

def paired {p q : ℕ} (j : Fin p) : Edge p q := Sym2.mk (Sum.inl j) (Sum.inr (Sum.inl j))

def otherSum {p q : ℕ} (H : Finset (Edge p q)) (y : Edge p q → ℝ) (v : Vertex p q) : ℝ :=
  ∑ e ∈ edges p q \ Finset.univ.image (paired (q := q)), if v ∈ e then
    (if e ∈ H then 1 else y e) else 0

def rowSum {p q : ℕ} (H : Finset (Edge p q)) (y : Edge p q → ℝ) (x : Fin p → ℝ)
    (v : Vertex p q) : ℝ :=
  otherSum H y v + match v with
    | .inl j | .inr (.inl j) => if paired j ∈ H then 1 else x j
    | .inr (.inr _) => 0

def passes (upper : Bool) (t a : ℝ) : Prop := if upper then a ≤ t else t < a

def uniform01 : Measure ℝ := volume.restrict (Ioc 0 1)

def factor (upper fixed : Bool) (t a b : ℝ) : ℝ≥0∞ :=
  if fixed then
    if passes upper t (a+1) ∧ passes upper t (b+1) then 1 else 0
  else if upper then ENNReal.ofReal (min 1 (min (t-a) (t-b)))
  else ENNReal.ofReal (1 - max 0 (max (t-a) (t-b)))

/-- Average over all fixed edge sets and integrate the other edge coordinates.
The extra y coordinates on marked and paired edges are unused. -/
def average {p q : ℕ} (k : ℕ) (f : Finset (Edge p q) → (Edge p q → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  let marks := (edges p q).powersetCard k
  (∑ H ∈ marks, ∫⁻ y, f H y ∂Measure.pi (fun _ => uniform01)) / marks.card

theorem main :
    ∀ (p q k : ℕ), 0 < 2*p+q → k ≤ (edges p q).card → ∀ (upper : Bool) (t : ℝ),
      average (p:=p) (q:=q) k (fun H y =>
        Measure.pi (fun _ : Fin p => uniform01) {x | ∀ v, passes upper t (rowSum H y x v)}) =
      average k (fun H y =>
        if ∀ j : Fin q, passes upper t (otherSum H y (.inr (.inr j))) then
          ∏ j : Fin p, factor upper (decide (paired j ∈ H)) t
            (otherSum H y (.inl j)) (otherSum H y (.inr (.inl j)))
        else 0) := by
  sorry

end
end OMA.S_mo_290624

