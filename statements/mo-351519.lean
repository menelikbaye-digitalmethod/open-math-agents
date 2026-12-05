import Mathlib

/-!
# The exact number of directed vertex cuts in noncrossing layered graphs
Source: https://mathoverflow.net/questions/351519
Credit: @Venkat-RJ (Venkateshwar Reddy Jambula, with Codex assistance).

The Lviv Scottish Book posted a layered-graph version of Vladislav Shapiro’s
problem. Edges run between consecutive layers. Cutting a vertex deletes either
all outgoing or all incoming edges. Only edges from marked to unmarked vertices
need to be removed. In a strip we index these two sets of endpoints by horizontal
rank. Sorting by the first rank, with ties sorted by the second rank, gives
nondecreasing second ranks as well: an inversion would be an interior crossing.
Conversely every ordered strip is realizable by straight segments. A layer's
population is (number marked, number unmarked). A cut affects only one strip.

The worst case is in cut operations. The initial edge set counts as one additional
state in the source's sequence-length convention. The theorem also supplies a
minimum plan for every instance and a quadratic bound on its edge-list inspections
once the horizontal orders are known. scanBudget charges for two complete list
scans in each step of solve.
-/

namespace OMA.S_mo_351519

def score (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | b :: bs => min a b + score (b - min a b) bs

abbrev Population := ℕ × ℕ

abbrev Edge := ℕ × ℕ

abbrev Cut := ℕ ⊕ ℕ

def Precedes (a b : Edge) : Prop := a.1 ≤ b.1 ∧ a.2 ≤ b.2

def Covers (cs : Finset Cut) (xs : List Edge) : Prop :=
  ∀ e ∈ xs, Sum.inl e.1 ∈ cs ∨ Sum.inr e.2 ∈ cs

def remainder (e : Edge) (es : List Edge) :=
  es.filter fun f => decide (f.1 ≠ e.1 ∧ f.2 ≠ e.2)

def chosen (e : Edge) (es : List Edge) : Cut :=
  if es.any (fun f => decide (f.1=e.1 ∧ f.2≠e.2)) then .inl e.1 else .inr e.2

def solve : List Edge → Finset Cut × List Edge
  | [] => (∅,[])
  | e :: es =>
    let r := solve (remainder e es)
    (insert (chosen e es) r.1,e :: r.2)
termination_by xs => xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

inductive Diagram : Population → List Population → Type where
  | nil (p) : Diagram p []
  | cons {p q ps} (es : List Edge) (ordered : es.Pairwise Precedes)
      (within : ∀ e ∈ es, e.1 < p.1 ∧ e.2 < q.2) (tail : Diagram q ps) : Diagram p (q::ps)

abbrev Plan := List (Finset Cut)

def successful {p ps} : Diagram p ps → Plan → Prop
  | .nil _, cs => cs = []
  | .cons _ _ _ _, [] => False
  | .cons es _ _ t, c :: cs => Covers c es ∧ successful t cs

def plan {p ps} : Diagram p ps → Plan
  | .nil _ => []
  | .cons es _ _ t => (solve es).1 :: plan t

def count (cs : Plan) : ℕ := (cs.map Finset.card).sum

def scanBudget : List Edge → ℕ
  | [] => 0
  | e :: es => 2*(es.length+1) + scanBudget (remainder e es)
termination_by xs => xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

def Minimum {p ps} (g : Diagram p ps) (k : ℕ) : Prop :=
  IsLeast {u | ∃ cs, successful g cs ∧ count cs = u} k

theorem main :
    (∀ n ns, IsGreatest {k | ∃ p ps, p.1+p.2=n ∧
      ps.map (fun q : Population => q.1+q.2)=ns ∧ ∃ g : Diagram p ps, Minimum g k}
      (score n ns)) ∧
    (∀ {p ps} (g : Diagram p ps), successful g (plan g) ∧ Minimum g (count (plan g))) ∧
    (∀ xs, scanBudget xs ≤ xs.length*(xs.length+1)) := by
  sorry

end OMA.S_mo_351519
