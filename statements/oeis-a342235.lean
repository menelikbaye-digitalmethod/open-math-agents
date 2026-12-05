import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Coordination sequence of the tetrastix graph
Source: https://oeis.org/A342235 (Allan C. Wechsler, March 2021)
Credit: @NOELOO6

Take the induced cubic lattice graph on triples whose coordinates do not
all have the same parity. The coordination sequence counts vertices at
each graph distance from (1,0,0), the center used in the source entry.
-/
namespace OMA.S_oeis_a342235

abbrev Point := ℤ × ℤ × ℤ
def admissible (v : Point) := ¬(v.1%2=v.2.1%2 ∧ v.2.1%2=v.2.2%2)
abbrev Vertex := {v : Point // admissible v}

def unitStep (x y : ℤ) : Prop := x+1=y ∨ y+1=x
def near (p q : Point) : Prop :=
  (unitStep p.1 q.1 ∧ p.2.1=q.2.1 ∧ p.2.2=q.2.2) ∨
  (p.1=q.1 ∧ unitStep p.2.1 q.2.1 ∧ p.2.2=q.2.2) ∨
  (p.1=q.1 ∧ p.2.1=q.2.1 ∧ unitStep p.2.2 q.2.2)

def graph : SimpleGraph Vertex where
  Adj p q := near p.val q.val
  symm := by constructor; intro p q h; unfold near unitStep at *; omega
  loopless := by constructor; intro p; unfold near unitStep; omega

def center : Vertex := ⟨(1,0,0),by unfold admissible; decide⟩
noncomputable def a (n : ℕ) := Nat.card {p : Vertex // graph.dist center p=n}

theorem main : ∀ i : ℕ,
    (a (i+2) : ℤ)-2*(a (i+1) : ℤ)+a i=
      if i=0 then 5 else if i=1 then 8 else if i=2 then 6 else if i%2=1 then 4 else 8 := by
  sorry
end OMA.S_oeis_a342235
