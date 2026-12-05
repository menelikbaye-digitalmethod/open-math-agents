import Mathlib
/-! # Combinatorial identity involving the Coxeter numbers of root systems
https://mathoverflow.net/questions/38992

Classification presentation of the marked untwisted affine diagrams, restricted to marks > 1.
There are none in A. In B,D the fork side has size a+2 (size two denotes two isolated A1's).
In C the two sides have sizes a+1,b+1. For E the marking is the centre or a position
on one of the three arms (position zero is adjacent to the centre). F,G are ordered from the affine end.
-/
namespace OMA.S_mo_38992
inductive Mark where
 | Binter (a b : ℕ) | Bend (a : ℕ) | Cinter (a b : ℕ) | Dinter (a b : ℕ)
 | Ecentre (t : Fin 3) | Earm (t arm : Fin 3) (pos : Fin 6)
 | F (pos : Fin 4) | G (pos : Fin 2)
 deriving DecidableEq
def arms : Fin 3 → List ℕ := fun t => if t = 0 then [2,2,2] else if t = 1 then [1,3,3] else [1,2,5]
def centre (t : Fin 3) : ℕ := if t = 0 then 3 else if t = 1 then 4 else 6
def armLabels (m l : ℕ) := (List.range l).map fun i => m - (i+1)*(m/(l+1))
def starH (ls : List ℕ) : ℕ := match ls.insertionSort (· ≤ ·) with
 | [0,b,c] => b+c+2
 | [1,1,c] => 2*(c+2)
 | [1,2,2] => 12 | [1,2,3] => 18 | [1,2,4] => 30 | _ => 0
/-- Ordinary mark at a long deletion, comark at a short deletion. -/
def selectedLabel : Mark → ℕ
 | .Binter .. | .Dinter .. => 2
 | .Bend .. | .Cinter .. => 1
 | .Ecentre t => centre t
 | .Earm t a p => (armLabels (centre t) ((arms t)[a.val]!))[p.val]!
 | .F p => [2,3,2,1][p.val]!
 | .G p => [2,1][p.val]!
def eligible : Mark → Prop
 | .Earm t a p => p.val < (arms t)[a.val]! ∧ 1 < (armLabels (centre t) ((arms t)[a.val]!))[p.val]!
 | _ => True
def fork (a : ℕ) : List (ℕ × ℕ) := if a=0 then [(1,2),(1,2)] else [(1+1+2*a,2*((a+2)-1))]
/-- (Sum of inherited labels, Coxeter number) for the components after deletion.
For short deletions (B end, C interior, last two F nodes, last G node) use inherited comarks. -/
def parts : Mark → List (ℕ × ℕ)
 | .Binter a b => fork a ++ [(2*(b+1),2*(b+1))]
 | .Bend a => fork a
 | .Cinter a b => [(1+a,2*(a+1)),(1+b,2*(b+1))]
 | .Dinter a b => fork a ++ fork b
 | .Ecentre t => (arms t).map fun l => ((armLabels (centre t) l).sum,l+1)
 | .Earm t a p => let ls := arms t; let m := centre t; let labels := armLabels m (ls[a.val]!); let tail := labels.drop (p.val+1); (if tail.isEmpty then [] else [(tail.sum,tail.length+1)]) ++ [(m+(labels.take p.val).sum+((ls.eraseIdx a.val).map fun l => (armLabels m l).sum).sum,starH (ls.set a.val p.val))]
 | .F p => match p.val with
   | 0 => [(1,2),(3+4+2,6)] | 1 => [(1+2,3),(4+2,3)] | 2 => [(1+2+3,4),(1,2)] | _ => [(1+2+3+2,8)]
 | .G p => if p=0 then [(1,2),(3,2)] else [(1+2,3)]
def total (l : List (ℕ × ℕ)) : ℚ := (l.map fun (s,h) => (s:ℚ)/h).sum
theorem main : ∀ x : Mark, eligible x → total (parts x) = selectedLabel x := by sorry
end OMA.S_mo_38992
