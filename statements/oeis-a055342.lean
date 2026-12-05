import Mathlib

/-!
# A generating function for four-leaf mobiles
Mathar's conjecture for unlabeled rooted trees with cyclically ordered children
at each vertex, https://oeis.org/A055342. Rotations preserve cyclic order.
-/
namespace OMA.S_oeis_a055342

inductive Tree where
  | node (children : List Tree)

mutual
  def counts : Tree → ℕ × ℕ
    | .node [] => (1,1)
    | .node (t::ts) => (1+(counts t).1+(forest ts).1, (counts t).2+(forest ts).2)
  def forest : List Tree → ℕ × ℕ
    | [] => (0,0)
    | t::ts => ((counts t).1+(forest ts).1, (counts t).2+(forest ts).2)
end

inductive Same : Tree → Tree → Prop where
  | refl (t) : Same t t
  | symm {s t} : Same s t → Same t s
  | trans {s t u} : Same s t → Same t u → Same s u
  | rotate (us vs) : Same (.node (us++vs)) (.node (vs++us))
  | child (us vs) {s t} : Same s t → Same (.node (us++s::vs)) (.node (us++t::vs))

def mobileSetoid : Setoid Tree where
  r := Same
  iseqv := ⟨Same.refl, Same.symm, Same.trans⟩

noncomputable def a (n : ℕ) : ℤ :=
  (({q : Quotient mobileSetoid | ∃ t : Tree, q = Quotient.mk _ t ∧ counts t = (n,4)} :
    Set (Quotient mobileSetoid)).ncard : ℕ)

def num : List ℤ := [0,0,0,0,0,-1,-1,-5,-6,-9,-5,-2,-2,0,1]

def den : List ℤ := [-1, 3, -1, -4, 3, -1, 3, 0, -3, 1, -3, 4, 1, -3, 1]

theorem main : ∀ n : ℕ, ((List.range (n+1)).map fun j =>
    den[j]?.getD 0 * a (n-j)).sum = num[n]?.getD 0 := by
  sorry

end OMA.S_oeis_a055342
