import Mathlib

namespace OMA.S_mo_471242
abbrev I := Fin 8

-- Standard Cayley four-form in indices 0,...,7.
def terms : List (List Nat × Int) :=
  [([0,1,2,3],1), ([0,1,4,5],1), ([0,1,6,7],1), ([0,2,4,6],1),
   ([0,2,5,7],-1), ([0,3,4,7],-1), ([0,3,5,6],-1),
   ([4,5,6,7],1), ([2,3,6,7],1), ([2,3,4,5],1), ([1,3,5,7],1),
   ([1,3,4,6],-1), ([1,2,5,6],-1), ([1,2,4,7],-1)]
def inversions : List Nat → Nat
  | [] => 0
  | a :: l => (l.filter (· < a)).length + inversions l
def sign (l : List Nat) : Int := if inversions l % 2 = 0 then 1 else -1
def ins (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: ins a l
def sort : List Nat → List Nat
  | [] => []
  | a :: l => ins a (sort l)
def phi (l : List Nat) : Int := sign l * ((terms.lookup (sort l)).getD 0)
def comp (l : List Nat) : List Nat := (List.range 8).filter (!l.contains ·)
-- One representative from each complementary pair of four-indices.
def reps : List (List Nat) :=
  (List.range 8).flatMap fun a => (List.range 8).flatMap fun b =>
    (List.range 8).filterMap fun c =>
      if 0 < a ∧ a < b ∧ b < c then some [0,a,b,c] else none
abbrev Q := Fin 35
def idx (q : Q) : List Nat := reps[q.val]!
def insertAction (i j : I) (l : List Nat) : Int :=
  if l.contains i.val then phi (l.map (fun k => if k = i.val then j.val else k)) else 0
-- Twice the self-dual projection of the action of a matrix unit on Φ.
def C (i j : I) (q : Q) : Int :=
  let l := idx q
  insertAction i j l + sign (l ++ comp l) * insertAction i j (comp l)
def cayley (q : Q) : ℝ := phi (idx q)
def pairing (u v : Q → ℝ) : ℝ := ∑ q, u q * v q
-- The 27 is the orthogonal complement of the scaling line and the
-- infinitesimal SO(8) orbit, inside the self-dual four-forms.
def is27 (u : Q → ℝ) : Prop :=
  pairing cayley u = 0 ∧ ∀ i j, pairing (fun q => (C i j q : ℝ) - C j i q) u = 0
noncomputable def differentialPlus (A : Matrix I I ℝ) (q : Q) : ℝ :=
  (∑ i, ∑ j, A i j * (C i j q : ℝ)) / 2

/-- A question in Spin(7) geometry
https://mathoverflow.net/questions/471242

Pointwise algebraic form of the claimed vanishing. Write a three-form of
8-type as `ι_X Φ`. In a Cayley frame `A` is the arbitrary covariant derivative
of `X`. Parallelness of `Φ` gives `d(ι_X Φ) = L_X Φ`, the action of `A` on
its four slots. `differentialPlus` is its self-dual projection. Its pairing
with every vector in the 27 is zero, i.e. its 27-component vanishes.
The statement is pointwise, so applies on every torsion-free Spin(7)
manifold; compactness is unnecessary. -/
theorem main : ∀ (A : Matrix I I ℝ) (u : Q → ℝ), is27 u → pairing (differentialPlus A) u = 0 := by sorry
end OMA.S_mo_471242
