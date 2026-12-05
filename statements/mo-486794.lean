import Mathlib

/-! # Q-equivalence of skew semistandard tableaux under jeu-de-taquin slides
https://mathoverflow.net/questions/486794 -/
namespace OMA.S_mo_486794
abbrev Cell := ℕ × ℕ
abbrev Filling := Cell → ℕ
def east (p : Cell) : Cell := (p.1,p.2+1)
def south (p : Cell) : Cell := (p.1+1,p.2)
def inside (l : List ℕ) (p : Cell) : Bool := p.2 < l[p.1]?.getD 0
def skew (l m : List ℕ) (p : Cell) : Bool := inside l p && !inside m p
def SS (a : Cell → Bool) (t : Filling) : Prop := ∀ p, a p = true →
  (a (east p) = true → t p ≤ t (east p)) ∧ (a (south p) = true → t p < t (south p))
def word (l : List ℕ) (a : Cell → Bool) (t : Filling) : List ℕ :=
  (List.range l.length).reverse.flatMap fun i => ((List.range (l[i]?.getD 0)).filter fun j => a (i,j)).map fun j => t (i,j)
/-- Bump the first letter strictly greater than x. -/
def bump (x : ℕ) : List ℕ → List ℕ × Option ℕ
  | [] => ([x],none)
  | y::ys => if x < y then (x::ys,some y) else let b := bump x ys; (y::b.1,b.2)
/-- Insert into rows, returning the row index of the new box. -/
def insertRow (x : ℕ) : List (List ℕ) → List (List ℕ) × ℕ
  | [] => ([[x]],0)
  | r::rs => let b := bump x r; match b.2 with
    | none => (b.1::rs,0)
    | some y => let v := insertRow y rs; (b.1::v.1,v.2+1)
/-- Encode the standard recording tableau by the row containing each consecutive label. -/
def recordFrom (rs : List (List ℕ)) : List ℕ → List ℕ
  | [] => []
  | x::xs => let b := insertRow x rs; b.2 :: recordFrom b.1 xs
/-- The inward route, including initial and final holes. -/
def route (a : Cell → Bool) (t : Filling) (p : Cell) : ℕ → List Cell
  | 0 => [p]
  | n+1 => if a (south p) && (!a (east p) || decide (t (south p) ≤ t (east p))) then p :: route a t (south p) n
    else if a (east p) then p :: route a t (east p) n else [p]
def shifted (t : Filling) : List Cell → Filling
  | p::q::ps => fun x => if x = p then t q else shifted t (q::ps) x
  | _ => t
def afterShape (a : Cell → Bool) (c last : Cell) (p : Cell) : Bool := (a p || decide (p = c)) && decide (p ≠ last)
/-- Identical routes, or a single east-south versus south-east corner. -/
def near (r s : List Cell) : Prop := r = s ∨ ∃ u v : List Cell, ∃ p : Cell,
  (r = u ++ [east p] ++ v ∧ s = u ++ [south p] ++ v) ∨
  (s = u ++ [east p] ++ v ∧ r = u ++ [south p] ++ v)
theorem main : ∀ (l m : List ℕ), l.Pairwise (· ≥ ·) → m.Pairwise (· ≥ ·) →
  (∀ i : ℕ, m[i]?.getD 0 ≤ l[i]?.getD 0) → ∀ (t h : Filling) (c : Cell),
  inside m c = true → inside m (east c) = false → inside m (south c) = false →
  SS (skew l m) t → SS (skew l m) h →
  recordFrom [] (word l (skew l m) t) = recordFrom [] (word l (skew l m) h) →
  let a := skew l m
  let r := route a t c (l.length+l.sum)
  let s := route a h c (l.length+l.sum)
  let b := afterShape a c (r.getLastD c)
  let d := afterShape a c (s.getLastD c)
  b = d ∧ recordFrom [] (word l b (shifted t r)) = recordFrom [] (word l d (shifted h s)) ∧ near r s := by sorry
end OMA.S_mo_486794
