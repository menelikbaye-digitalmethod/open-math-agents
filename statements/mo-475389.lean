import Mathlib
/-! # Decomposition of forms in an SU(4)-manifold
https://mathoverflow.net/questions/475389

A pointwise calculation in an arbitrary SU(4)-adapted orthonormal coframe,
with complex covectors zₐ = e₂ₐ + i e₂ₐ₊₁. A mask encodes an increasing exterior
basis word, and a list gives a sum of signed words. Coefficient arrays are
extended by zero on masks of other degrees.
-/
namespace OMA.S_mo_475389
abbrev Words := List (Nat × Int)
def bit (i : Nat) : Nat := 2^i
def word (i j : Nat) : Nat := bit i + bit j
def insertW (p : Nat × Int) : Words → Words
  | [] => [p]
  | q :: qs => if p.1 ≤ q.1 then p :: q :: qs else q :: insertW p qs
def sortW (l : Words) : Words := l.foldr insertW []
def scaleW (c : Int) (l : Words) : Words := l.map fun (m,d) => (m,c*d)
/-- Exterior product, with the sign counted by inversions. -/
def wedge (l r : Words) : Words := l.flatMap fun (m,c) => r.filterMap fun (n,d) =>
  if m &&& n != 0 then none else
    let k := ((List.range 8).flatMap fun i => (List.range i).filter fun j => m.testBit i && n.testBit j).length
    some (m+n,c*d*(-1)^k)
def omega : Words := (List.range 4).map fun a => (word (2*a) (2*a+1),1)
def rePair (a b : Nat) : Words := [(word (2*a) (2*b),1),(word (2*a+1) (2*b+1),-1)]
def imPair (a b : Nat) : Words := [(word (2*a) (2*b+1),1),(word (2*a+1) (2*b),1)]
def reOmega : Words := wedge (rePair 0 1) (rePair 2 3) ++ scaleW (-1) (wedge (imPair 0 1) (imPair 2 3))
def imOmega : Words := wedge (rePair 0 1) (imPair 2 3) ++ wedge (imPair 0 1) (rePair 2 3)
/-- The Cayley form ω²/2 + Re Ω, listing each of the six pairwise
products in ω²/2 once. -/
def phi : Words := ((List.range 4).flatMap fun b => (List.range b).map fun a =>
  (word (2*a) (2*a+1) + word (2*b) (2*b+1), (1 : Int))) ++ reOmega
/-- Infinitesimal action of the elementary plane rotation eᵢ ↦ eⱼ, eⱼ ↦ −eᵢ. -/
def rot (i j : Fin 8) : Words :=
  let l := phi.filterMap fun (m,c) =>
    if m.testBit i == m.testBit j then none else
    let k := ((List.range 8).filter fun t => i.val < t && t < j.val && m.testBit t).length
    some (m ^^^ bit i.val ^^^ bit j.val, c * (if m.testBit i then 1 else -1) * (-1)^k)
  sortW l
def arr (l : Words) (m : Fin 256) : ℝ := ((l.map fun p => if p.1 = m.val then p.2 else 0).sum : Int)
/-- Λ⁴₇, characterized as the tangent space to the orthogonal orbit of Φ;
plane rotations span the skew endomorphisms. -/
def seven : Submodule ℝ (Fin 256 → ℝ) := Submodule.span ℝ {v | ∃ i j : Fin 8, i < j ∧ v = arr (rot i j)}
/-- For each (b,c,d) with {b,c,d}={1,2,3} and c<d, put ε=sgn(b,c,d).
The six generators besides Im Ω are ω wedged with Re(z₀∧z_b − ε z_c∧z_d)
and Im(z₀∧z_b + ε z_c∧z_d). -/
def generators : List Words := sortW imOmega ::
  ([(1,2,3,(1 : Int)),(2,1,3,-1),(3,1,2,1)] : List (Nat × Nat × Nat × Int)).flatMap
    (fun (b,c,d,s) => [sortW (wedge omega (rePair 0 b ++ scaleW (-s) (rePair c d))),
                      sortW (wedge omega (imPair 0 b ++ scaleW s (imPair c d)))])
theorem main : seven = Submodule.span ℝ (arr '' {l | l ∈ generators}) := by sorry
end OMA.S_mo_475389
