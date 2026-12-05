import Mathlib

/-!
# Geometric description of a type A cluster algebra with universal coefficients
Source: https://mathoverflow.net/questions/380905

Label the vertices of the (n+3)-gon 0,...,n+2 in snake order: the even labels
run along one boundary chain in increasing order, the odd labels return along
the other chain in decreasing order. Thus (k,k+1), 1 ≤ k ≤ n, is the zig-zag
triangulation (triangles (i,i+1,i+2)). Up to rotating or reflecting the polygon
this numbering can be used from either end of a zig-zag. A dual diagonal can
be labeled by the two boundary edges starting at its endpoints in cyclic order.

In exponent coordinates for the free tropical semifield, formula (12.5) uses
the simple-coroot coordinates multiplied by the bipartite sign. The geometric
form is the product of generators crossing the seed diagonal, divided by its
own generator, raised to the sign. We allow either convention for the
bipartite signs, since the exponent identity works for any multiplier.
-/
namespace OMA.S_mo_380905

def key (n v : ℕ) := if v % 2 = 0 then v else 2*n+5-v

def between (a x b : ℕ) : Prop := min a b < x ∧ x < max a b

def cross (n k : ℕ) (p : ℕ × ℕ) : Prop :=
  Xor (between (key n k) (key n p.1) (key n (k+1)))
      (between (key n k) (key n p.2) (key n (k+1))) ∧
  p.1 ≠ k ∧ p.1 ≠ k+1 ∧ p.2 ≠ k ∧ p.2 ≠ k+1

abbrev Diag (n : ℕ) := {p : ℕ × ℕ // p.1 < p.2 ∧ p.2 ≤ n+2 ∧ p.2 ≠ p.1+2 ∧ p ≠ (0,1) ∧ p ≠ (n+1,n+2)}
abbrev Index (n : ℕ) := {k : ℕ // 1 ≤ k ∧ k ≤ n}
abbrev Seg (n : ℕ) := {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n}
abbrev Root (n : ℕ) := Index n ⊕ Seg n

def coord {n : ℕ} (r : Root n) (k : Index n) : ℤ := match r with
  | .inl i => if i.val = k.val then -1 else 0
  | .inr s => if s.val.1 ≤ k.val ∧ k.val ≤ s.val.2 then 1 else 0

open Classical in
theorem main : ∀ n : ℕ, ∃ e : Root n ≃ Diag n,
    (∀ i : Index n, (e (.inl i)).val = (i.val,i.val+1)) ∧
    (∀ (ε : Index n → ℤ) (k : Index n) (d : Diag n),
      ε k * coord (e.symm d) k = ε k * ((if cross n k.val d.val then (1 : ℤ) else 0) -
        (if d.val = (k.val,k.val+1) then 1 else 0))) := by sorry

end OMA.S_mo_380905
