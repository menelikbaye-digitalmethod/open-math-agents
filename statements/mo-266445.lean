import Mathlib

/-! # Global section of line bundle on anti-canonical rational surface
https://mathoverflow.net/questions/266445

Concrete Cox-coordinate existence witness, in the family of Hirzebruch surfaces F_n.
Coordinates x,y of the ruling have degree F; s,t have degrees S,S+nF.
The surface is the geometric quotient of the open Cox locus below by the two
scalings. The chosen divisor D=(x=0) is a single reduced ruling fiber (hence
its dual graph is a one-vertex tree of projective lines). The canonical class
is minus the sum of the four coordinate divisor classes. A polynomial of
weight F is an equivariant regular section of O(F); on a homogeneous
hypersurface its restriction is nonzero if it has a nonzero value there.
-/
namespace OMA.S_mo_266445
abbrev V := Fin 4 → ℂ
abbrev P := MvPolynomial (Fin 4) ℂ
def locus (v : V) : Prop := (v 0 ≠ 0 ∨ v 1 ≠ 0) ∧ (v 2 ≠ 0 ∨ v 3 ≠ 0)
noncomputable def scale (n : ℕ) (a b : ℂ) (v : V) : V :=
  ![a * v 0, a * v 1, b * v 2, a ^ n * b * v 3]
def weight (n i j : ℕ) (p : P) : Prop := ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → ∀ v : V,
  MvPolynomial.eval (scale n a b v) p = a ^ i * b ^ j * MvPolynomial.eval v p
/-- Intersection in the ordered basis (S,F). -/
def meet (n : ℕ) (d e : ℤ × ℤ) : ℤ := -(n : ℤ) * d.1 * e.1 + d.1 * e.2 + d.2 * e.1
def K (n : ℕ) : ℤ × ℤ := (-2, -((n : ℤ) + 2))
theorem main : ∃ (n : ℕ) (c h : P),
    1 ≤ meet n (K n) (K n) ∧ meet n (K n) (1,0) > 0 ∧
    0 ≤ meet n (0,1) (0,1) ∧ meet n (0,1) (0,1) + meet n (0,1) (K n) = -2 ∧
    c ≠ 0 ∧ weight n (n+2) 2 c ∧ weight n 1 0 h ∧
    ∃ v : V, locus v ∧ MvPolynomial.eval v c = 0 ∧ MvPolynomial.eval v h ≠ 0 := by sorry
end OMA.S_mo_266445
