import Mathlib

/-! # Mod m versions of the toric part of Tate modules
https://mathoverflow.net/questions/65135

We test the proposed identity on the split Tate curves over Q_p with parameter
p^n, in their Tate uniformization coordinates. For prime-to-p level m the two
coordinates record a root of unity and the exponent of an m-th root of the
parameter. Tame inertia translates the first coordinate by n times the tame
character times the second coordinate. The tame character runs through Z/m.
-/
namespace OMA.S_mo_65135
abbrev Tors (m : ℕ) := ZMod m × ZMod m
def inertia (m n : ℕ) (t : ZMod m) (x : Tors m) : Tors m :=
  (x.1 + n * t * x.2, x.2)
def fixed (m n : ℕ) : Set (Tors m) := {x | ∀ t, inertia m n t x = x}
def toric (m : ℕ) : Set (Tors m) := {x | x.2 = 0}
def weil (m : ℕ) (x y : Tors m) : ZMod m := x.1*y.2-x.2*y.1
def perp (m : ℕ) (s : Set (Tors m)) : Set (Tors m) := {x | ∀ y ∈ s, weil m x y = 0}
theorem main : ∀ p m n : ℕ, p.Prime → 1 < m → m.Coprime p → 0 < n →
  toric m = fixed m n ∩ perp m (fixed m n) := by sorry
end OMA.S_mo_65135
