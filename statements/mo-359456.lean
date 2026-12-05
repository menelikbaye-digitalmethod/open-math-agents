import Mathlib

/-! # Convergence of a spectral sequence of a double complex
https://mathoverflow.net/questions/359456

Use the double complex of abelian groups supported on two diagonals:
there is a copy of ℤ at each (-n,n+1) and each (-n-1,n+1), n ≥ 0.
From the first diagonal the horizontal maps are the identity, and the
vertical maps are multiplication by -3 when the target exists. All maps
out of the second diagonal vanish, so the bicomplex identities hold.
The product totalization is P → P in degrees 1,0 with differential d.
The offset b in cols is 0 in degree 1 and 1 in degree 0.
-/
namespace OMA.S_mo_359456
abbrev P := ℕ → ℤ

def d : P →+ P where
  toFun x n := x n - 3 * x (n+1)
  map_zero' := by ext; simp
  map_add' x y := by ext n; simp; ring

def cols (b : ℕ) (k : ℤ) : AddSubgroup P where
  carrier := {x | ∀ n : ℕ, k < -(n : ℤ) - b → x n = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy n hn; simp [hx n hn, hy n hn]
  neg_mem' := by intro x hx n hn; simp [hx n hn]

abbrev H := P ⧸ d.range

def homCols (k : ℤ) : AddSubgroup H := (cols 1 k).map (QuotientAddGroup.mk' d.range)

theorem main : (∀ b : ℕ, (⨆ k : ℤ, cols b k) = ⊤ ∧ (⨅ k : ℤ, cols b k) = ⊥) ∧
    (⨆ k : ℤ, homCols k) = ⊤ ∧ (⨅ k : ℤ, homCols k) ≠ ⊥ := by sorry
end OMA.S_mo_359456
