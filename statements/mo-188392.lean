import Mathlib

/-!
# Why integer-grid subdivisions do not preserve the odd-path vertex-cover reduction
Source: https://mathoverflow.net/questions/188392
Credit: @RGerhardt-Pressmind
-/
namespace OMA.S_mo_188392
/-- Integer lattice walks, one unit horizontal or vertical step at a time. -/
inductive Walk : ℕ → ℤ → ℤ → ℤ → ℤ → Prop where
| nil (x y : ℤ) : Walk 0 x y x y
| step {m x y u v s t} : Walk m x y u v →
  ((s=u+1 ∧ t=v) ∨ (s=u-1 ∧ t=v) ∨ (t=v+1 ∧ s=u) ∨ (t=v-1 ∧ s=u)) →
  Walk (m+1) x y s t
/-- Minimum number of chosen internal vertices of a path with m+2 edges,
with fixed endpoint choices. Extend one edge at a time. -/
def cost : ℕ → Bool → Bool → ℕ
| 0, l, r => if l && r then 0 else 1
| k+1, l, r => if r then min (cost k l false) (1+cost k l true) else 1+cost k l true

theorem main :
(∀ (m : ℕ) (x y u v : ℤ), Walk m x y u v →
  (u+v-x-y-(m:ℤ)) % 2 = 0) ∧
(∀ k l r, cost (2*k) l r = k+(if l && r then 0 else 1) ∧
  cost (2*k+1) l r = k+1+(if l || r then 0 else 1)) := by
  sorry
end OMA.S_mo_188392
