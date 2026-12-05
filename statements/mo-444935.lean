import Mathlib
/-! # A generic lower bound for basis computation in finite Abelian groups
https://mathoverflow.net/questions/444935

Equality decision trees may compare *arbitrary* integer linear combinations of the two input handles. A generic computation producing q further handles needs at most (q+3)^2 comparisons (even testing every pair, including the identity). Fixing random coins gives deterministic trees. We bound success even for just the necessary short basis vector: killed by p and outside pG in C_(p²) × C_p. -/
namespace OMA.S_mo_444935
abbrev Word := ℤ × ℤ
def value (p : ℕ) (s : ZMod p) (w : Word) : ZMod (p^2) × ZMod p :=
  (w.1 + w.2 * (s.val : ℤ), w.2)
inductive Tree where
| out (w : Word)
| test (u v : Word) (yes no : Tree)
def Tree.depth : Tree → ℕ
| .out _ => 0
| .test _ _ y n => max y.depth n.depth + 1
def Tree.run (p : ℕ) (s : ZMod p) : Tree → Word
| .out w => w
| .test u v y n => if value p s u = value p s v then y.run p s else n.run p s
noncomputable def wins (p : ℕ) [Fact p.Prime] (t : Tree) : Finset (ZMod p) := by
  classical
  exact Finset.univ.filter fun s => let g := value p s (t.run p s); p • g = 0 ∧ g.2 ≠ 0
 theorem main : ∀ (p : ℕ) [Fact p.Prime] (t : Tree), (wins p t).card ≤ t.depth + 1 := by sorry
end OMA.S_mo_444935
