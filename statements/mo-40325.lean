import Mathlib
/-! # A question about centralizers in semi-simple groups
https://mathoverflow.net/questions/40325

Concrete counterexample candidate: the standard SO(3) inside SO(4) inside SL(4).
-/
namespace OMA.S_mo_40325
abbrev M := Matrix (Fin 4) (Fin 4) ℝ
def G : Set M := {x | x.det = 1}
def H : Set M := {x | x ∈ G ∧ x.transpose * x = 1}
def L : Set M := {x | x ∈ H ∧ ∀ i, x i 0 = if i = 0 then 1 else 0}
def Z (a b : Set M) := {x ∈ b | ∀ y ∈ a, x * y = y * x}
theorem main : IsCompact (Z L H) → IsCompact (Z H G) → IsCompact (Z L G) := by sorry
end OMA.S_mo_40325
