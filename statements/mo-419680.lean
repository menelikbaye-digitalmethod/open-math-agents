import Mathlib

/-!
# A Hamiltonian decomposition of K₅
The question asks for examples of 4-regular graphs with Hamiltonian
decompositions. Labeling K₅ by ℤ/5ℤ, its edges split between the cycles
with steps ±1 and ±2. The bijectivity clauses show that each step traverses
all five vertices; the final clause shows the two undirected edge sets
are disjoint and together comprise all edges of K₅.

Source: https://mathoverflow.net/questions/419680
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_419680

theorem main : (∀ x : ZMod 5, Function.Bijective (fun k : ZMod 5 => x+k)) ∧
    (∀ x : ZMod 5, Function.Bijective (fun k : ZMod 5 => x+2*k)) ∧
    (∀ x y : ZMod 5, x ≠ y ↔
      ((y=x+1 ∨ y=x-1) ∧ ¬ (y=x+2 ∨ y=x-2)) ∨
      ((y=x+2 ∨ y=x-2) ∧ ¬ (y=x+1 ∨ y=x-1))) := by sorry

end OMA.S_mo_419680