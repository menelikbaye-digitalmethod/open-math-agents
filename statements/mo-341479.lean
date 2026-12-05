import Mathlib
/-! # Is there a notion of graph of bundles analogous to a graph of groups?
https://mathoverflow.net/questions/341479

We test the unrestricted colimit construction over the fixed base ℝ. Since every finite-rank real vector bundle over the contractible paracompact line is trivializable, we use global frames: arrows are matrices of continuous real functions, and composition is matrix multiplication. The graph is a span from rank 1 to ranks 1 and 0. Its pushout is equivalently the cokernel of the first leg (the leg to rank zero is unique).
-/
namespace OMA.S_mo_341479
abbrev R := C(ℝ, ℝ)
abbrev Hom (a b : ℕ) := Matrix (Fin b) (Fin a) R
/-- Does every such graph have a universal bundle? -/
theorem main : ∀ f : Hom 1 1, ∃ (n : ℕ) (q : Hom 1 n), q * f = 0 ∧ ∀ (k : ℕ) (g : Hom 1 k), g * f = 0 → ∃! h : Hom n k, h * q = g := by sorry
end OMA.S_mo_341479
