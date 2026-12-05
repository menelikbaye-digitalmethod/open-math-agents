import Mathlib
/-! # Finding non-commutative finite-dimensional hypersurface algebras
https://mathoverflow.net/questions/393302 -/
namespace OMA.S_mo_393302
/-- Evaluation of words in the two generators. -/
def word {A : Type*} [Monoid A] (x y : A) (w : List Bool) : A :=
  (w.map (fun b => if b then x else y)).prod
/-- The family xy - y^d x is magical. Universal form: in every algebra generated
by x,y with the indicated relations (in particular the presented algebra),
all words of length at least 2n vanish and the algebra is finite dimensional. -/
theorem main : ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] (x y : A) (d n : ℕ), 1 ≤ d → 2 ≤ n → x^n = 0 → y^n = 0 → x*y = y^d*x → Submodule.span K (Set.range (word x y)) = ⊤ → Module.Finite K A ∧ ∀ w : List Bool, 2*n ≤ w.length → word x y w = 0 := by sorry
end OMA.S_mo_393302
