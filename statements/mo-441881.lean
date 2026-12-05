import Mathlib

/-!
# The Catalan recursion

The question asks for the number of admissible quotient algebras of a tree quiver, and notes that the
linearly oriented quiver of type `Aₙ` gives the Catalan numbers. Formalized here: the recursion those
numbers satisfy: `C(n + 1) = ∑_{i ≤ n} C(i)·C(n - i)`.

Source: https://mathoverflow.net/questions/441881
-/

namespace OMA.S_mo_441881

theorem main : ∀ n : ℕ, catalan (n + 1) = ∑ i : Fin n.succ, catalan i * catalan (n - i) := by
  sorry

end OMA.S_mo_441881
