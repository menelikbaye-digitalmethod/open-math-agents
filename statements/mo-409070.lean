import Mathlib

/-!
# Can the absolute values of fixed-size minors be arbitrarily ordered?

Source: https://mathoverflow.net/questions/409070

Strictly increasing index maps list the selected rows and columns in their original order.
An injective natural-number rank specifies an arbitrary strict ordering of this finite set.
-/

namespace OMA.S_mo_409070

abbrev MinorIndex (m n r : ℕ) :=
  {i : Fin r → Fin m // StrictMono i} × {j : Fin r → Fin n // StrictMono j}

noncomputable def minorAbs {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (a : MinorIndex m n r) : ℝ := |(X.submatrix a.1.1 a.2.1).det|

theorem main :
    ∀ (m n r : ℕ), 0 < r → r ≤ m → r ≤ n →
      ∀ rank : MinorIndex m n r → ℕ, Function.Injective rank →
        ∃ X : Matrix (Fin m) (Fin n) ℝ,
          ∀ a b, rank a < rank b ↔ minorAbs X a < minorAbs X b := by sorry

end OMA.S_mo_409070
