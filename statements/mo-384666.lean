import Mathlib

/-!
# A four-colouring avoiding monochromatic ma + mb = nc + nd

Source: https://mathoverflow.net/questions/384666
Credit: @marcusbuffett

The question body asks whether an avoiding colouring exists for each pair of
coprime coefficients at least two. The product palette has four colours.
-/

namespace OMA.S_mo_384666

def Avoids (m n : ℕ) (colour : ℕ → Fin 2 × Bool) : Prop :=
  ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
    colour a = colour b → colour a = colour c → colour a = colour d →
    m * a + m * b ≠ n * c + n * d

theorem main : ∀ m n : ℕ, 2 ≤ m → 2 ≤ n → m.Coprime n →
    ∃ colour : ℕ → Fin 2 × Bool, Avoids m n colour := by
  sorry

end OMA.S_mo_384666
