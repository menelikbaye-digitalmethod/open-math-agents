import FormalConjectures.Wikipedia.Hall

/-!
# Weak Hall conjecture from Hall's original conjecture

The target is the weak Hall conjecture: for every `ε > 0` there is `C > 0` with
`|y^2 - x^3| > C |x|^(1/2 - ε)` whenever `y^2 ≠ x^3`. `H2` is Hall's original conjecture with the
exponent `1/2`. `H1` is the bridge: keep the constant `min C (1/2)`; for `x ≠ 0` we have `|x| ≥ 1`,
so `|x|^(1/2 - ε) ≤ |x|^(1/2)`; for `x = 0` we have `y ≠ 0`, so `|y^2| ≥ 1 > 1/2 ≥ C' · 0^e`.
-/

-- Credit: @dogaozden

namespace OMA.R_Hall_weak_hall_conjecture_R1

/-- Bridge: Hall's exponent-`1/2` conjecture implies every weaker exponent `1/2 - ε`. -/
def H1 : Prop :=
  Hall.HallConjectureExp 2⁻¹ → ∀ ε : ℝ, ε > 0 → Hall.HallConjectureExp (2⁻¹ - ε)

/-- Hall's original conjecture: `|y^2 - x^3| > C |x|^(1/2)` for some `C > 0`. -/
def H2 : Prop :=
  Hall.HallConjectureExp 2⁻¹

theorem main : H1 → H2 → type_of% @Hall.weak_hall_conjecture := fun h1 h2 => h1 h2

end OMA.R_Hall_weak_hall_conjecture_R1
