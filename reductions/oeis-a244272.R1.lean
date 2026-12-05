import OMAStatements.S_oeis_a244272
import Mathlib

/-! The growth `M(n) → ∞` follows from the asymptotic `M(n) ~ (e^γ / log 2) log n`, since the
right-hand side tends to infinity. `H2` is the asymptotic; `H1` is the bridge to `M → ∞`. -/

-- Credit: @dogaozden

namespace OMA.R_oeis_a244272_R1
open OMA.S_oeis_a244272 Asymptotics Filter

/-- Bridge: Lenstra's asymptotic for `M` forces `M(n) → ∞`. -/
def H1 : Prop :=
  ((fun n : ℕ => (M n : ℝ)) ~[atTop]
      (fun n : ℕ => Real.exp Real.eulerMascheroniConstant / Real.log 2 * Real.log n)) →
    Tendsto M atTop atTop

/-- Lenstra's asymptotic `M(n) ~ (e^γ / log 2) log n`. -/
def H2 : Prop :=
  (fun n : ℕ => (M n : ℝ)) ~[atTop]
    (fun n : ℕ => Real.exp Real.eulerMascheroniConstant / Real.log 2 * Real.log n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a244272.main :=
  fun h1 h2 => ⟨h1 h2, h2⟩

end OMA.R_oeis_a244272_R1
