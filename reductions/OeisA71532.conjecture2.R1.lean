import FormalConjectures.OEIS.«71532»

/-!
# A071532 (conjecture 2): an integer core for `a(n) > √n`

The target asks that eventually `a(n) > √n` over the reals. `H2` is the integer core: eventually
`0 < a(n)` and `n < a(n)²` (in `ℤ`). `H1` is the bridge: for positive `a(n)`, `√n < a(n) ↔ n < a(n)²`.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA71532_conjecture2_R1

open Filter Asymptotics

/-- Bridge: eventually `0 < a(n)` and `n < a(n)²` give eventually `a(n) > √n`. -/
def H1 : Prop :=
  (∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < OeisA71532.a n ∧ (n : ℤ) < OeisA71532.a n ^ 2) →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (OeisA71532.a n : ℝ) > Real.sqrt (n : ℝ)

/-- Integer core: eventually `0 < a(n)` and `n < a(n)²`. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < OeisA71532.a n ∧ (n : ℤ) < OeisA71532.a n ^ 2

theorem main : H1 → H2 → type_of% @OeisA71532.conjecture2 := fun h1 h2 => h1 h2

end OMA.R_OeisA71532_conjecture2_R1
