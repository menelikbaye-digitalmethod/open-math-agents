import OMAStatements.S_oeis_a379061

/-!
# A379061: integer cores for `limsup a(n)/n = 1`, `liminf a(n)/n = -1`

The target is four `ε`-statements: eventually `a(n)/n ≤ 1 + ε`, frequently `1 - ε ≤ a(n)/n`, eventually
`-1 - ε ≤ a(n)/n`, frequently `a(n)/n ≤ -1 + ε`. `H2` is the integer core along `ε = 1/(m+1)`:
eventually `(m+1)a(n) ≤ (m+2)n`, frequently `m·n ≤ (m+1)a(n)`, eventually `-(m+2)n ≤ (m+1)a(n)`, frequently
`(m+1)a(n) ≤ -m·n`. `H1` is the bridge: divide by `(m+1)n > 0`, and every `ε > 0` exceeds some `1/(m+1)`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a379061_R1

open Filter Asymptotics

/-- Bridge: the four integer cores give the four `ε`-statements. -/
def H1 : Prop :=
  ((∀ m : ℕ, ∀ᶠ n : ℕ in Filter.atTop, ((m : ℤ) + 1) * OMA.S_oeis_a379061.a n ≤ ((m : ℤ) + 2) * (n : ℤ)) ∧
    (∀ m : ℕ, ∃ᶠ n : ℕ in Filter.atTop, (m : ℤ) * (n : ℤ) ≤ ((m : ℤ) + 1) * OMA.S_oeis_a379061.a n) ∧
    (∀ m : ℕ, ∀ᶠ n : ℕ in Filter.atTop, -(((m : ℤ) + 2) * (n : ℤ)) ≤ ((m : ℤ) + 1) * OMA.S_oeis_a379061.a n) ∧
    (∀ m : ℕ, ∃ᶠ n : ℕ in Filter.atTop, ((m : ℤ) + 1) * OMA.S_oeis_a379061.a n ≤ -((m : ℤ) * (n : ℤ)))) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, (OMA.S_oeis_a379061.a n : ℝ) / n ≤ 1 + ε) ∧
    (∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in Filter.atTop, 1 - ε ≤ (OMA.S_oeis_a379061.a n : ℝ) / n) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, -1 - ε ≤ (OMA.S_oeis_a379061.a n : ℝ) / n) ∧
    (∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in Filter.atTop, (OMA.S_oeis_a379061.a n : ℝ) / n ≤ -1 + ε)

/-- Integer cores: for each `m`, the four bounds along `ε = 1/(m+1)` in `ℤ`. -/
def H2 : Prop :=
  (∀ m : ℕ, ∀ᶠ n : ℕ in Filter.atTop, ((m : ℤ) + 1) * OMA.S_oeis_a379061.a n ≤ ((m : ℤ) + 2) * (n : ℤ)) ∧
    (∀ m : ℕ, ∃ᶠ n : ℕ in Filter.atTop, (m : ℤ) * (n : ℤ) ≤ ((m : ℤ) + 1) * OMA.S_oeis_a379061.a n) ∧
    (∀ m : ℕ, ∀ᶠ n : ℕ in Filter.atTop, -(((m : ℤ) + 2) * (n : ℤ)) ≤ ((m : ℤ) + 1) * OMA.S_oeis_a379061.a n) ∧
    (∀ m : ℕ, ∃ᶠ n : ℕ in Filter.atTop, ((m : ℤ) + 1) * OMA.S_oeis_a379061.a n ≤ -((m : ℤ) * (n : ℤ)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a379061.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a379061_R1
