import FormalConjectures.Wikipedia.Andrica

/-!
# Andrica's conjecture: an integer core `(p_{n+1} - p_n - 1)^2 < 4 p_n`

The target is the real statement `√p_{n+1} - √p_n < 1`. `H2` is the integer core:
`(p_{n+1} - p_n - 1)^2 < 4 p_n` for every `n` (natural numbers only). `H1` is the bridge:
`p_{n+1} > p_n`, so with `g = p_{n+1} - p_n - 1 ≥ 0` the core gives `g < 2 √p_n`, hence
`p_{n+1} = p_n + 1 + g < (1 + √p_n)^2`, i.e. `√p_{n+1} < 1 + √p_n`.
-/

-- Credit: @dogaozden

namespace OMA.R_Andrica_andrica_conjecture_R3

open Filter

/-- Bridge: the integer gap bound gives the real square-root statement. -/
def H1 : Prop :=
  (∀ n : ℕ, ((n + 1).nth Nat.Prime - n.nth Nat.Prime - 1) ^ 2 < 4 * n.nth Nat.Prime) →
    ∀ n : ℕ, Real.sqrt ((n+1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1

/-- Integer core: `(p_{n+1} - p_n - 1)^2 < 4 p_n` for every `n`. -/
def H2 : Prop :=
  ∀ n : ℕ, ((n + 1).nth Nat.Prime - n.nth Nat.Prime - 1) ^ 2 < 4 * n.nth Nat.Prime

theorem main : H1 → H2 → type_of% @Andrica.andrica_conjecture := fun h1 h2 => h1 h2

end OMA.R_Andrica_andrica_conjecture_R3
