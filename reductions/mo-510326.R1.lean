import OMAStatements.S_mo_510326

/-!
# MathOverflow 510326: an integer core without logarithms

The statement asks for `m ≥ 3` with `n = 2^k + m` and `Ω(m) < log log m`. `H2` is the integer core
`3^(3^Ω(m)) ≤ m`. `H1` is the bridge: taking logarithms, `log m ≥ 3^Ω(m) log 3 > 3^Ω(m) ≥ e^Ω(m)`
(as `log 3 > 1` and `e < 3`), so `log log m > Ω(m)`.
-/

-- Credit: @dogaozden

namespace OMA.R_mo_510326_R1

open OMA.S_mo_510326

/-- Integer core: every large odd `n` is `2^k + m` with `m ≥ 3` and `3^(3^Ω(m)) ≤ m`. -/
def H2 : Prop :=
  ∃ N₀ : ℕ, ∀ n : ℕ, N₀ < n → Odd n → ∃ k m : ℕ, 3 ≤ m ∧ n = 2 ^ k + m ∧
    3 ^ (3 ^ m.primeFactorsList.length) ≤ m

/-- Bridge: the integer core gives the statement as posed. -/
def H1 : Prop :=
  (∃ N₀ : ℕ, ∀ n : ℕ, N₀ < n → Odd n → ∃ k m : ℕ, 3 ≤ m ∧ n = 2 ^ k + m ∧
    3 ^ (3 ^ m.primeFactorsList.length) ≤ m) →
  ∃ N₀ : ℕ, ∀ n : ℕ, N₀ < n → Odd n → ∃ k m : ℕ, 3 ≤ m ∧ n = 2 ^ k + m ∧
    (m.primeFactorsList.length : ℝ) < Real.log (Real.log m)

theorem main : H1 → H2 → type_of% @OMA.S_mo_510326.main := fun h1 h2 => h1 h2

end OMA.R_mo_510326_R1
