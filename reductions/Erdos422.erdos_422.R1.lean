import FormalConjectures.ErdosProblems.«422»

namespace OMA.R_Erdos422_erdos_422_R1

/-- Extending Hofstadter's `Q`-sequence from `ℕ+` to `ℕ` (with `g 0 = 0`) and characterizing
infinitude of omitted values via unboundedness eliminates `PNat`, `IsHofstadterQ`, and
`Set.Infinite`, reducing Erdős Problem 422 to pure-`ℕ` recurrence and omission bounds. -/
def H1 : Prop :=
  (∀ g : ℕ → ℕ, g 0 = 0 → g 1 = 1 → g 2 = 1 →
      (∀ n : ℕ, 1 ≤ n → 1 ≤ g n) →
      (∀ n : ℕ, 3 ≤ n → g (n - 1) < n ∧ g (n - 2) < n ∧
        g n = g (n - g (n - 1)) + g (n - g (n - 2))) →
      ∀ N : ℕ, ∃ m : ℕ, N < m ∧ ∀ x : ℕ, 1 ≤ x → g x ≠ m) →
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f → Set.Infinite {n | ∀ x, f x ≠ n}

/-- Every pure-`ℕ` Hofstadter `Q`-sequence `g` (`g 0 = 0, g 1 = g 2 = 1`, `g n ≥ 1` for `n ≥ 1`,
and `g n = g (n - g (n - 1)) + g (n - g (n - 2))` for `n ≥ 3`) omits arbitrarily large positive
integers `m > N`. -/
def H2 : Prop :=
  ∀ g : ℕ → ℕ, g 0 = 0 → g 1 = 1 → g 2 = 1 →
    (∀ n : ℕ, 1 ≤ n → 1 ≤ g n) →
    (∀ n : ℕ, 3 ≤ n → g (n - 1) < n ∧ g (n - 2) < n ∧
      g n = g (n - g (n - 1)) + g (n - g (n - 2))) →
    ∀ N : ℕ, ∃ m : ℕ, N < m ∧ ∀ x : ℕ, 1 ≤ x → g x ≠ m

theorem main : H1 → H2 → type_of% @Erdos422.erdos_422 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos422_erdos_422_R1
