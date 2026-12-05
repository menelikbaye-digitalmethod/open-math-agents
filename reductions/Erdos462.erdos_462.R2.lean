import FormalConjectures.ErdosProblems.«462»

/-!
# Erdős 462: an integer window length

The target asks for `C, c > 0` with `∑_{x ≤ n ≤ x + C √x (log x)^2} p(n)/n ≥ c` for all large `x`,
where `p(n)` is the least prime factor. `H2` is the same with the integer window length
`C · isqrt(x) · (log₂ x)^2` (`isqrt = Nat.sqrt`, `log₂ = Nat.log 2`) and `C` a positive natural
number. `H1` is the bridge: `isqrt x ≤ √x` and `log₂ x ≤ 2 log x` (from `2^(log₂ x) ≤ x` and
`log 2 > 1/2`), so the integer window sits inside the real window for the constant `4C`, and the
summands `p(n)/n` are nonnegative.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos462_erdos_462_R2

/-- Bridge: the integer-window bound gives the real-window bound. -/
def H1 : Prop :=
  (∃ (C : ℕ) (c : ℝ), 0 < C ∧ 0 < c ∧ ∀ᶠ x : ℕ in Filter.atTop,
      c ≤ ∑ n ∈ Finset.Icc x (x + C * Nat.sqrt x * Nat.log 2 x ^ 2), (n.minFac : ℝ) / n) →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ x : ℕ in Filter.atTop,
      c ≤ ∑ n ∈ Finset.Icc x
        ⌊(x : ℝ) + C * Real.sqrt x * (Real.log x) ^ 2⌋₊, (n.minFac : ℝ) / n

/-- Integer window: `∑_{x ≤ n ≤ x + C isqrt(x) (log₂ x)^2} p(n)/n ≥ c` for all large `x`. -/
def H2 : Prop :=
  ∃ (C : ℕ) (c : ℝ), 0 < C ∧ 0 < c ∧ ∀ᶠ x : ℕ in Filter.atTop,
    c ≤ ∑ n ∈ Finset.Icc x (x + C * Nat.sqrt x * Nat.log 2 x ^ 2), (n.minFac : ℝ) / n

theorem main : H1 → H2 → type_of% @Erdos462.erdos_462 := fun h1 h2 => h1 h2

end OMA.R_Erdos462_erdos_462_R2
