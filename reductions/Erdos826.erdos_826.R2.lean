import FormalConjectures.ErdosProblems.«826»

/-!
# Erdős Problem 826: an integer core with a natural constant

The target asks for a real `C > 0` such that infinitely many `n` have `τ(n + k) ≤ C k` for all `k ≥ 1`.
`H2` is the integer core: a natural `C ≥ 1` with the same property (all natural). `H1` is the bridge: cast `C`
to `ℝ`; the natural inequalities cast to the real ones.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos826_erdos_826_R2

open Filter Asymptotics

open scoped ArithmeticFunction.sigma

/-- Bridge: a natural constant `C` with infinitely many good `n` gives the real-constant statement. -/
def H1 : Prop :=
  (∃ C : ℕ, 0 < C ∧ { n : ℕ | ∀ k ≥ 1, σ 0 (n + k) ≤ C * k }.Infinite) →
    ∃ C > (0 : ℝ), { n | ∀ k ≥ 1, σ 0 (n + k) ≤ C * k }.Infinite

/-- Integer core: a natural `C ≥ 1` with infinitely many `n` such that `τ(n + k) ≤ C k` for all `k ≥ 1`. -/
def H2 : Prop :=
  ∃ C : ℕ, 0 < C ∧ { n : ℕ | ∀ k ≥ 1, σ 0 (n + k) ≤ C * k }.Infinite

theorem main : H1 → H2 → type_of% @Erdos826.erdos_826 := fun h1 h2 => h1 h2

end OMA.R_Erdos826_erdos_826_R2
