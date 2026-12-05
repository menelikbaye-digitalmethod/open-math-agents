import FormalConjectures.ErdosProblems.«789»

/-!
# Erdős Problem 789 (`h(n) = Θ(√n)`): an integer core

The target is the real big-Theta statement `h(n) = Θ(√n)`. `H2` is the integer core obtained by
squaring: one natural constant `C ≥ 1` with `h(n)^2 ≤ C^2 n` and `n ≤ C^2 h(n)^2` for all large `n`.
`H1` is the bridge: taking square roots, `h(n) ≤ C √n` and `√n ≤ C h(n)`, which are the two big-O
bounds of `=Θ`.
-/

-- Credit: @dogaozden

open Filter Asymptotics

namespace OMA.R_Erdos789_erdos_789_variants_sq_R2

/-- Bridge: the squared integer two-sided bound gives `h = Θ(√n)`. -/
def H1 : Prop :=
  (∃ C N : ℕ, 1 ≤ C ∧ ∀ n ≥ N,
      Erdos789.subsetSumThreshold n ^ 2 ≤ C ^ 2 * n ∧ n ≤ C ^ 2 * Erdos789.subsetSumThreshold n ^ 2) →
    (fun n ↦ (Erdos789.subsetSumThreshold n : ℝ)) =Θ[atTop] fun n ↦ √n

/-- Integer core: `h(n)^2 ≍ n` with one natural constant, for all large `n`. -/
def H2 : Prop :=
  ∃ C N : ℕ, 1 ≤ C ∧ ∀ n ≥ N,
    Erdos789.subsetSumThreshold n ^ 2 ≤ C ^ 2 * n ∧ n ≤ C ^ 2 * Erdos789.subsetSumThreshold n ^ 2

theorem main : H1 → H2 → type_of% @Erdos789.erdos_789.variants.sq := fun h1 h2 => h1 h2

end OMA.R_Erdos789_erdos_789_variants_sq_R2
