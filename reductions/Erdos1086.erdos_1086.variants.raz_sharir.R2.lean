import FormalConjectures.ErdosProblems.«1086»

/-!
# Erdős Problem 1086 (Raz–Sharir): an integer core for `g(n) ≪ n^{20/9}`

The target asks that `g(n) = O(n ^ (20/9))` over the reals. `H2` is the integer core: a natural `C`
with `g(n) ^ 9 ≤ C n ^ 20` for every `n` (natural powers). `H1` is the bridge: taking ninth roots with
real powers, `g(n) ≤ (C n ^ 20) ^ (1/9) = C ^ (1/9) n ^ (20/9)`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos1086_erdos_1086_variants_raz_sharir_R2

open Filter Asymptotics

/-- Bridge: an integer bound `g(n) ^ 9 ≤ C n ^ 20` gives `g(n) = O(n ^ (20/9))`. -/
def H1 : Prop :=
  (∃ C : ℕ, ∀ n : ℕ, Erdos1086.g n ^ 9 ≤ C * n ^ 20) →
    (fun n : ℕ ↦ (Erdos1086.g n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (20 / 9 : ℝ)

/-- Integer core: some natural `C` has `g(n) ^ 9 ≤ C n ^ 20` for every `n`. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1086.g n ^ 9 ≤ C * n ^ 20

theorem main : H1 → H2 → type_of% @Erdos1086.erdos_1086.variants.raz_sharir := fun h1 h2 => h1 h2

end OMA.R_Erdos1086_erdos_1086_variants_raz_sharir_R2
