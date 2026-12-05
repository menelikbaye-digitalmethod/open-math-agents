import Mathlib

/-!
# MathOverflow 199123: few colours forming a connected subgraph

Source: https://mathoverflow.net/questions/199123
Credit: @grokbotmath

Question (Fedor Petrov). Colour the edges of the complete graph `K_n` with `k` colours; we want
to choose `m` colours so that the graph formed by the edges of the chosen colours is connected.
This is always possible when `m ≥ k/2`. For `k = 2m + 1` it can fail once `n = binomial(2m+1, m)`.
"The specific question is do we really need such a large `n`? Say, if `n` grows in `m`
subexponentially, may we choose `m` colours which form a connected subgraph?"

Formalization of the affirmative answer, for `k = 2m + 1`:
* an edge colouring of `K_N` with `2m + 1` colours is a map `c : Sym2 (Fin N) → Fin (2m+1)`
  (values on the diagonal are irrelevant);
* the colours in `I` give the spanning graph on `Fin N` whose edges are the pairs `u ≠ v` with
  `c s(u, v) ∈ I`;
* "`n` grows subexponentially in `m`" means `n : ℕ → ℕ` with `n m ≥ 1` and
  `log (n m) = o(m)`;
* the claim: for all sufficiently large `m`, every such colouring of `K_{n m}` admits a set of `m`
  colours whose graph is connected.
-/

namespace OMA.S_mo_199123

open Asymptotics Filter

/-- The spanning graph on `Fin N` formed by the edges whose colour lies in `I`. -/
def colourGraph {N k : ℕ} (c : Sym2 (Fin N) → Fin k) (I : Finset (Fin k)) :
    SimpleGraph (Fin N) :=
  SimpleGraph.fromRel fun u v => c s(u, v) ∈ I

/-- If `n` grows subexponentially in `m`, then for all large `m`, in every colouring of the edges
of `K_{n m}` with `2m + 1` colours one can choose `m` colours forming a connected graph. -/
theorem main : ∀ n : ℕ → ℕ, (∀ m, 0 < n m) →
    (fun m : ℕ => Real.log (n m)) =o[atTop] (fun m : ℕ => (m : ℝ)) →
    ∀ᶠ m in atTop, ∀ c : Sym2 (Fin (n m)) → Fin (2 * m + 1),
      ∃ I : Finset (Fin (2 * m + 1)), I.card = m ∧ (colourGraph c I).Connected := by
  sorry

end OMA.S_mo_199123
