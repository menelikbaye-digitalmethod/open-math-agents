import Mathlib

/-!
# A parameter condition forcing the quasi-steady-state diglyceride level to be at most 1/2

Source: https://arxiv.org/abs/2209.06667, Lemma 4.1, first assertion (Ján Eliaš, Klemens Fellner,
Peter Hofer, Monika Oberer, Renate Schreiber and Rudolf Zechner, "The potential roles of
transacylation in intracellular lipolysis and related QSSA approximations")

The rescaled lipolysis model of the paper has positive parameters K, V and a non-negative
parameter κ, with rates m₁(s) = s / (K + s) and m₂(q) = q / (1 + q). Its quasi-steady-state
approximation replaces the equation for q by the algebraic equation (4.3),

  m₁(s) / V = d(q̃) = 2 κ q̃² + q̃ / (1 + q̃),

of which q̃ = q̃(s) is the non-negative solution. Lemma 4.1 says that under the parameter
condition (4.4), V ≥ 4 / (1 + 2 κ), one has q̃ ≤ 1/2 for every K > 0 and every substrate level s.

Modelling notes. Everything is stated over the reals. The paper states the bound for s ≤ 1 (the
substrate is scaled to start at 1) and its proof argues for all s ≥ 0; the statement here covers
every s ≥ 0. The solution q̃ is taken non-negative, which includes the value q̃ = 0 at s = 0. The
second assertion of Lemma 4.1, an explicit approximation formula for q̃ said to hold within ten
percent, is not a precise statement and is not formalized.
-/

namespace OMA.S_arxiv_2209_06667

theorem main : ∀ V κ K s q : ℝ, 0 < V → 0 ≤ κ → 0 < K → 0 ≤ s → 0 ≤ q →
    4 / (1 + 2 * κ) ≤ V →
    2 * κ * q ^ 2 + q / (1 + q) = (s / (K + s)) / V →
    q ≤ 1 / 2 := by
  sorry

end OMA.S_arxiv_2209_06667
