import OMAReductions.R_Erdos86_erdos_86_R2

/-!
# Reduction of step H1 of `Erdos86.erdos_86.R2`

Credit: @PetrouilFan

The step asks: in the near-regular regime `V < (ε / 2) * n^2 * 2^n` with
`0 < ε < 13 / 100`, the proved invariants force a `C_4`.

The open core keeps that low-variance regime but restricts to graphs whose density stays
strictly below `63 / 100` — exactly the part of the step not covered by the proved density
threshold. It also drops the three proved invariant hypotheses: they are consequences of
`C_4`-freeness (proved in the parent), so a proof by contradiction reconstructs them.
This makes the core a genuinely different, stronger-in-content statement rather than a
restatement of the step.

The proved bridge is `c4_of_density_ge_63_100` (parent line 543): for `n ≥ 10000`,
density at least `63 / 100` already forces a `C_4`. The main splits on this density
threshold and discharges the high-density case with the bridge.
-/

-- Reduction Erdos86.erdos_86.R2.H1.R1 of step Erdos86.erdos_86.R2.H1
-- Credit: @PetrouilFan
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos86_erdos_86_R2_H1_R1

open Filter SimpleGraph Finset
open scoped Classical BigOperators

/-- Open core: below the proved `63 / 100` density threshold, low degree variance alone
    (no invariant hypotheses assumed) forces a `C_4`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 13 / 100 → ∀ᶠ n : ℕ in atTop,
    ∀ H : SimpleGraph (Fin n → Bool), H ≤ hypercube n →
      let dbar : ℝ := 2 * (H.edgeSet.ncard : ℝ) / (2 : ℝ) ^ n
      let V : ℝ := ∑ v : Fin n → Bool, ((H.degree v : ℝ) - dbar) ^ 2
      (1 / 2 + ε) * n * 2 ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) →
      (H.edgeSet.ncard : ℝ) < (63 / 100 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1 : ℕ) →
      V < (ε / 2) * (n : ℝ) ^ 2 * (2 : ℝ) ^ n →
      cycleGraph 4 ⊑ H

/-- Proved bridge (parent `c4_of_density_ge_63_100`, line 543): for `n ≥ 10000`, a subgraph
    of `Q_n` with density at least `63 / 100` contains a `C_4`. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 ≤ n → ∀ H : SimpleGraph (Fin n → Bool), H ≤ hypercube n →
    (63 / 100 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) →
    cycleGraph 4 ⊑ H

lemma density_bridge : H2 := by
  intro n hn H hH he
  exact OMA.R_Erdos86_erdos_86_R2.c4_of_density_ge_63_100 hn H hH he

theorem main : H1 → H2 → OMA.R_Erdos86_erdos_86_R2.H1 := by
  intro hcore hbridge ε hε hεup
  filter_upwards [hcore ε hε hεup, eventually_ge_atTop 10000] with n hncore hn
  intro H hH
  dsimp only
  intro he hcub hcher hexcess hlow
  by_cases hhigh : (63 / 100 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ)
  · exact hbridge n hn H hH hhigh
  · exact hncore H hH he (lt_of_not_ge hhigh) hlow

end OMA.R_Erdos86_erdos_86_R2_H1_R1
