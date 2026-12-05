import Mathlib

/-!
# The Morris-Lecar neuron model has an equilibrium point

Source: https://arxiv.org/abs/2603.26921, Proposition 1 (Nikolaos M. Matzakos and Chrisovalantis
Sfyrakis, "Comparing Physics-Informed and Neural ODE Approaches for Modeling Nonlinear Biological
Systems: A Case Study Based on the Morris-Lecar Model")

The Morris-Lecar model (equations (1)-(4) of the paper) is the planar system

  C V' = -g_Ca M∞(V) (V - V_Ca) - g_K N (V - V_K) - g_L (V - V_L) + I,
  N'   = φ (N∞(V) - N) / τ_N(V),

with M∞(V) = (1 + tanh((V - V₁)/V₂))/2, N∞(V) = (1 + tanh((V - V₃)/V₄))/2 and
τ_N(V) = 1 / cosh((V - V₃)/(2 V₄)). Proposition 1 says that for every input current I the system
has at least one equilibrium point (V*, N*) in the plane, that is, a point where both right-hand
sides vanish.

Modelling notes. The paper's concrete functions (2)-(4) are used, and all parameters are arbitrary
reals. The paper leaves the sign conditions on the parameters implicit; here they are explicit:
the three maximal conductances g_Ca, g_K, g_L are positive (the leak conductance must be nonzero
for the result to hold: with all conductances zero and I nonzero there is no equilibrium), and
C, V₂, V₄ are nonzero so that every division in the model is a genuine one. No condition on φ or
on the reversal potentials is needed. The paper is a numerical comparison of two learning methods
and poses no conjecture; this proposition is its one proved mathematical statement.
-/

namespace OMA.S_arxiv_2603_26921

/-- The steady-state activation `x ↦ (1 + tanh ((x - a) / b)) / 2` used for both gating variables:
`M∞ = gate V₁ V₂` (equation (2)) and `N∞ = gate V₃ V₄` (equation (3)). -/
noncomputable def gate (a b x : ℝ) : ℝ := (1 + Real.tanh ((x - a) / b)) / 2

/-- The potassium time scale `τ_N(V) = 1 / cosh ((V - V₃) / (2 V₄))` (equation (4)). -/
noncomputable def tauN (V₃ V₄ V : ℝ) : ℝ := 1 / Real.cosh ((V - V₃) / (2 * V₄))

/-- The voltage component of the Morris-Lecar vector field, `dV/dt` in equation (1). -/
noncomputable def dV (C gCa gK gL VCa VK VL V₁ V₂ I V N : ℝ) : ℝ :=
  (-gCa * gate V₁ V₂ V * (V - VCa) - gK * N * (V - VK) - gL * (V - VL) + I) / C

/-- The gating component of the Morris-Lecar vector field, `dN/dt` in equation (1). -/
noncomputable def dN (φ V₃ V₄ V N : ℝ) : ℝ := φ * (gate V₃ V₄ V - N) / tauN V₃ V₄ V

theorem main : ∀ C φ gCa gK gL VCa VK VL V₁ V₂ V₃ V₄ I : ℝ,
    C ≠ 0 → 0 < gCa → 0 < gK → 0 < gL → V₂ ≠ 0 → V₄ ≠ 0 →
    ∃ V N : ℝ, dV C gCa gK gL VCa VK VL V₁ V₂ I V N = 0 ∧ dN φ V₃ V₄ V N = 0 := by
  sorry

end OMA.S_arxiv_2603_26921
