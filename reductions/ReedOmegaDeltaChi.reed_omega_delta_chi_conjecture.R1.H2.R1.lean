import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1

-- Reduction ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R1.H2.R1 of step ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R1.H2
-- Credit: @Oceanswave

/-!
# Finite-Degree Pure-`ℕ` Colorability Reduction of Reed's Conjecture (`ReedOmegaDeltaChi`)

Eliminates the infinite-degree case (`G.emaxDegree = ⊤`) and `ℕ∞`-valued `G.chromaticNumber`
arithmetic from `OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1.H2`, reducing
`2 * G.chromaticNumber ≤ G.ecliqueNum + G.emaxDegree + 2` for graphs with `ω < Δ` equivalently
to explicit `((ω + d + 2) / 2)`-colorability `G.Colorable ((ω + d + 2) / 2)` for finite
natural-number parameters `ω < d`.
-/

namespace OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R1

def H1 : Prop :=
  (∀ {V : Type} (G : SimpleGraph V) (ω d : ℕ),
    G.ecliqueNum = ω → G.emaxDegree = d → ω < d →
    G.Colorable ((ω + d + 2) / 2)) →
  (∀ {V : Type} (G : SimpleGraph V), G.ecliqueNum < G.emaxDegree →
    2 * G.chromaticNumber ≤ G.ecliqueNum + G.emaxDegree + 2)

def H2 : Prop :=
  ∀ {V : Type} (G : SimpleGraph V) (ω d : ℕ),
    G.ecliqueNum = ω → G.emaxDegree = d → ω < d →
    G.Colorable ((ω + d + 2) / 2)

theorem main : H1 → H2 → OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R1
