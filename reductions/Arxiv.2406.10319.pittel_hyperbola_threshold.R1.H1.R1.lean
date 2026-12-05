import OMAReductions.R_Arxiv_2406_10319_pittel_hyperbola_threshold_R1

/-!
Reduction Arxiv.2406.10319.pittel_hyperbola_threshold.R1.H1.R1 of step R1.H1.

The step is the above-threshold failure at every η>0 and ε>0. The open core asks the
same estimate at η/2 instead of η; since the η-threshold is larger than the η/2-threshold,
the step's supremum is dominated by the core's. The proved bridge is that iSup
monotonicity. Both hypotheses are load-bearing.

Credit: @PetrouilFan
-/

namespace OMA.R_Arxiv_2406_10319_pittel_hyperbola_threshold_R1_H1_R1

open Filter MeasureTheory
open scoped Topology
open Arxiv.«2406.10319»

/-- Open core: the above-threshold estimate at the halved parameter. -/
def H1 : Prop :=
  ∀ η > (0 : ℝ), ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ ↦
      ⨆ p : {p : unitInterval // (9 / 4 : ℝ) * (1 + η) * (Real.log n) ^ 2 / n ≤ (p : ℝ)},
        marketLaw n p.1 (hyperbolaEvent n p.1 ε)ᶜ) atTop (𝓝 0)

/-- Proved bridge: the supremum over the larger (η) range is at most the supremum over
    the smaller (η/2) range. -/
def H2 : Prop :=
  ∀ (η η' : ℝ), 0 < η → 0 < η' → η' ≤ η → ∀ (n : ℕ) (ε : ℝ),
    (⨆ p : {p : unitInterval // (9 / 4 : ℝ) * (1 + η) * (Real.log n) ^ 2 / n ≤ (p : ℝ)},
      marketLaw n p.1 (hyperbolaEvent n p.1 ε)ᶜ) ≤
    (⨆ p : {p : unitInterval // (9 / 4 : ℝ) * (1 + η') * (Real.log n) ^ 2 / n ≤ (p : ℝ)},
      marketLaw n p.1 (hyperbolaEvent n p.1 ε)ᶜ)

lemma iSup_mono_bridge : H2 := by
  intro η η' hη hη' hle n ε
  refine iSup_le fun p => ?_
  refine le_iSup_of_le ⟨p.1, ?_⟩ le_rfl
  have hfac : (0 : ℝ) ≤ (Real.log n) ^ 2 / n := by positivity
  have hcoef : (1 + η') ≤ (1 + η) := by linarith
  have hmul := mul_le_mul_of_nonneg_right hcoef hfac
  calc
    (9 / 4 : ℝ) * (1 + η') * (Real.log n) ^ 2 / n =
        (9 / 4 : ℝ) * ((1 + η') * ((Real.log n) ^ 2 / n)) := by ring
    _ ≤ (9 / 4 : ℝ) * ((1 + η) * ((Real.log n) ^ 2 / n)) :=
        mul_le_mul_of_nonneg_left hmul (by norm_num)
    _ = (9 / 4 : ℝ) * (1 + η) * (Real.log n) ^ 2 / n := by ring
    _ ≤ p.1 := p.2

theorem main : H1 → H2 → OMA.R_Arxiv_2406_10319_pittel_hyperbola_threshold_R1.H1 := by
  intro hcore hbridge η hη ε hε
  have hh := hcore (η / 2) (by linarith) ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun n => ?_)
  exact hbridge η (η / 2) hη (by linarith) (by linarith) n ε

end OMA.R_Arxiv_2406_10319_pittel_hyperbola_threshold_R1_H1_R1
