import OMAReductions.R_Erdos120_erdos_120_R1

/-!
Reduction of step H2 of `Erdos120.erdos_120.R1`.

The step asks that the range of every strictly decreasing positive null sequence whose consecutive
ratio does not tend to 1 is good (`Erdos120For`). The open core asks only that such a range contain
a good subset; the upstream-proved `good_mono` (Erdos120.R1.lean:38) lifts goodness from a subset
to the whole set.
-/

namespace OMA.R_Erdos120_erdos_120_R1_H2_R1

open Filter Topology Erdos120

-- Reduction Erdos120.erdos_120.R1.H2.R1
-- Credit: @PetrouilFan
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-- Open core: the range of every strictly decreasing positive null sequence with ratio not
    tending to 1 contains a good subset. -/
def H1 : Prop :=
  ∀ a : ℕ → ℝ, StrictAnti a → (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) →
    ¬ Tendsto (fun n => a (n + 1) / a n) atTop (𝓝 1) →
    ∃ B : Set ℝ, B ⊆ Set.range a ∧ Erdos120For B

/-- Upstream-proved bridge (`good_mono`, Erdos120.R1.lean:38): goodness is upward closed. -/
def H2 : Prop :=
  ∀ {A B : Set ℝ}, B ⊆ A → Erdos120For B → Erdos120For A

theorem main : H1 → H2 → OMA.R_Erdos120_erdos_120_R1.H2 := by
  intro hcore hmono a ha hpos hlim hratio
  obtain ⟨B, hsub, hgood⟩ := hcore a ha hpos hlim hratio
  exact hmono hsub hgood

end OMA.R_Erdos120_erdos_120_R1_H2_R1
