import Mathlib

/-! Source: https://mathoverflow.net/questions/161931 -/

namespace OMA.S_mo_161931

/-- For each prime modulus (qge5), compare the fraction of residues
avoiding (2x+1=0) among twin-prime-admissible residues with the fraction
among residues admissible for a single prime. Their ratio is strictly below
one, exhibiting a local restriction beyond the condition modulo six. -/
theorem main : ∀ (q : ℕ) [Fact q.Prime], 5 ≤ q →
    let base := Finset.univ.filter (fun x : ZMod q => x ≠ 0)
    let twins := base.filter (fun x => x + 2 ≠ 0)
    let germain := base.filter (fun x => 2 * x + 1 ≠ 0)
    let both := twins.filter (fun x => 2 * x + 1 ≠ 0)
    let twinFraction := (both.card : ℝ) / twins.card
    let baseFraction := (germain.card : ℝ) / base.card
    twinFraction / baseFraction = 1 - 1 / ((q : ℝ) - 2) ^ 2 ∧
      twinFraction < baseFraction := by sorry

end OMA.S_mo_161931
