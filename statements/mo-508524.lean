import Mathlib

/-!
# The Euler-Mascheroni constant as a limit

The question asks what would follow from the irrationality of the Euler-Mascheroni constant `γ`.
Formalized here: the definition of `γ` it starts from: `Hₙ - log n → γ`, where `Hₙ` is the n-th
harmonic number.

Source: https://mathoverflow.net/questions/508524
-/

namespace OMA.S_mo_508524

theorem main : Filter.Tendsto (fun n : ℕ => (harmonic n : ℝ) - Real.log n) Filter.atTop
    (nhds Real.eulerMascheroniConstant) := by
  sorry

end OMA.S_mo_508524
