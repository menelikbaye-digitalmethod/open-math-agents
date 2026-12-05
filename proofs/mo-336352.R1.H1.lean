import OMAReductions.R_mo_336352_R1

/-!
# Odd `n`: `n^2 = c (4ab - a - b) - b` with `a = b = 1`

Step `mo-336352.R1.H1`. For odd `n = 2k + 1`, the choice `a = b = 1`, `c = 2k^2 + 2k + 1` gives
`c (4 - 1 - 1) - 1 = 4k^2 + 4k + 1 = n^2`.
-/

namespace OMA.Proof_mo_336352_R1_H1

theorem main_proof : OMA.R_mo_336352_R1.H1 := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
  refine ⟨1, 1, 2 * (k : ℤ) ^ 2 + 2 * k + 1, by norm_num, by norm_num, by positivity, ?_⟩
  push_cast
  ring

end OMA.Proof_mo_336352_R1_H1

theorem OMA.solution : OMA.R_mo_336352_R1.H1 := OMA.Proof_mo_336352_R1_H1.main_proof
