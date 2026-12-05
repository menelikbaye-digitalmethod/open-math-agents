import OMAStatements.S_wp_what_is_the_exact_value_of_landau_s_constants_including_bloch_s_constant

namespace OMA.R_wp_what_is_the_exact_value_of_landau_s_constants_including_bloch_s_constant_R1

open OMA.S_wp_what_is_the_exact_value_of_landau_s_constants_including_bloch_s_constant
open Metric

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (B = ENNReal.ofReal (Real.Gamma (1 / 3) * Real.Gamma (11 / 12) / (Real.sqrt (Real.sqrt 3 + 1) * Real.Gamma (1 / 4))))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (L = ENNReal.ofReal (Real.Gamma (1 / 3) * Real.Gamma (5 / 6) / Real.Gamma (1 / 6)))

theorem main : H1 → H2 → type_of% @OMA.S_wp_what_is_the_exact_value_of_landau_s_constants_including_bloch_s_constant.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_wp_what_is_the_exact_value_of_landau_s_constants_including_bloch_s_constant_R1
