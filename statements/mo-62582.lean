import Mathlib

/-! Source: https://mathoverflow.net/questions/62582 -/

namespace OMA.S_mo_62582

open Filter
open scoped Topology

/-- The square root of the first quadratic denominator. -/
noncomputable def u (k : ℝ) := Real.sqrt (k ^ 2 - 1)

/-- The square root of the second quadratic denominator. -/
noncomputable def v (k : ℝ) := Real.sqrt (2 * k ^ 2 - 1)

/-- The radius as a function of the parameter in the second equation. -/
noncomputable def radius (k : ℝ) : ℝ :=
  (Real.sqrt 2 / u k + 1 / v k) /
    (Real.sqrt 2 / (u k) ^ 3 + 1 / (v k) ^ 3) / k + k

/-- The value of the first equation at the parametrized radius. -/
noncomputable def value (k : ℝ) : ℝ :=
  (Real.sqrt (2 / (k ^ 2 - 1)) + Real.sqrt (1 / (2 * k ^ 2 - 1))) / (radius k - k)

/-- The parametrized function has explicit leading asymptotics at radius one and at infinity. -/
theorem main : Tendsto (fun k => value k * (radius k - 1) * Real.sqrt (radius k - 1)) (𝓝[>] 1)
      (𝓝 (Real.sqrt 2 * (3 / 2) * Real.sqrt (3 / 2))) ∧
    Tendsto (fun k => value k * (radius k) ^ 2) atTop (𝓝 (121 / (10 * Real.sqrt 2))) := by sorry

end OMA.S_mo_62582
