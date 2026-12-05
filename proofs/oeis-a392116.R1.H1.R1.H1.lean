import OMAReductions.R_oeis_a392116_R1_H1_R1
import Mathlib

/-! Each `k ≤ 18` is settled by an explicit witness; primality is checked by `norm_num`. -/

theorem OMA.solution : OMA.R_oeis_a392116_R1_H1_R1.H1 := by
  intro k h0 hN
  interval_cases k <;> [use 139; use 887; use 4297; use 19333; use 31907; use 43331; use 173359;
    use 542603; use 404851; use 396733; use 1468277; use 1895359; use 5518687; use 7621259;
    use 13626257; use 33803689; use 27915737; use 17051707] <;>
  refine ⟨by norm_num, by norm_num, fun q _ _ => ?_⟩ <;> interval_cases q <;> norm_num
