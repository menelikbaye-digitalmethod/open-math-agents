import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1
import Mathlib

open Erdos1052
open Erdos1052.Local (composite_mod3_obstruction41)
open scoped BigOperators

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem hc16_base : (41 : ZMod 132287621890049) ^ (2 ^ 16 : ℕ) = -1 := by
  simpa only [mul_one] using OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1.core16 132287621890049 1 [1]
    (by decide +kernel) (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  refine ⟨0, ?_⟩
  intro a t P ht _ _ _ _ _ _ _ _ _ _ _ hprime hres' E
  exfalso
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(hprime p hp).1, (hprime p hp).2.1⟩
  have hres : ∀ p ∈ P, p ≠ 3 → p ≠ 5 → p ≠ 41 → p % 3 = 1 ∧ p % 5 ≠ 4 :=
    fun p hp hp3 hp5 _ => hres' p hp hp3 hp5
  have hd : 132287621890049 ∣ 1 + 41 ^ (2 ^ 16 * t) :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1.coreDvd hc16_base ht
  exact composite_mod3_obstruction41 hP E hres hd
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
